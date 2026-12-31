import Cryptix.CertiAkita.Air
import Cryptix.CertiAkita.OuterV2Fast

/-!
# Reference prover for the arithmetic trace reduction

The prover binds the original commitment before GKR. Once the GKR leaf
is known, an independent row test selects a linear combination of the
fourteen gates. One sum-check gives a new row point shared by all columns.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

namespace Prover

variable {n : Nat}

def search? (tries : Nat) (key : V2.Nonce → Key n) : WorkSearch.Result :=
  WorkSearch.search tries (fun x => (key x).blake)

def cached? (tries : Nat) (key : V2.Nonce → Key n) (pre post : ByteArray)
    (_frame : ∀ x, (key x).blake =
      Cryptix.CertiBlake2b.hashWithPersonal personal (pre ++ (x.val ++ post))) : WorkSearch.Result :=
  WorkSearch.cached tries personal pre post

theorem cached_eq (tries : Nat) (key : V2.Nonce → Key n) (pre post : ByteArray)
    (frame : ∀ x, (key x).blake =
      Cryptix.CertiBlake2b.hashWithPersonal personal (pre ++ (x.val ++ post))) :
    cached? tries key pre post frame = search? tries key :=
  WorkSearch.cached_eq tries personal pre post _ frame

def weight? (h : Head n) (tries : Nat) (c : Cursor) (short : c.past.length ≤ n) :=
  let pre := V2.octet 0 ++ h.frame (c.link.toBytes ++ Ext.encodeList c.past)
  cached? tries (Key.draw h c.link c.past short) pre .empty (by
    intro nonce
    simp only [Key.blake, Key.input, pre, Head.frame, ByteArray.append_empty, ByteArray.append_assoc])

theorem weight_eq (h : Head n) (tries : Nat) (c : Cursor) (short : c.past.length ≤ n) :
    weight? h tries c short = search? tries (Key.draw h c.link c.past short) := by
  unfold weight?
  erw [cached_eq]

def draws? (h : Head n) (tries : Nat) :
    Nat → Cursor → Option (ByteArray × Cursor × Digest64 × Ext)
  | 0, c => do
    if short : c.past.length ≤ n then
      let (nonce,d,r) ← weight? h tries c short
      return (nonce.val,c,d,r)
    else none
  | k+1, c => do
    if short : c.past.length ≤ n then
      let (nonce,d,r) ← weight? h tries c short
      let (bs,out) ← draws? h tries k ⟨d,c.past ++ [r]⟩
      return (nonce.val ++ bs,out)
    else none

/-- Skip unselected subtrees at each Boolean suffix in the cube sum. -/
def partialRow (xs : List Ext) (t : Trace) : Values := fun j =>
  (subtree xs.reverse (fun i => ⟨t j i,0⟩) 0).num

def message (ctx : Context) (h : Head n) (ys : List Ext) (lam : Ext) (t : Trace) :=
  OuterRound.denseMessage .air n fun p => combine ctx h ys lam p (partialRow p t)

def rounds? (h : Head n) (tries : Nat) (ys : List Ext) (len : ys.length = n)
    (link : Digest64) (lam : Ext) (msg : List Ext → Ext → OuterRound.Message) :
    Nat → OuterRound.Result → Option (ByteArray × OuterRound.Result)
  | 0, prev => some (.empty,prev)
  | j+1, prev => do
    let m := msg prev.point prev.value
    let body := Ext.encodeList (m.constant :: m.higher)
    if ok : body.size + 4 = OuterRound.Stage.air.size ∧ prev.point.length ≤ n then
      let k := fun nonce : V2.Nonce =>
        Key.sc h ys len lam ⟨link,prev.link,prev.value,body ++ nonce.val,prev.point,
          by rw [ByteArray.size_append,nonce.property,ok.1],ok.2⟩
      let pre := V2.octet 1 ++ h.frame (Ext.encodeList ys ++
        (lam.encode ++ WorkSearch.sc n .air link prev body))
      let (nonce,d,r) ← cached? tries k pre (Ext.encodeList prev.point) (by
        intro x
        simp only [k, Key.blake, Key.input, Head.frame, pre, WorkSearch.sc, OuterRound.Key.input,
          OuterRound.Key.request, OuterRound.Request.input, ByteArray.append_assoc]
        rfl)
      let (tail,out) ← rounds? h tries ys len link lam msg j
        ⟨d,prev.point ++ [r],m.next prev.value r⟩
      return (body ++ nonce.val ++ tail,out)
    else none

def make? (ctx : Context) (h : Head n) (tries : Nat) (t : Trace) (tree : ByteArray) :
    Option (Packet × Request) := do
  let (ns,c,link,lam) ← draws? h tries n ⟨h.state.link,[]⟩
  if len : c.past.length = n then
    let (proof,out) ← rounds? h tries c.past len link lam (message ctx h c.past lam t) n
      ⟨link,[],mix lam h.state.node⟩
    if size : out.point.length = n then
      let targets := (List.range 32).map (row out.point t)
      have width : targets.length = 32 := by simp [targets]
      let pre := V2.octet 2 ++ h.frame
        (out.link.toBytes ++ Ext.encodeList out.point ++ Ext.encodeList targets)
      let (nonce,d,_) ← cached? tries (.batch h out.link out.point size targets width) pre .empty (by
        intro x
        simp only [Key.blake, Key.input, Head.frame, pre, ByteArray.append_empty, ByteArray.append_assoc])
      let p : Packet := ⟨tree,ns,proof,targets,width,nonce⟩
      if out.value = combine ctx h c.past lam out.point p.val then
        let req ← finish p out d
        return (p,req)
      else none
    else none
  else none

def generate? (n tries : Nat) (ctx : Context) (cm : Commitment) (t : Trace) :
    Option (ByteArray × Request) := do
  if n > 252 || tries > 2^32 then return ← none
  let st := bindTrace n ctx cm
  let (tree,s) ← V2.Cache.prove? st (n+5) tries (groups n t)
  if size : s.point.length = n+5 then
    let (p,req) ← make? st (n := n) ⟨st.anchor,s,size⟩ tries t tree
    return (p.encode,req)
  else none

end Prover

/-- The opening backend receives this single request. The public
reference driver also checks its point, value and serialized replay. -/
def prove? (n tries : Nat) (ctx : Context) (cm : Commitment) (t : Trace) :
    Option (ByteArray × Request) := do
  let (proof,req) ← Prover.generate? n tries ctx cm t
  if request? n ctx cm proof = some req ∧ req.point.length = n+5 ∧
      req.value = eval req.point (packed n t) then
    return (proof,req)
  else none

theorem prove_checked {n tries : Nat} {ctx : Context} {cm : Commitment} {t : Trace}
    {proof : ByteArray} {req : Request}
    (h : prove? n tries ctx cm t = some (proof,req)) :
    request? n ctx cm proof = some req ∧ req.point.length = n+5 ∧
      req.value = eval req.point (packed n t) := by
  unfold prove? at h
  obtain ⟨⟨b,r⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h; assumption
  · cases h

end Cryptix.CertiAkita.OuterAir
