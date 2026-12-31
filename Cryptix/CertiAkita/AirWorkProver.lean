import Cryptix.CertiAkita.AirWork
import Cryptix.CertiAkita.AirProver

/-!
# Proving the higher-work AIR profile

The indexed GKR prover, AIR round generator and serialization are unchanged.
The mix and batch searches use the fresh domain and filter from AirWork.
The driver returns a packet only after full replay and direct evaluation.
-/

namespace Cryptix.CertiAkita.OuterAir.Work

open Fp128 OuterGkr OuterLogUp Cryptix.CertiBlake2b

variable {n : Nat}

/-- Both kinds of updated key end in a four-byte nonce. -/
def search? (tries : Nat) (extra : Bool) (pre : ByteArray) : WorkSearch.Result :=
  let saved := HashPrefix.prepare (if extra then freshPersonal else personal) pre
  WorkSearch.search tries fun nonce =>
    let d := HashPrefix.resume saved nonce.val
    if extra && !passes d then reject else d

/-- The cached search returns the same first nonce or exhaustion as direct
hashing and filtering on this profile, for every search budget. -/
theorem search_eq (tries : Nat) (extra : Bool) (pre : ByteArray) (k : V2.Nonce → Key n)
    (mode : ∀ x, strict (k x) = extra)
    (dom : ∀ x, (k x).domain = personal)
    (frame : ∀ x, (k x).input = pre ++ x.val) :
    search? tries extra pre = WorkSearch.search tries (fun x => challenge (k x)) := by
  unfold search?
  refine congrArg (WorkSearch.search tries) (funext fun x => ?_)
  rw [HashPrefix.resume_eq _ _ _ (by rw [x.property]; decide)]
  simp only [challenge, filter, raw_eq, domain, mode, dom, frame]

def weight? (h : Head n) (tries : Nat) (c : Cursor) :=
  let pre := V2.octet 0 ++ h.frame (c.link.toBytes ++ Ext.encodeList c.past)
  search? tries (decide (c.past.length = n)) pre

theorem weight_eq (h : Head n) (tries : Nat) (c : Cursor) (bound : c.past.length ≤ n) :
    weight? h tries c = WorkSearch.search tries (fun x =>
      challenge (.draw h c.link c.past bound x)) := by
  apply search_eq tries _ _ (Key.draw h c.link c.past bound) (fun _ => rfl) (fun _ => rfl)
  intro x
  simp only [Key.input, Head.frame, ByteArray.append_assoc]

def batch? (h : Head n) (tries : Nat) (out : OuterRound.Result) (targets : List Ext) :=
  let pre := V2.octet 2 ++ h.frame
    (out.link.toBytes ++ Ext.encodeList out.point ++ Ext.encodeList targets)
  search? tries true pre

theorem batch_eq (h : Head n) (tries : Nat) (out : OuterRound.Result)
    (len : out.point.length = n) (targets : List Ext) (width : targets.length = 32) :
    batch? h tries out targets = WorkSearch.search tries (fun x =>
      challenge (.batch h out.link out.point len targets width x)) := by
  unfold batch?
  refine search_eq tries true _ (Key.batch h out.link out.point len targets width)
    (fun _ => rfl) (fun _ => rfl) ?_
  intro x
  simp only [Key.input, Head.frame, ByteArray.append_assoc]

/-- Build the test point, followed by its mixing draw. -/
def draws? (h : Head n) (tries : Nat) :
    Nat → Cursor → Option (ByteArray × Cursor × Digest64 × Ext)
  | 0, c => do
    let (nonce,d,r) ← weight? h tries c
    return (nonce.val,c,d,r)
  | k+1, c => do
    let (nonce,d,r) ← weight? h tries c
    let (bs,out) ← draws? h tries k ⟨d,c.past ++ [r]⟩
    return (nonce.val ++ bs,out)

def make? (ctx : Context) (h : Head n) (tries : Nat) (t : Trace) (tree : ByteArray) :
    Option (Packet × Request) := do
  let (ns,c,link,lam) ← draws? h tries n ⟨h.state.link,[]⟩
  if len : c.past.length = n then
    let (proof,out) ← Prover.rounds? h tries c.past len link lam
      (Prover.message ctx h c.past lam t) n ⟨link,[],mix lam h.state.node⟩
    let targets := (List.range 32).map (row out.point t)
    let (nonce,d,_) ← batch? h tries out targets
    let p : Packet := ⟨tree,ns,proof,targets,by simp [targets],nonce⟩
    if out.point.length = n ∧ out.value = combine ctx h c.past lam out.point p.val then
      let req ← finish p out d
      return (p,req)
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

def prove? (n tries : Nat) (ctx : Context) (cm : Commitment) (t : Trace) :
    Option (ByteArray × Request) := do
  let (proof,req) ← generate? n tries ctx cm t
  if request? n ctx cm proof = some req ∧ req.value = eval req.point (packed n t) then
    return (proof,req)
  else none

/-- The prover never wraps a search index at the four-byte nonce boundary. -/
theorem reject_trials (n tries : Nat) (ctx : Context) (cm : Commitment) (t : Trace)
    (bad : 2^32 < tries) :
    generate? n tries ctx cm t = none ∧ prove? n tries ctx cm t = none := by
  have stop : generate? n tries ctx cm t = none := by
    simp [generate?, bad]
  simp [stop, prove?]

theorem prove_checked {tries : Nat} {ctx : Context} {cm : Commitment} {t : Trace}
    {proof : ByteArray} {req : Request}
    (gen : prove? n tries ctx cm t = some (proof,req)) :
    request? n ctx cm proof = some req ∧ proof.size = byteSize n ∧
    req.point.length = n+5 ∧ req.value = eval req.point (packed n t) := by
  unfold prove? at gen
  obtain ⟨⟨b,r⟩,_,gen⟩ := Option.bind_eq_some_iff.mp gen
  dsimp only at gen
  split at gen
  · next h =>
    cases gen
    exact ⟨h.1, (request_shape h.1).2.1, request_length h.1, h.2⟩
  · cases gen

end Cryptix.CertiAkita.OuterAir.Work
