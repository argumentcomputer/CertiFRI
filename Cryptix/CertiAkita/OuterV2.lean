import Cryptix.CertiAkita.OuterV2Wire

/-!
# Indexed GKR replay with work at every scalar draw

Every layer binds its incoming point to the chain requests. Fold requests
carry the sum-check point and child values. The final callback is responsible
for authenticating the returned node at exactly the returned point.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiBlake2b

abbrev Oracle := Key → Digest64

/-- Number of classical challenge queries on an accepting path. -/
def queries : Nat → Nat
  | 0 => 0
  | 1 => 2
  | d+2 => queries d + (d+3)

def descendWith (H : Oracle) (l : Layer) (link : Digest64) (v : Ext)
    (c : Children) (loNonce hiNonce : Nonce) : Option State := do
  let lo := H (.lo l link v c loNonce)
  let x ← OuterRound.draw? lo
  match c with
  | .two a b => return ⟨lo,x :: l.point,foldPair x a b⟩
  | .four a b u w =>
    let hi := H (.hi l lo c hiNonce)
    let y ← OuterRound.draw? hi
    return ⟨hi,x :: y :: l.point,foldQuad x y a b u w⟩

def Layer.atPoint (l : Layer) (p : List Ext) (h : p.length = l.n) : Layer :=
  { l with point := p, size := h }

def Layer.finish (l : Layer) (H : Oracle) (p : Packet l.fan) (lam : Ext)
    (out : OuterRound.Result) : Option State :=
  if h : out.point.length = l.n ∧
      equality l.point out.point * p.children.gate lam = out.value then
    descendWith H (l.atPoint out.point h.1) out.link out.value p.children p.lo p.hi
  else none

def Layer.run (l : Layer) (H : Oracle) (link : Digest64) (v : Node) (p : Packet l.fan) :
    Option State := do
  let seed := H (.mc l link v p.mc)
  let lam ← OuterRound.draw? seed
  let chain : OuterRound.Claim := ⟨seed,mix lam v,p.chain⟩
  let out ← chain.replayWith (fun k => H (.sc l lam k))
  l.finish H p lam out

def layerWith (H : Oracle) (anchor : Digest64) (fan : Fan) (n remain : Nat)
    (s : State) (b : ByteArray) : Option State :=
  if h : n < 256 ∧ remain < 256 ∧ s.point.length = n then
    let l : Layer := ⟨fan,n,remain,anchor,s.point,h.1,h.2.1,h.2.2⟩
    (parse? fan n b).bind (l.run H s.link s.node)
  else none

/-- At a recursive call on the prefix, one more four-way layer remains
between the prefix and the original leaf table. -/
def walkWith (H : Oracle) (anchor : Digest64) (s : State) (b : ByteArray) :
    Nat → Nat → Option State
  | 0, _ => some s
  | 1, k => layerWith H anchor .two 0 k s (b.extract 32 (byteSize 1))
  | d+2, k => do
    let prev ← walkWith H anchor s b d (k+1)
    layerWith H anchor .four d k prev (b.extract (byteSize d) (byteSize (d+2)))

def initial? (ctx : Context) (bits : Nat) (proof : ByteArray) : Option State := do
  if bits > 257 then return ← none
  if proof.size != byteSize bits then return ← none
  let den ← Ext.read? proof 0
  start? ctx bits den

def replayWith (H : Oracle) (ctx : Context) (bits : Nat) (proof : ByteArray) : Option State := do
  let s ← initial? ctx bits proof
  walkWith H ctx.anchor s proof bits 0

def verifyWith (H : Oracle) (ctx : Context) (bits : Nat) (proof : ByteArray)
    (check : State → Bool) : Bool :=
  (replayWith H ctx bits proof).any check

def replay? := replayWith Key.blake

def verify := verifyWith Key.blake

theorem initial_iff (ctx : Context) (bits : Nat) (proof : ByteArray) (s : State) :
    initial? ctx bits proof = some s ↔
    bits ≤ 257 ∧ proof.size = byteSize bits ∧ ∃ den root,
      proof.extract 0 32 = Ext.encode den ∧
      boundary? ctx.alpha ctx.beta ctx.publicEntries den = some root ∧
      s = ⟨hashWithPersonal rootDomain (ctx.input bits root),[],root⟩ := by
  unfold initial?
  split
  · next h => simp [show ¬bits ≤ 257 by omega]
  next h =>
    have small : bits ≤ 257 := by omega
    split
    · next len => simp [show proof.size ≠ byteSize bits by simpa using len]
    next len =>
      have eq : proof.size = byteSize bits := by simpa using len
      simp only [bind, Option.bind_eq_some_iff, start?, small, eq, ↓reduceIte,
        true_and, Ext.read_iff, Nat.zero_add, Option.map_eq_some_iff]
      constructor
      · rintro ⟨den,he,r,hb,hs⟩
        exact ⟨den,r,he,hb,hs.symm⟩
      · rintro ⟨den,r,he,hb,hs⟩
        exact ⟨den,he,r,hb,hs.symm⟩

theorem verify_iff (H : Oracle) (ctx : Context) (bits : Nat) (proof : ByteArray)
    (check : State → Bool) :
    verifyWith H ctx bits proof check = true ↔
    ∃ s, replayWith H ctx bits proof = some s ∧ check s = true :=
  Option.any_eq_true _ _

end Cryptix.CertiAkita.OuterGkr.V2
