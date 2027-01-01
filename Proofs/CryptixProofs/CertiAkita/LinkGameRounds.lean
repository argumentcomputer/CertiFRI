import CryptixProofs.CertiAkita.LinkGameReplay

/-!
# The absorption chain and the index-three streams

The coefficient function reads only the original bytes. Its default
values have no effect on any live index in a successful run. Every
live index reads both canonical scalars and the first successful
counter trial from the row selected by the new state.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


def coeffs (wire : ByteArray) (i : ℕ) : F × F :=
  ((readScalar? wire (start i)).getD 0,(readScalar? wire (start i+16)).getD 0)

def stateAt (H : Full) (wire : ByteArray) (initial : Digest64) : ℕ → Digest64
  | 0 => initial
  | i+1 => H (.inl (.step ⟨stateAt H wire initial i,Fin.ofNat 32 i,
      (coeffs wire i).1,(coeffs wire i).2⟩))

def AtRound (H : Full) (wire : ByteArray) (initial : Digest64) (i : ℕ)
    (values : Option (Array F)) (point : Option F) : Prop :=
  ∃ hi : i < 32, ∃ c0 c2 x : F,
    values = some #[c0,c2] ∧ point = some x ∧
    readScalar? wire (start i) = some c0 ∧
    readScalar? wire (start i+16) = some c2 ∧
    coeffs wire i = (c0,c2) ∧
    LinkWire.body wire i = Fp128.le 16 c0.val ++ Fp128.le 16 c2.val ∧
    stateAt H wire initial (i+1) =
      H (.inl (.step ⟨stateAt H wire initial i,⟨i,hi⟩,c0,c2⟩)) ∧
    LinkDigest.read (row H (stateAt H wire initial (i+1))) = some x

structure Ordered (H : Full) (wire : ByteArray) (initial : Digest64) (n : ℕ)
    (out : Rounds) : Prop where
  last : toDigest out.state = stateAt H wire initial n
  bodies : out.bodies.size = n
  point : out.point.size = n
  round : ∀ i, i < n → AtRound H wire initial i out.bodies[i]? out.point[i]?

variable {H : Full} {wire : ByteArray} {initial : Digest64} {n : ℕ} {prev out : Rounds}

attribute [local irreducible] LinkDigest.read readScalar?

theorem coefficients {c0 c2 : F} (left : readScalar? wire (start n) = some c0)
    (right : readScalar? wire (start n+16) = some c2) : coeffs wire n = (c0,c2) := by
  rw [coeffs,left,right]
  rfl

theorem transition {c0 c2 : F} (H : Full) (initial : Digest64) (hi : n < 32)
    (left : readScalar? wire (start n) = some c0)
    (right : readScalar? wire (start n+16) = some c2) :
    stateAt H wire initial (n+1) =
      H (.inl (.step ⟨stateAt H wire initial n,⟨n,hi⟩,c0,c2⟩)) := by
  have index : Fin.ofNat 32 n = ⟨n,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [stateAt,index,coefficients left right]

private theorem push_step {c0 c2 x : F} {d : Digest64}
    (h : Ordered H wire initial n prev) (hi : n < 32)
    (left : readScalar? wire (start n) = some c0)
    (right : readScalar? wire (start n+16) = some c2)
    (eq : d = stateAt H wire initial (n+1))
    (hit : LinkDigest.read (row H d) = some x) :
    Ordered H wire initial (n+1)
      ⟨toP3Digest d,prev.bodies.push #[c0,c2],prev.point.push x⟩ := by
  refine ⟨(ofP3Digest_toP3Digest d).trans eq,?_,?_,?_⟩
  · exact (Array.size_push _).trans (congrArg Nat.succ h.bodies)
  · exact (Array.size_push _).trans (congrArg Nat.succ h.point)
  · intro i live
    change AtRound H wire initial i (prev.bodies.push #[c0,c2])[i]? (prev.point.push x)[i]?
    by_cases earlier : i < n
    · rw [Array.getElem?_push_lt (earlier.trans_eq h.bodies.symm),
        Array.getElem?_push_lt (earlier.trans_eq h.point.symm)]
      have keep := h.round i earlier
      rw [Array.getElem?_eq_getElem (earlier.trans_eq h.bodies.symm),
        Array.getElem?_eq_getElem (earlier.trans_eq h.point.symm)] at keep
      exact keep
    · obtain rfl : i = n := by omega
      refine ⟨hi,c0,c2,x,?_,?_,left,right,coefficients left right,
        LinkWire.body_canonical left right,transition H initial hi left right,?_⟩
      · rw [← h.bodies,Array.getElem?_push_size]
      · rw [← h.point,Array.getElem?_push_size]
      · rw [← eq]
        exact hit

theorem Ordered.step (h : Ordered H wire initial n prev)
    (read : round? H wire prev n = some out) : Ordered H wire initial (n+1) out := by
  obtain ⟨c0,left,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c2,right,read⟩ := Option.bind_eq_some_iff.mp read
  split at read
  · rename_i hi
    obtain ⟨x,hit,read⟩ := Option.bind_eq_some_iff.mp read
    obtain rfl := Option.some.inj read
    have eq : H (.inl (.step ⟨toDigest prev.state,⟨n,hi⟩,c0,c2⟩)) =
        stateAt H wire initial (n+1) := by
      rw [h.last]
      exact (transition H initial hi left right).symm
    exact push_step h hi left right eq hit
  · contradiction

theorem ordered {first : P3.Digest64}
    (h : (List.range n).foldlM (round? H wire) (Rounds.mk first #[] #[]) = some out) :
    Ordered H wire (toDigest first) n out := by
  induction n generalizing out with
  | zero =>
    rw [List.range_zero,List.foldlM_nil] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl,rfl,rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    rw [List.range_succ,List.foldlM_append] at h
    obtain ⟨a,previous,h⟩ := Option.bind_eq_some_iff.mp h
    rw [List.foldlM_cons] at h
    obtain ⟨b,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact (ih previous).step read

end Cryptix.CertiAkita.LinkGame
