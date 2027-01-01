import Cryptix.CertiAkita.Fp128Codec
import CryptixProofs.CertiAkita.LinkWireDraw

/-!
# Ordered quadratic round replay

The state before round i is the result of hashing exactly the first
i bodies. The state after that round absorbs the canonical encodings
of c0 and c2, then supplies the first accepted challenge at index 3.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Fp128 (F readScalar? le)
open WideAir (hashParts)


def body (wire : ByteArray) (i : ℕ) :=
  wire.extract (roundsStart+32*i) (roundsStart+32*i+32)

def stateAt (wire : ByteArray) (initial : Digest64) : ℕ → Digest64
  | 0 => initial
  | i+1 => stepHash (stateAt wire initial i) i (body wire i)

def AtRound (wire : ByteArray) (initial : Digest64) (i : ℕ)
    (coeffs : Option (Array F)) (point : Option F) : Prop :=
  ∃ c0 c2 x, coeffs = some #[c0,c2] ∧ point = some x ∧
    body wire i = le 16 c0.val ++ le 16 c2.val ∧
    draw? (stateAt wire initial (i+1)) 3 = some x ∧
    Earliest (fieldTrial (stateAt wire initial (i+1)) 3) x

structure Ordered (wire : ByteArray) (initial : Digest64) (n : ℕ) (out : Rounds) : Prop where
  last : out.state = stateAt wire initial n
  bodies : out.bodies.size = n
  point : out.point.size = n
  round : ∀ i, i < n → AtRound wire initial i out.bodies[i]? out.point[i]?

variable {wire : ByteArray} {initial : Digest64} {n : ℕ} {prev out : Rounds}

theorem body_canonical {i : ℕ} {c0 c2 : F}
    (a : readScalar? wire (roundsStart+32*i) = some c0)
    (b : readScalar? wire (roundsStart+32*i+16) = some c2) :
    body wire i = le 16 c0.val ++ le 16 c2.val := by
  rw [← (Fp128.readScalar?_iff ..).mp a,← (Fp128.readScalar?_iff ..).mp b]
  exact ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega)

attribute [local irreducible] WideAir.hashParts stepHash draw? Fp128.readScalar?

private theorem push_step {c0 c2 x : F} {state : Digest64}
    (h : Ordered wire initial n prev)
    (left : readScalar? wire (roundsStart+32*n) = some c0)
    (right : readScalar? wire (roundsStart+32*n+16) = some c2)
    (eq : state = stateAt wire initial (n+1))
    (hit : draw? (stateAt wire initial (n+1)) 3 = some x) :
    Ordered wire initial (n+1) ⟨state,prev.bodies.push #[c0,c2],prev.point.push x⟩ := by
  refine ⟨eq,?_,?_,?_⟩
  · exact (Array.size_push _).trans (congrArg Nat.succ h.bodies)
  · exact (Array.size_push _).trans (congrArg Nat.succ h.point)
  · intro i hi
    change AtRound wire initial i (prev.bodies.push #[c0,c2])[i]? (prev.point.push x)[i]?
    by_cases earlier : i < n
    · rw [Array.getElem?_push_lt (earlier.trans_eq h.bodies.symm),
        Array.getElem?_push_lt (earlier.trans_eq h.point.symm)]
      have keep := h.round i earlier
      rw [Array.getElem?_eq_getElem (earlier.trans_eq h.bodies.symm),
        Array.getElem?_eq_getElem (earlier.trans_eq h.point.symm)] at keep
      exact keep
    · obtain rfl : i = n := by omega
      refine ⟨c0,c2,x,?_,?_,body_canonical left right,hit,draw_first hit⟩
      · rw [← h.bodies,Array.getElem?_push_size]
      · rw [← h.point,Array.getElem?_push_size]

theorem Ordered.step (h : Ordered wire initial n prev) (read : round? wire prev n = some out) :
    Ordered wire initial (n+1) out := by
  obtain ⟨c0,left,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c2,right,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨x,draw,read⟩ := Option.bind_eq_some_iff.mp read
  obtain rfl := Option.some.inj read
  have eq : stepHash prev.state n (body wire n) = stateAt wire initial (n+1) := by
    rw [h.last,stateAt]
  have hit : draw? (stateAt wire initial (n+1)) 3 = some x := by
    rw [← eq]
    exact draw
  exact push_step h left right eq hit

theorem ordered
    (h : (List.range n).foldlM (round? wire) (Rounds.mk initial #[] #[]) = some out) :
    Ordered wire initial n out := by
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

end Cryptix.CertiAkita.LinkWire
