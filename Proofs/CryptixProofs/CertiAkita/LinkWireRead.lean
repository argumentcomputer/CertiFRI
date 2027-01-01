import Cryptix.CertiAkita.LinkWire
import CryptixProofs.CertiAkita.LinkLiftArray

/-!
# Indexed report and diagonal decoding

Each position in a successful map of the wire reader has the
corresponding exact read result. The reported sign probes use
offset unsigned words, while the physical diagonals retain signed
two's complement decoding in component-major order.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Fp128 (F readScalar? le)
open WideAir (hashParts)


structure Reads {A : Type} (n : ℕ) (f : ℕ → Option A) (out : Array A) : Prop where
  size : out.size = n
  get : ∀ i, i < n → f i = out[i]?

private theorem list_reads {A : Type} {f : ℕ → Option A} {is : List ℕ} {xs : List A}
    (h : is.mapM f = some xs) :
    xs.length = is.length ∧ ∀ i, ∀ hi : i < is.length, f is[i] = xs[i]? := by
  induction is generalizing xs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | cons a is ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x,head,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,tail,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨len,get⟩ := ih tail
    refine ⟨congrArg Nat.succ len,?_⟩
    intro i hi
    cases i with
    | zero => exact head
    | succ j => exact get j (Nat.lt_of_succ_lt_succ hi)

theorem mapped {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : List A}
    (h : (List.range n).mapM f = some xs) : Reads n f xs.toArray := by
  obtain ⟨len,get⟩ := list_reads h
  refine ⟨by rw [List.size_toArray,len,List.length_range],?_⟩
  intro i hi
  have read := get i (by rw [List.length_range]; exact hi)
  rw [List.getElem_range] at read
  rw [List.getElem?_toArray]
  exact read

theorem Reads.at_index {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : Array A}
    (h : Reads n f xs) (i : ℕ) (hi : i < n) :
    f i = some (xs[i]'(by rw [h.size]; exact hi)) := by
  rw [h.get i hi,Array.getElem?_eq_getElem (hi.trans_eq h.size.symm)]

theorem Reads.forall_mem {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : Array A}
    (h : Reads n f xs) {P : A → Prop} (valid : ∀ i x, f i = some x → P x) :
    ∀ x ∈ xs, P x := by
  intro x mem
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
  exact valid i _ (h.at_index i (hi.trans_eq h.size))

theorem report_read {wire : ByteArray} {i : ℕ} {x : ℤ}
    (h : report? wire i = some x) :
    x.natAbs ≤ reportBound ∧
    ∃ raw, unsigned? wire (4 + 11*i) 11 = some raw ∧ x = (raw : ℤ) - reportBound := by
  obtain ⟨raw,read,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨by assumption,raw,read,rfl⟩
  · contradiction

theorem moment_read {wire : ByteArray} {i : ℕ} {x : ℤ}
    (h : moment? wire i = some x) :
    x.natAbs ≤ momentBound ∧
    ∃ raw, unsigned? wire (momentsStart + 16*i) 16 = some raw ∧ x = signed128 raw := by
  obtain ⟨raw,read,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨by assumption,raw,read,rfl⟩
  · contradiction

theorem bounded_moments {wire : ByteArray} {xs : Array ℤ}
    (h : Reads (componentCount*momentCount) (moment? wire) xs) :
    LinkLift.Bounded (LinkLift.unflatten xs) := by
  apply (LinkLift.bounded_iff h.size).mpr
  exact h.forall_mem fun _ _ read => (moment_read read).1

end Cryptix.CertiAkita.LinkWire
