import CryptixProofs.CertiAkita.LinkLiftBounds
import CryptixProofs.CertiAkita.LinkLiftGold
import CryptixProofs.CertiAkita.LinkSignCell

/-!
# Deterministic change of field for a weighted matrix opening

The committed fp128 entries fix one centered representative for four
times each cell. Only this integer is moved to the quintic field, where
the scaling is undone. All weights are public. The small-cell condition
and authentication of the claimed fp128 opening are separate obligations.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.P3

variable {I J : Type*}

def lifted (X : I → J → K) (i : I) (j : J) : ℤ := (4 * X i j).valMinAbs

def gold (x : K) : Fp5Model := ((4*x).valMinAbs : Fp5Model) / 4

theorem four_ne : (4 : Fp5Model) ≠ 0 := by
  intro h
  have cast : ((4 : ℕ) : Fp5Model) = ((0 : ℕ) : Fp5Model) := by simpa using h
  have bad := Fp5Model.natCast_inj (by decide : 4 < Goldilocks.order)
    (by decide : 0 < Goldilocks.order) cast
  exact (by decide : (4 : ℕ) ≠ 0) bad

theorem gold_eq {x : K} {y : ℤ} (hy : y.natAbs ≤ 2^85) (value : (y : K) = 4*x) :
    gold x = (y : Fp5Model) / 4 := by rw [gold,LinkSign.centered hy value]

theorem gold_scaled (x : K) : 4 * gold x = ((4*x).valMinAbs : Fp5Model) := by
  rw [gold,mul_div_cancel₀ _ four_ne]

theorem lifted_cast (X : I → J → K) (i : I) (j : J) : (lifted X i j : K) = 4 * X i j :=
  ZMod.coe_valMinAbs _

theorem lifted_small {X : I → J → K} (small : ∀ i j, LinkSign.Small (4 * X i j)) :
    ∀ i j, (lifted X i j).natAbs ≤ 2^85 :=
  fun i j => (LinkSign.small_iff _).mp (small i j)

def Bounded (d : Diagonals) := ∀ k t, (d k t).natAbs ≤ cap

theorem bounded_injective {d e : Diagonals} (hd : Bounded d) (he : Bounded e)
    (same : ∀ k t, (d k t : K) = (e k t : K)) : d = e := by
  funext k t
  exact unique (hd k t) (he k t) (same k t)

variable [Fintype I] [Fintype J]

def table (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model) :=
  D (lifted X) A B

def weighted (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model) :=
  ∑ i, ∑ j, gold (X i j) * A i * B j

theorem reduce_D_fp (X : I → J → K) (Y : I → J → ℤ) (A : I → Fp5Model) (B : J → Fp5Model)
    (small : ∀ i j, (Y i j).natAbs ≤ 2^85) (linked : ∀ i j, (Y i j : K) = 4 * X i j) :
    reduce (D Y A B) = weighted X A B := by
  rw [reduce_D,weighted]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gold_eq (small i j) (linked i j)]

theorem table_bounded {X : I → J → K} (A : I → Fp5Model) (B : J → Fp5Model)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32)
    (small : ∀ i j, LinkSign.Small (4 * X i j)) : Bounded (table X A B) :=
  D_bound A B cells (lifted_small small)

theorem table_eval (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model) (r s : K) :
    eval (table X A B) r s = 4 * separated X A B r s :=
  eval_D_fp X _ A B (lifted_cast X) r s

theorem table_reduce (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model) :
    reduce (table X A B) = weighted X A B := reduce_D (lifted X) A B

theorem table_iff {X : I → J → K} (A : I → Fp5Model) (B : J → Fp5Model)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32)
    (small : ∀ i j, LinkSign.Small (4 * X i j)) (d : Diagonals) :
    d = table X A B ↔ Bounded d ∧ ∀ k t,
      (d k t : K) = 4 * ∑ i, ∑ j, X i j * (kernel (A i) (B j) k t : K) := by
  have ok := table_bounded A B cells small
  have model := cast_D X _ A B (lifted_cast X)
  constructor
  · rintro rfl
    exact ⟨ok,model⟩
  · rintro ⟨bounded,values⟩
    exact bounded_injective bounded ok fun k t => (values k t).trans (model k t).symm

end Cryptix.CertiAkita.LinkLift
