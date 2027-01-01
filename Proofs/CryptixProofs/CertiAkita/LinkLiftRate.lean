import CryptixProofs.CertiAkita.LinkLift
import CryptixProofs.CertiAkita.LinkLiftRoots

/-!
# A fixed false diagonal table passes at most a 130 / |L| fraction

The table is fixed before the two independent uniform field challenges.
One wrong row gives a degree-126 discrepancy in the bit variable. Away
from those roots the degree-four polynomial in the component variable
has a wrong coefficient. This is a counting argument. It does not assume
the concrete transcript samples those field points uniformly.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3

variable {L : Type*} [Field L]

def row (d : Diagonals) (r : L) (k : Fin 5) : L :=
  ∑ t : Fin 127, (d k t : L) * r^t.val

theorem eval_rows (d : Diagonals) (r s : L) :
    evalAt d r s = ∑ k : Fin 5, row d r k * s^k.val := by
  simp only [evalAt,row,Finset.sum_mul]

variable {d e : Diagonals}

theorem cast_difference (φ : K →+* L) (hd : Bounded d) (he : Bounded e) (ne : d ≠ e) :
    ∃ k t, (d k t : L) ≠ (e k t : L) := by
  by_contra! same
  apply ne
  apply bounded_injective hd he
  intro k t
  apply φ.injective
  rw [map_intCast,map_intCast,same]

theorem mismatch_extension_rate [Fintype L] (φ : K →+* L) (hd : Bounded d) (he : Bounded e)
    (ne : d ≠ e) :
    FractionLE (fun z : L × L => evalAt d z.1 z.2 = evalAt e z.1 z.2)
      (130 / (Fintype.card L : ℝ)) := by
  obtain ⟨k,t,wrong⟩ := cast_difference φ hd he ne
  have first : FractionLE (fun r : L => row d r k = row e r k)
      (126 / (Fintype.card L : ℝ)) := by
    simpa only [row,Nat.cast_ofNat] using
      univariate_rate (n := 126) (fun j => (d k j : L)) (fun j => (e k j : L)) ⟨t,wrong⟩
  have second (r : L) (miss : row d r k ≠ row e r k) :
      FractionLE (fun s => evalAt d r s = evalAt e r s) (4 / (Fintype.card L : ℝ)) := by
    simpa only [eval_rows,Nat.cast_ofNat] using
      univariate_rate (n := 4) (row d r) (row e r) ⟨k,miss⟩
  have rate := pair_rate (fun r : L => row d r k = row e r k)
    (fun z : L × L => evalAt d z.1 z.2 = evalAt e z.1 z.2)
    (δ := 4 / (Fintype.card L : ℝ)) (by positivity) first second
  exact rate.mono_right (le_of_eq (by rw [← add_div]; norm_num))

theorem mismatch_rate (hd : Bounded d) (he : Bounded e) (ne : d ≠ e) :
    FractionLE (fun z : K × K => eval d z.1 z.2 = eval e z.1 z.2)
      (130 / (Fp128.q : ℝ)) := by
  have card : Fintype.card K = Fp128.q := ZMod.card _
  simpa only [eval,card] using mismatch_extension_rate (RingHom.id K) hd he ne

variable {I J : Type*} [Fintype I] [Fintype J]

theorem false_opening_rate (X : I → J → K) (A : I → Fp5Model) (B : J → Fp5Model)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32)
    (small : ∀ i j, LinkSign.Small (4 * X i j))
    (hd : Bounded d) (wrong : reduce d ≠ weighted X A B) :
    FractionLE (fun z : K × K => eval d z.1 z.2 = 4 * separated X A B z.1 z.2)
      (130 / (Fp128.q : ℝ)) := by
  have ne : d ≠ table X A B := fun eq => wrong ((congrArg reduce eq).trans (table_reduce ..))
  simpa only [table_eval] using mismatch_rate hd (table_bounded A B cells small) ne

end Cryptix.CertiAkita.LinkLift
