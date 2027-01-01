import CryptixProofs.CertiAkita.DirectForkTailRecovery
import CryptixProofs.CertiAkita.DirectForkTailBorn

/-!
# Exact live width and measured support under a shared budget

The budget must accommodate at least one attempt per actual lane.
As soon as it does, a family has positive event mass precisely when
there is an accepted, positively measured anchor and one positively
measured changed reply per lane satisfying the event. The lower
bounds in the recovery module quantify how much mass is retained.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

theorem count_lower {a : Profile} {R : ℕ} (t : Delays a R) : width a ≤ count t := by
  have one : (∑ _i : Index a, (1:ℕ)) = width a := by simp [Index]
  exact one.symm.le.trans (Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le (t i).val))

private theorem present {I : Type} [Fintype I] {f : I → ℝ}
    (nn : ∀ i, 0 ≤ f i) (i : I) (yes : 0 < f i) : 0 < ∑ j, f j :=
  yes.trans_le (Finset.single_le_sum (f:=f) (fun j _ => nn j) (Finset.mem_univ _))

private theorem positive_average {I J B C : Type} [Fintype I] [Nonempty I]
    [Fintype J] [Fintype B] [Fintype C]
    (f : I → J → B → C → ℝ) (nn : ∀ i j b c, 0 ≤ f i j b c)
    (i : I) (j : J) (b : B) (c : C) (yes : 0 < f i j b c) :
    0 < avg (fun x => ∑ y, ∑ r, ∑ t, f x y r t) := by
  have last (x y r) : 0 ≤ ∑ t, f x y r t :=
    Finset.sum_nonneg fun t _ => nn x y r t
  have next (x y) : 0 ≤ ∑ r, ∑ t, f x y r t :=
    Finset.sum_nonneg fun r _ => last x y r
  have first (x) : 0 ≤ ∑ y, ∑ r, ∑ t, f x y r t :=
    Finset.sum_nonneg fun y _ => next x y
  exact div_pos (present first i
    (present (next i) j (present (last i j) b (present (nn i j b) c yes)))) (by positivity)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop) (R : ℕ)

theorem mass_positive (test : Event W a) :
    0 < mass A Q a d P R test ↔
    width a ≤ R ∧ ∃ (H : Hash) (w : W) (zs : Replies W a),
      Supported a d P H w zs ∧ Measured A Q a d H w zs ∧ test H w zs := by
  constructor
  · intro pos
    obtain ⟨H,t,w,zs,hit,fit,ok,good⟩ := mass_witness A Q a d P R pos
    have seen := ((weight_positive A Q a d P H t w zs).mp hit).2.2
    exact ⟨(count_lower t).trans fit,H,w,zs,ok,seen,good⟩
  rintro ⟨room,H,w,zs,ok,seen,good⟩
  let t : Delays a R := fun _ => ⟨0,(live_width a).1.trans_le room⟩
  have tally : count t = width a := by simp [count,t]
  have hit := (weight_positive A Q a d P H t w zs).mpr ⟨tally.trans_le room,ok,seen⟩
  unfold mass
  refine positive_average (fun G time x ys =>
    if test G x ys then weight A Q a d P G time x ys else 0) ?_ H t w zs ?_
  · intro G time x ys
    split
    · exact weight_nn ..
    · exact le_rfl
  · rwa [ite_eq_left good]

theorem insufficient (test : Event W a) (short : R < width a) :
    mass A Q a d P R test = 0 := by
  have no : ¬0 < mass A Q a d P R test :=
    fun hit => short.not_ge ((mass_positive A Q a d P R test).mp hit).1
  exact le_antisymm (le_of_not_gt no) (mass_nn ..)

/-- At a fixed seed, cache each anchor digest once. The remaining
charge includes every failed attempt and every retained attempt. -/
theorem work {limit first : ℕ} (t : Delays a R)
    (actual : ∀ i, Fin ((t i).val+1) → ℕ) (fit : count t ≤ R)
    (initial : first ≤ limit) (cap : ∀ i j, actual i j ≤ limit) :
    first + width a + (∑ i, ∑ j, actual i j) ≤ (1+R)*limit + width a := by
  have used : (∑ i, ∑ j, actual i j) ≤ R*limit := by
    refine le_trans ?_ (Nat.mul_le_mul_right limit fit)
    rw [count,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have each := Finset.sum_le_sum (s := Finset.univ) fun j _ => cap i j
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using each
  rw [add_mul,one_mul]
  omega

end Cryptix.CertiAkita.Direct.Fork.Tail
