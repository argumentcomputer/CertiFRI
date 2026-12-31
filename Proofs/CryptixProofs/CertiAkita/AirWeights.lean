import Cryptix.CertiAkita.Air
import CryptixProofs.CertiAkita.AirMle

/-!
# Detecting arithmetic residuals and a false GKR endpoint

At each row-coordinate draw, a nonzero residual on some continuation
can vanish on every continuation for at most one scalar. At the last
draw the two leaf discrepancies and fourteen gate values are coefficients
of one polynomial of degree at most fifteen. Both bounds count the work
predicate in the very same digest as the field draw.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

set_option exponentiation.threshold 512

def GatesOK (n : ℕ) (t : Trace) : Prop :=
  ∀ j < 14, ∀ i < 2^n, gateColumn t j i = 0

/-- Some continuation of the current point witnesses a nonzero gate. -/
def Live (n : ℕ) (t : Trace) (past : List Ext) : Prop :=
  ∃ j < 14, ∃ xs : List Ext, past.length + xs.length = n ∧
    eval (past ++ xs) (gateColumn t j) ≠ 0

private theorem recover_cells (n : ℕ) (f : Values)
    (zero : ∀ u : List Ext, u.length = n → eval u f = 0) :
    ∀ i < 2^n, f i = 0 := by
  induction n generalizing f with
  | zero =>
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    exact zero [] rfl
  | succ n ih =>
    intro i hi
    rw [Nat.pow_succ] at hi
    have h0 : f (2*(i/2)) = 0 := by
      refine ih (fun k => f (2*k)) ?_ (i/2) (by omega)
      intro u hu
      simpa [eval] using zero (0::u) (by simp [hu])
    have h1 : f (2*(i/2)+1) = 0 := by
      refine ih (fun k => f (2*k+1)) ?_ (i/2) (by omega)
      intro u hu
      simpa [eval] using zero (1::u) (by simp [hu])
    rcases show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega with he|he
    · exact he ▸ h0
    · exact he ▸ h1

theorem gates_ok {n : ℕ} {t : Trace} (h : ¬Live n t []) : GatesOK n t := by
  intro j hj
  exact recover_cells n _ fun u hu => by_contra fun ne =>
    h ⟨j,hj,u,by simpa using hu,ne⟩

def lost (n : ℕ) (t : Trace) (past : List Ext) (d : Digest64) : Prop :=
  Live n t past ∧ ∃ r, OuterRound.draw? d = some r ∧ ¬Live n t (past ++ [r])

private theorem killed {n : ℕ} {t : Trace} {past : List Ext} {j : ℕ}
    {r : Ext} (dead : ¬Live n t (past ++ [r])) (hj : j < 14) (xs : List Ext)
    (len : past.length + (xs.length+1) = n) :
    eval (past ++ r :: xs) (gateColumn t j) = 0 := by
  by_contra ne
  exact dead ⟨j,hj,xs,by simp only [List.length_append,List.length_singleton]; omega,
    by simpa only [List.append_assoc,List.singleton_append] using ne⟩

private theorem unique_zero {a b r s x : Ext} (nonzero : (1-x)*a+x*b ≠ 0)
    (hr : (1-r)*a+r*b = 0) (hs : (1-s)*a+s*b = 0) : r = s := by
  by_contra ne
  have eq : (r-s)*(b-a) = 0 := by
    calc
      _ = ((1-r)*a+r*b) - ((1-s)*a+s*b) := by ring
      _ = 0 := by rw [hr,hs,sub_self]
  have ba := sub_eq_zero.mp ((_root_.mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))
  rw [ba] at nonzero hr
  exact nonzero (by linear_combination hr)

theorem lost_rate_one (n : ℕ) (t : Trace) (past : List Ext) (short : past.length < n) :
    FractionLE (lost n t past) (1 / 2^268) := by
  by_cases any : ∃ d, lost n t past d
  · obtain ⟨_,⟨j,hj,xs,len,hx⟩,r,_,hr⟩ := any
    cases xs with
    | nil => simp at len; omega
    | cons x xs =>
      have zr := killed hr hj xs len
      rw [eval_affine] at hx zr
      have rate := OuterRound.draw_rate {r} 1 (by simp)
      rw [Nat.cast_one] at rate
      refine rate.mono_left ?_
      rintro d ⟨_,s,hs,dead⟩
      have zs := killed dead hj xs len
      rw [eval_affine] at zs
      exact ⟨s,hs,Finset.mem_singleton.mpr (unique_zero hx zs zr)⟩
  · exact (FractionLE.false.mono_left (fun d h => any ⟨d,h⟩)).mono_right (by positivity)

theorem lost_rate (n : ℕ) (t : Trace) (past : List Ext) (short : past.length < n) :
    FractionLE (lost n t past) (31 / 2^268) :=
  (lost_rate_one n t past short).mono_right (by gcongr; norm_num)

open Polynomial

private theorem polynomial_coeff (cs : List Ext) (j : ℕ) :
    (OuterRound.polynomial cs).coeff j = cs[j]?.getD 0 := by
  induction cs generalizing j with
  | nil => simp [OuterRound.polynomial]
  | cons a as ih =>
    cases j with
    | zero => simp [OuterRound.polynomial]
    | succ j => simp [OuterRound.polynomial, ih, coeff_X_mul]

def gap (t : Trace) (ys : List Ext) (a b : Node) :=
  OuterRound.polynomial ((a.num - b.num) :: (a.den - b.den) :: residual ys t)

theorem gap_ne {n : ℕ} (t : Trace) (ys : List Ext) (len : ys.length = n)
    (a b : Node) (bad : a ≠ b ∨ Live n t ys) : gap t ys a b ≠ 0 := by
  intro hz
  have coef (j : ℕ) := congrArg (fun p : Polynomial Ext => p.coeff j) hz
  unfold gap at coef
  rcases bad with ne|⟨j,hj,xs,hx,hne⟩
  · have hn := coef 0
    have hd := coef 1
    simp [polynomial_coeff] at hn hd
    cases a; cases b
    exact ne ((Node.mk.injEq ..).mpr ⟨sub_eq_zero.mp hn, sub_eq_zero.mp hd⟩)
  · have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    apply hne
    have hm := coef (j+2)
    simp [polynomial_coeff, residual, List.getElem?_cons_succ, hj] at hm
    simpa only [List.append_nil] using hm

def mixed (n : ℕ) (t : Trace) (ys : List Ext) (a b : Node) (d : Digest64) : Prop :=
  (a ≠ b ∨ Live n t ys) ∧ ∃ r, OuterRound.draw? d = some r ∧
    mix r a + r*r*OuterRound.horner r (residual ys t) = mix r b

theorem mixed_rate (n : ℕ) (t : Trace) (ys : List Ext) (len : ys.length = n)
    (a b : Node) : FractionLE (mixed n t ys a b) (31 / 2^268) := by
  by_cases bad : a ≠ b ∨ Live n t ys
  · have deg : (gap t ys a b).natDegree ≤ 15 := by
      apply (OuterRound.polynomial_degree _ _).trans
      simp [residual]
    have hs : (gap t ys a b).roots.toFinset.card ≤ 31 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg.trans (by decide)))
    have rate := OuterRound.draw_rate _ 31 hs
    rw [Nat.cast_ofNat] at rate
    refine rate.mono_left ?_
    rintro d ⟨_,r,hd,eq⟩
    refine ⟨r,hd,?_⟩
    rw [Multiset.mem_toFinset, mem_roots (gap_ne t ys len a b bad)]
    change (gap t ys a b).eval r = 0
    rw [gap, OuterRound.polynomial_eval, OuterRound.horner, OuterRound.horner]
    unfold mix at eq
    linear_combination eq
  · exact (FractionLE.false.mono_left (fun _ h => bad h.1)).mono_right (by positivity)

end Cryptix.CertiAkita.OuterAir
