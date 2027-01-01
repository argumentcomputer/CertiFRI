import Cryptix.CertiAkita.QuadWire
import CryptixProofs.CertiAkita.QuadBatch
import CryptixProofs.CertiAkita.LinkKernelHorner

/-!
# The executable p275 header claim

Both Horner loops preserve component-major ordering. Probe powers
start at one, after the full bivariate diagonal evaluation.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadBatch

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p K E L model)
open QuadDraw (Limited)
open LinkLift (Diagonals evalAt row)
open scoped Classical


open QuadField (model_add model_mul model_embed model_zero model_neg scalar_nat)
open QuadWire (Header signed horner initial)
open LinkLift (unflatten)

theorem model_signed (x : ℤ) : model (signed x) = (x : L) := by
  cases x with
  | ofNat n =>
    rw [signed,model_embed,scalar_nat,map_natCast]
    exact (Int.cast_natCast _).symm
  | negSucc n =>
    simp only [signed,model_neg,model_embed,scalar_nat,map_add,map_one,map_natCast,Int.cast_negSucc,
      Nat.cast_add,Nat.cast_one]

theorem foldr_model {A : Type} (f : A → E) (r : E) {n : ℕ} (xs : Fin n → A) :
    model ((List.ofFn xs).foldr (fun v acc => f v + r * acc) 0) =
      ∑ i : Fin n, model (f (xs i)) * model r ^ i.val := by
  induction n with
  | zero => simp [model_zero]
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,model_add,model_mul,ih,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,mul_one,Finset.mul_sum]
    apply congrArg (model (f (xs 0)) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ]
    ring

theorem horner_slice (r : E) {xs : Array ℤ} {start n : ℕ}
    (live : start + n ≤ xs.size) :
    model (horner r (xs.extract start (start+n))) =
      ∑ i : Fin n, (xs.getD (start+i.val) 0 : L) * model r ^ i.val := by
  rw [horner,← Array.foldr_toList,LinkKernel.slice_entries live,foldr_model signed]
  simp only [model_signed]

theorem horner_array (r : E) {xs : Array ℤ} {n : ℕ} (len : xs.size = n) :
    model (horner r xs) = ∑ i : Fin n, (xs.getD i.val 0 : L) * model r ^ i.val := by
  have h := horner_slice r (xs := xs) (start := 0) (n := n) (by omega)
  simpa only [Nat.zero_add,Array.extract_eq_self_of_le len.le] using h

def component (t : Header) (k : Fin 5) : E :=
  horner t.r (t.moments.extract (k.val * LinkWire.momentCount)
    ((k.val + 1) * LinkWire.momentCount))

def constant (t : Header) : E :=
  (Array.ofFn (component t)).foldr (fun v acc => v + t.s * acc) 0

theorem model_component (t : Header) (len : t.moments.size = 5*127) (k : Fin 5) :
    model (component t k) =
      ∑ i : Fin 127, (unflatten t.moments k i : L) * model t.r ^ i.val := by
  rw [component,LinkWire.momentCount,Nat.succ_mul]
  exact horner_slice t.r (xs := t.moments) (start := k.val * 127) (n := 127) (by omega)

theorem model_constant (t : Header) (len : t.moments.size = 5*127) :
    model (constant t) = evalAt (unflatten t.moments) (model t.r) (model t.s) := by
  rw [constant,← Array.foldr_toList,Array.toList_ofFn]
  refine (foldr_model id t.s (component t)).trans ?_
  rw [evalAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [id_eq,model_component t len,Finset.sum_mul]

theorem model_reports (t : Header) (len : t.reports.size = 704) :
    model (t.w * horner t.w t.reports) =
      ∑ i : Fin 704, model t.w ^ (i.val+1) * (t.reports.getD i.val 0 : L) := by
  rw [model_mul,horner_array _ len,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem initial_eq (h : Header) (signs : h.reports.size = 704)
    (moments : h.moments.size = 5*127) :
    model (initial h) = eval (unflatten h.moments) (fun i => h.reports.getD i.val 0)
      (model h.r) (model h.s) (model h.w) := by
  change model (constant h + h.w * horner h.w h.reports) = _
  rw [eval,model_add,model_constant h moments,model_reports h signs]

end Cryptix.CertiAkita.QuadBatch
