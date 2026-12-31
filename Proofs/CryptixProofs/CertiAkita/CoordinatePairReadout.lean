import CryptixProofs.CertiAkita.CoordinatePairCubic

/-!
# The two recorded replies and the exact repeated-word loss

The first measurement records the B inputs and folded response. The
second is on the resulting state. On the diagonal, the second check
accepts every retained branch of the first measurement, so the exact
charge is the first acceptance probability divided by the word count.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair

open OuterAir
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical

def tape (c d : Seed) : Fin 2 → Seed := Fin.cases c (fun _ => d)

theorem accept_record {S C A : Type} [Fintype S] (U : Strategy S C A)
    (V : C → A → Prop) (c : C) (a : A) (x : State S) :
    U.accept V c (U.record V c a x) = U.record V c a x := by
  apply (U.act c).injective
  simp only [Strategy.accept,Strategy.record,LinearIsometryEquiv.apply_symm_apply]
  ext j
  let P := V c a ∧ U.read c j = a
  let _ : Decidable P := Classical.propDecidable _
  change (if V c (U.read c j) then (if P then U.act c x j else 0) else 0) =
    (if P then U.act c x j else 0)
  by_cases h : P
  · have v : V c (U.read c j) := h.2.symm ▸ h.1
    rw [ite_eq_left v]
  · simp only [ite_eq_right h,ite_self]

theorem repeated {S A : Type} [Fintype S] [Fintype A] (U : Strategy S Seed A)
    (V : Seed → A → Prop) (c : Seed) (x : State S) :
    U.mass V (tape c c) x = ‖U.accept V c x‖^2 := by
  rw [Strategy.mass_succ]
  simp only [Strategy.mass_one]
  change (∑ a, ‖U.accept V c (U.record V c a x)‖^2) = _
  simp only [accept_record,Strategy.record_sq]

variable {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Seed Reply) (x : State S)

def recorded := pairAvg i fun c d => U.mass (check s t) (tape c d) x

def duplicate := pairAvg i fun c d =>
  if c i = d i then U.mass (check s t) (tape c d) x else 0

def two := pairAvg i fun c d =>
  if c i = d i then 0 else U.mass (check s t) (tape c d) x

def readGame (read : Bool) :=
  pairAvg i fun c d => U.oneReadout (check s t) (tape c d) x read

def advantage := |readGame s t i U x false - readGame s t i U x true|

theorem duplicate_exact : duplicate s t i U x = oneShot s t U x / 2^128 := by
  rw [oneShot,←diagonal i]
  unfold duplicate pairAvg
  refine congrArg avg (funext fun c => congrArg avg (funext fun a => ?_))
  by_cases h : c i = a
  · subst a
    simp only [replace,Function.update_eq_self,repeated]
  · simp only [replace,Function.update_self,ite_eq_right h]

theorem recorded_split :
    recorded s t i U x = two s t i U x + duplicate s t i U x := by
  rw [recorded,two,duplicate,←add]
  apply congrArg (pairAvg i)
  funext c d
  split <;> simp

theorem readout_identity :
    coherent s t i U x = two s t i U x + oneShot s t U x / 2^128 +
      (readGame s t i U x false - readGame s t i U x true) := by
  rw [←duplicate_exact,←recorded_split,coherent,recorded,readGame,readGame,←sub,←add]
  apply congrArg (pairAvg i)
  funext c d
  have h := U.oneReadout_difference (check s t) (tape c d) x
  rw [Nat.cast_one,one_mul] at h
  exact sub_eq_iff_eq_add'.mp h

theorem pair_branch {r : ℝ} (hr : 0 ≤ r) :
    3*r^2 * oneShot s t U x - 2*r^3 * ‖x‖^2 -
      (readGame s t i U x false - readGame s t i U x true) - oneShot s t U x / 2^128 ≤
      two s t i U x := by
  have h := coherent_branch s t i U x hr
  rw [readout_identity] at h
  linarith only [h]

theorem pair_cube (hx : ‖x‖^2 = 1) :
    (oneShot s t U x)^3 - advantage s t i U x - oneShot s t U x / 2^128 ≤
      two s t i U x := by
  have h := coherent_cube s t i U x hx
  rw [readout_identity] at h
  have read : readGame s t i U x false - readGame s t i U x true ≤
      advantage s t i U x := le_abs_self _
  linarith only [h,read]

theorem common_basis (basis : ∀ c d, U.act c = U.act d) :
    advantage s t i U x = 0 := by
  have eq : readGame s t i U x false = readGame s t i U x true :=
    congrArg (pairAvg i) (funext fun c => funext fun d =>
      U.common_basis_equal (check s t) (tape c d) x basis)
  rw [advantage,eq,sub_self,abs_zero]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair
