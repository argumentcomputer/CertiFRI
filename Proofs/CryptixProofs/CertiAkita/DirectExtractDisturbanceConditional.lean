import CryptixProofs.CertiAkita.DirectExtractDisturbanceGentle

/-!
# The second measurement may depend on the first

After the first recording, the prover and oracle leave that register
untouched. For each first result choose a potentially different second
label, without measuring or normalizing the first branch. The omitted
mass is summed over all first labels before taking a square root.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

variable {W L K : Type}

def pick (f : Basis W → L) (ψ : QState (Basis (W × L))) : QState (Basis W) :=
  fun i => slice ψ (f i) i

variable [Fintype W] [Fintype L] [Fintype K]

theorem visible_pick (ψ : QState (Basis (W × L))) (P : W → Prop) (f : Basis W → L) :
    measProb (fun v => P v.2.2) (pick f ψ) ≤
    measProb (fun v => P v.2.2.1) ψ := by
  rw [measProb,measProb,slices]
  simp only [sqNorm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  let y := proj (fun v => P v.2.2.1) ψ
  let q := fun l => ‖slice y l i‖ ^ 2
  have nonneg : ∀ l ∈ (Finset.univ : Finset L), 0 ≤ q l :=
    fun _ _ => sq_nonneg _
  exact Finset.single_le_sum nonneg (Finset.mem_univ (f i))

variable (A : Prover Space Digest64 W) (r : Read W L) (s : Read (W × L) K) (H : Hash)

def choose (g : L → K) (i : Basis (W × L)) := g i.2.2.2

omit [Fintype W] [Fintype L] [Fintype K] in
theorem pick_query (g : L → K) (ψ : QState (Basis ((W × L) × K))) :
    pick (choose g) (query H ψ) = query H (pick (choose g) ψ) := rfl

omit [Fintype W] [Fintype L] [Fintype K] in
theorem pick_lift (g : L → K) (U : QState (Basis W) → QState (Basis W))
    (ψ : QState (Basis ((W × L) × K))) :
    pick (choose g) (liftStep (liftStep U) ψ) =
      liftStep U (pick (choose g) ψ) := rfl

theorem pick_first (g : L → K) :
    pick (choose g) (state (record s (record r A)) s.round H) =
      proj (fun i => s.label i = choose g i) (state (record r A) s.round H) := by
  funext i
  rw [pick,after_copy]
  rfl

theorem pick_succ (g : L → K) (ordered : r.round ≤ s.round) (n : ℕ) (after : s.round ≤ n) :
    pick (choose g) (state (record s (record r A)) (n+1) H) =
      (record r A).step (n+1)
        (query H (pick (choose g) (state (record s (record r A)) n H))) := by
  have late : n+1 ≠ r.round := by omega
  have step : (record r A).step (n+1) = liftStep (A.step (n+1)) := ite_eq_right late
  have sub : (record s (record r A)).step (n+1) =
      liftStep ((record r A).step (n+1)) := ite_eq_right (by omega : n+1 ≠ s.round)
  rw [state_eq,before_succ,sub,step,pick_lift,pick_query]

def conditionalMiss (g : L → K) :=
  measProb (fun i => s.label i ≠ choose g i) (state (record r A) s.round H)

theorem pick_distance (g : L → K) (ordered : r.round ≤ s.round)
    (n : ℕ) (after : s.round ≤ n) :
    normQ (state (record r A) n H -
      pick (choose g) (state (record s (record r A)) n H)) =
      Real.sqrt (conditionalMiss A r s H g) := by
  induction n, after using Nat.le_induction with
  | base =>
    rw [pick_first]
    have rest : state (record r A) s.round H -
        proj (fun i => s.label i = choose g i) (state (record r A) s.round H) =
        proj (fun i => s.label i ≠ choose g i) (state (record r A) s.round H) := by
      funext i
      by_cases eq : s.label i = choose g i <;> simp [proj,eq]
    rw [rest]
    rfl
  | succ n h ih =>
    let U := (record r A).step (n+1)
    have unit : IsUnitary (U ∘ query H) :=
      ((record r A).unitary (n+1)).comp (query_unitary H)
    rw [pick_succ _ _ _ _ g ordered n h,state_eq (record r A) H (n+1),before_succ]
    rw [← ih]
    change normQ ((U ∘ query H) _ - (U ∘ query H) _) = _
    rw [sub_eq_add_neg,← unit.map_neg,← unit.map_add,unit.preserve_normQ,sub_eq_add_neg]

def conditionalCharge (guess : Hash → L → K) :=
  (1 / (Fintype.card Hash : ℝ)) * ∑ G,
    2 * Real.sqrt (conditionalMiss A r s G (guess G))

theorem conditional_comparison (ordered : r.round ≤ s.round)
    (Q : ℕ) (after : s.round ≤ Q) (P : W × L → Hash → Prop) (guess : Hash → L → K) :
    probability (record r A) xor Q P ≤
      probability (record s (record r A)) xor Q (fun w => P w.1) +
        conditionalCharge A r s guess := by
  unfold probability conditionalCharge
  rw [← mul_add,← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G _ => ?_) (by positivity)
  have h := gentle (fun i => P i.2.2 G) (state (record r A) Q G)
    (pick (choose (guess G)) (state (record s (record r A)) Q G)) (state_unit _ _ _)
  rw [pick_distance _ _ _ _ _ ordered Q after] at h
  exact h.trans (add_le_add (visible_pick _ (fun w => P w G) _) le_rfl)

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
