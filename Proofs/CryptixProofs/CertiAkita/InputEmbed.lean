import CryptixProofs.CertiAkita.OracleWindow

/-!
# Run a finite prover on an injectively enlarged oracle domain

Split the ambient input register into the image of the embedding and
its complement. The lifted gates act as the prover on the image and
as the identity on the complement. The initial amplitudes outside the
image are zero, and the permutation oracle preserves this property.
Only the number of oracle calls is compared.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.InputEmbed

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open Restriction (partition Extra)
open scoped Classical

variable {X D R Y W : Type} (e : X ↪ D)

def inside (φ : QState (D × R)) : QState (X × R) :=
  fun s => φ (e s.1,s.2)

def outside (φ : QState (D × R)) : QState (Extra e × R) :=
  fun s => φ (partition e (.inr s.1),s.2)

def combine (ψ : QState (X × R)) (χ : QState (Extra e × R)) : QState (D × R) :=
  fun s => match (partition e).symm s.1 with
    | .inl x => ψ (x,s.2)
    | .inr z => χ (z,s.2)

theorem inside_combine (ψ : QState (X × R)) (χ : QState (Extra e × R)) :
    inside e (combine e ψ χ) = ψ := by
  funext s
  simp only [inside,combine,Restriction.recover]

theorem outside_combine (ψ : QState (X × R)) (χ : QState (Extra e × R)) :
    outside e (combine e ψ χ) = χ := by
  funext s
  simp only [outside,combine,Equiv.symm_apply_apply]

theorem ext {ψ φ : QState (D × R)} (on : inside e ψ = inside e φ)
    (off : outside e ψ = outside e φ) : ψ = φ := by
  funext ⟨d,r⟩
  obtain ⟨x|z,rfl⟩ := (partition e).surjective d
  · exact congrFun on (x,r)
  · exact congrFun off (z,r)

def embed (ψ : QState (X × R)) : QState (D × R) := combine e ψ 0

def liftStep (F : QState (X × R) → QState (X × R))
    (φ : QState (D × R)) : QState (D × R) :=
  combine e (F (inside e φ)) (outside e φ)

theorem lift_embed (F : QState (X × R) → QState (X × R)) (ψ : QState (X × R)) :
    liftStep e F (embed e ψ) = embed e (F ψ) := by
  rw [liftStep,embed,inside_combine,outside_combine,embed]

theorem lift_outside (F : QState (X × R) → QState (X × R)) (φ : QState (D × R)) :
    outside e (liftStep e F φ) = outside e φ :=
  outside_combine ..

/-- The restriction is pointwise for every oracle table and every
permutation family, even in superpositions of input addresses. -/
theorem call (op : Y → Equiv.Perm Y) (H : D → Y) (ψ : QState (X × Y × W)) :
    permUnitary (stdOraclePerm op H) (embed e ψ) =
      embed e (permUnitary (stdOraclePerm op (H ∘ e)) ψ) := by
  apply ext e
  · funext ⟨x,y,w⟩
    change inside e (embed e ψ) (x,(op (H (e x))).symm y,w) = _
    rw [embed,inside_combine,embed,inside_combine]
    rfl
  · funext ⟨z,y,w⟩
    change outside e (embed e ψ) (z,(op (H (partition e (.inr z)))).symm y,w) = _
    rw [embed,outside_combine,embed,outside_combine]
    rfl

variable [Fintype X] [Fintype D] [Fintype R]

private theorem decompose [Fintype (Extra e)] (φ : QState (D × R)) :
    sqNorm φ = sqNorm (inside e φ) + sqNorm (outside e φ) := by
  rw [sqNorm,Fintype.sum_prod_type,← Equiv.sum_comp (partition e),Fintype.sum_sum_type,
    sqNorm,Fintype.sum_prod_type,sqNorm,Fintype.sum_prod_type]
  rfl

theorem embed_norm (ψ : QState (X × R)) : sqNorm (embed e ψ) = sqNorm ψ := by
  let _ : Fintype (Extra e) := inferInstanceAs (Fintype ↥((Set.range e)ᶜ : Set D))
  rw [decompose e,embed,inside_combine,outside_combine,sqNorm_zero,add_zero]

theorem lift_unitary {F : QState (X × R) → QState (X × R)}
    (h : IsUnitary F) : IsUnitary (liftStep e F) where
  map_add ψ φ := by
    apply ext e
    · change inside e (liftStep e F (ψ+φ)) =
        inside e (liftStep e F ψ) + inside e (liftStep e F φ)
      simp only [liftStep,inside_combine]
      exact h.map_add _ _
    · change outside e (liftStep e F (ψ+φ)) =
        outside e (liftStep e F ψ) + outside e (liftStep e F φ)
      simp only [lift_outside]
      rfl
  map_smul a ψ := by
    apply ext e
    · change inside e (liftStep e F (a • ψ)) = a • inside e (liftStep e F ψ)
      simp only [liftStep,inside_combine]
      exact h.map_smul _ _
    · change outside e (liftStep e F (a • ψ)) = a • outside e (liftStep e F ψ)
      simp only [lift_outside]
      rfl
  preserve_sqNorm φ := by
    let _ : Fintype (Extra e) := inferInstanceAs (Fintype ↥((Set.range e)ᶜ : Set D))
    rw [decompose e,decompose e φ,liftStep,inside_combine,outside_combine,h.preserve_sqNorm]

variable [Fintype Y] [Fintype W]

theorem measure_embed (ψ : QState (X × Y × W)) (P : W → Prop) :
    measProb (fun d => P d.2.2) (embed e ψ) = measProb (fun s => P s.2.2) ψ := by
  have project : proj (fun d => P d.2.2) (embed e ψ) =
      embed e (proj (fun s => P s.2.2) ψ) := by
    funext ⟨d,y,w⟩
    by_cases test : P w
    · simp only [proj,embed,combine,test,ite_true]
    · simp only [proj,embed,combine,test,ite_false]
      split <;> rfl
  rw [measProb,project,embed_norm]
  rfl

variable (A : Prover X Y W) (op : Y → Equiv.Perm Y)

def simulator : Prover D Y W where
  init := embed e A.init
  norm := (embed_norm e A.init).trans A.norm
  step i := liftStep e (A.step i)
  unitary i := lift_unitary e (A.unitary i)

theorem run_simulator (H : D → Y) (Q : ℕ) :
    runWithOracle H (simulator e A).step (permOracleV op) (simulator e A).init Q =
      embed e (runWithOracle (H ∘ e) A.step (permOracleV op) A.init Q) := by
  induction Q with
  | zero => rfl
  | succ i ih =>
    change permUnitary (stdOraclePerm op H)
      (liftStep e (A.step i) (runWithOracle _ _ _ _ i)) = _
    rw [ih,lift_embed,call]
    rfl

theorem run_outside (H : D → Y) (Q : ℕ) :
    outside e ((simulator e A).step Q
      (runWithOracle H (simulator e A).step (permOracleV op) (simulator e A).init Q)) = 0 := by
  rw [run_simulator]
  change outside e (liftStep e (A.step Q) _) = _
  rw [lift_outside,embed,outside_combine]

theorem readout_eq (H : D → Y) (Q : ℕ) (P : W → Prop) :
    measProb (fun s => P s.2.2) ((simulator e A).step Q
      (runWithOracle H (simulator e A).step (permOracleV op) (simulator e A).init Q)) =
    measProb (fun s => P s.2.2) (A.step Q
      (runWithOracle (H ∘ e) A.step (permOracleV op) A.init Q)) := by
  rw [run_simulator]
  have step : (simulator e A).step Q = liftStep e (A.step Q) := rfl
  rw [step,lift_embed,measure_embed]

variable [DecidableEq X] [DecidableEq D] [Nonempty Y]

/-- The measured event may depend on the entire restricted table.
Neither the workspace nor the number of calls is increased. -/
theorem probability_eq (Q : ℕ) (P : W → (X → Y) → Prop) :
    probability A op Q P =
      probability (simulator e A) op Q (fun w H => P w (H ∘ e)) := by
  let score (G : X → Y) := measProb (fun s => P s.2.2 G)
    (A.step Q (runWithOracle G A.step (permOracleV op) A.init Q))
  unfold probability
  rw [one_div,←div_eq_inv_mul,one_div,←div_eq_inv_mul]
  change avg score = _
  refine (Window.uniform e score).symm.trans ?_
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun H _ => (readout_eq e A op H Q (fun w => P w (H ∘ e))).symm

end Cryptix.CertiAkita.Qrom.InputEmbed
