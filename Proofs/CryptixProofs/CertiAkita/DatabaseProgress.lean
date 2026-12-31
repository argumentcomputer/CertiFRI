import CryptixProofs.CertiAkita.MarkedQuery
import CryptixProofs.CertiAkita.Transition

/-!
# Database events for adaptive comparisons

A mark may depend on earlier recorded replies. Bound its probability
by proving monotonicity and a fresh-entry estimate for each database
before the update. The verifier must actually record enough entries
to witness the event.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype W]

/-- A rate for databases smaller than the total number of calls.
Extensions are pointwise and may add any number of new entries. -/
structure Progress (bad : (X → Option Y) → Prop) (N : ℕ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  empty : ¬ bad emptyDB
  mono : ∀ {D D' : X → Option Y}, (∀ x y, D x = some y → D' x = some y) → bad D → bad D'
  step : ∀ D x, dbSize D < N → D x = none → ¬ bad D →
    FractionLE (fun y : Y => bad (Function.update D x (some y))) ε

variable {bad : (X → Option Y) → Prop} {ε : ℝ}

omit [DecidableEq Y] in
theorem Progress.bound {N : ℕ} (h : Progress bad N ε)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (oracle : ∀ k, alg.oracleU k = compressedOracle V) :
    measProb (fun s => bad s.2) (runAlg alg N) ≤ 8 * (N : ℝ)^2 * ε := by
  have extend : ∀ D x u, bad (Function.update D x none) →
      bad (Function.update D x (some u)) := by
    intro D x u
    apply h.mono
    intro t a he
    by_cases ht : t = x
    · simp [ht] at he
    · simpa [Function.update_of_ne ht] using he
  apply qrom_rbr_hitting_bound alg bad h.empty (by norm_num) h.nonneg N
  intro k hk
  rw [oracle k]
  have step := transition_bound hV bad (k := k) h.nonneg extend
    (fun D x sz => h.step D x (lt_of_le_of_lt sz hk))
    (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
      (runAlg_compressedOracle_dbSize hV alg oracle k))
  exact step

variable {α : Type} (comp : W → OracleComp (fun _ : X => Y) α)
  (P : W → (X → Y) → Prop)

/-- Every database containing the actual trace of an outcome in P
has the bad property. No implication for an unrecorded entry is used. -/
def witnesses (B : (X → Option Y) → Prop) :=
  ∀ w H, P w H → ∀ D, (∀ x y, (x,y) ∈ OracleReplay.trace H (comp w) → D x = some y) → B D

private def traceEvent (V : ℕ) (s : VerState X Y W V) : Prop :=
  ∃ w H, P w H ∧ ∀ x y, (x,y) ∈ OracleReplay.trace H (comp w) →
    ∃ k, verTrX s k = some x ∧ verTrY s k = y

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype W] in
private theorem traceEvent_of_run (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (V : ℕ) (cost : ∀ w, (comp w).QueryBound V)
    (a : X × (Y × W)) (H : X → Y) (hp : P a.2.2 H) :
    traceEvent comp P V (verFullPerm (fun z => comp z.2.2) op x₀ y₀ V H
      (a.1, (a.2.1, (a.2.2, verRegInit x₀ y₀ V)))) := by
  let run := fun z : X × (Y × W) => comp z.2.2
  let s := verFullPerm run op x₀ y₀ V H (a.1, (a.2.1, (a.2.2, verRegInit x₀ y₀ V)))
  obtain ⟨_, hx, hy⟩ := verFullPerm_spec run op x₀ y₀ hop V H a
  let ans := trYFun y₀ (verTrY s)
  have good : ∀ i < V, ∀ x, nextQueryAt ans i (comp a.2.2) = some x → ans i = H x := by
    intro i hi x h
    have heq : verTrX s ⟨i, hi⟩ = some x := (hx ⟨i, hi⟩).trans h
    have hval : verTrY s ⟨i, hi⟩ = H ((verTrX s ⟨i, hi⟩).getD x₀) := hy ⟨i, hi⟩
    simpa only [ans, trYFun, hi, ↓reduceDIte, heq, Option.getD_some] using hval
  refine ⟨a.2.2, H, hp, ?_⟩
  intro x y h
  obtain ⟨k,hk,tx,ty⟩ := OracleReplay.trace_mem_query H ans _ (cost _) good h
  exact ⟨⟨k,hk⟩, (hx _).trans tx, by simpa only [ans, trYFun, hk, ↓reduceDIte] using ty⟩

/-- A standard QRO experiment followed by an adaptive classical verifier.
The extra query absorbs the adversary's final unitary. -/
theorem database_bound (A : Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (Q V : ℕ) (cost : ∀ w, (comp w).QueryBound V)
    (witness : witnesses comp P bad) (progress : Progress bad (Q+1+V) ε) :
    probability A op Q P ≤ 8 * ((Q+1+V : ℕ) : ℝ)^2 * ε + 2 * (V : ℝ) / Fintype.card Y := by
  let run := fun z : X × (Y × W) => comp z.2.2
  rw [extra_query]
  have recBound := stdQro_classicalVerifier_recording_bound run op x₀ y₀ hop
    A.unitary A.norm (Q+1) V (fun z => P z.2.2) (traceEvent comp P V)
    (traceEvent_of_run comp P op x₀ y₀ hop V cost)
  refine recBound.trans (add_le_add ?_ le_rfl)
  let alg := verCOAlg run op x₀ y₀ A.unitary A.norm (Q+1) V
  have hdb := measProb_db_liftAdv
    (isUnitary_verFinalOfComp (Y := Y) (W_aux := W) x₀ V) bad (runAlg alg (Q+1+V))
  have bound := progress.bound
    (isUnitary_permOracleV (X := X) (W_rest := W × VerReg X Y V) op) alg (fun _ => rfl)
  refine le_trans ?_ (hdb.trans_le bound)
  apply measProb_mono
  rintro s ⟨⟨w,H,h,seen⟩,recorded⟩
  apply witness w H h
  intro x y hxy
  obtain ⟨k,tx,ty⟩ := seen x y hxy
  exact (recorded k x tx).trans (congrArg some ty)

end Cryptix.CertiAkita.Qrom
