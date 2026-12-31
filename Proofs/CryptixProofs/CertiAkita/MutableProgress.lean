import CryptixProofs.CertiAkita.DatabaseProgress
import CryptixProofs.CertiAkita.MutableProgressTransition

/-!
# Recording bounds for nonmonotone database events

An added answer can invalidate a database-dependent test. A bound
on the fraction of restoring answers covers that case without any
monotonicity assumption. The measurement compares only the terminal
database to the actual verifier trace.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

section Algorithm

variable {X Y W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype W]

/-- Both tests start from the database with the queried key missing.
Only the test matching that database's current status applies. -/
structure MutableProgress (bad : (X → Option Y) → Prop) (N : ℕ) (ε δ : ℝ) : Prop where
  enter_nonneg : 0 ≤ ε
  leave_nonneg : 0 ≤ δ
  empty : ¬ bad emptyDB
  enter : ∀ D x, dbSize D < N → D x = none → ¬bad D →
    FractionLE (fun y : Y => bad (Function.update D x (some y))) ε
  leave : ∀ D x, dbSize D < N → D x = none → bad D →
    FractionLE (fun y : Y => ¬bad (Function.update D x (some y))) δ

variable {bad : (X → Option Y) → Prop} {N : ℕ} {ε δ : ℝ}

theorem MutableProgress.bound (h : MutableProgress bad N ε δ)
    {V : X → Y → QState W → QState W} (hV : ∀ x y, IsUnitary (V x y))
    (alg : QQueryAlgorithm (X × W) X Y)
    (oracle : ∀ k, alg.oracleU k = compressedOracle V) :
    measProb (fun s => bad s.2) (runAlg alg N) ≤ max (8 * ε) (20 * δ) * (N:ℝ)^2 := by
  have pos : 0 ≤ max (8 * ε) (20 * δ) :=
    le_trans (mul_nonneg (by norm_num) h.enter_nonneg) (le_max_left _ _)
  refine le_trans (qrom_rbr_hitting_bound alg bad h.empty pos (show (0:ℝ) ≤ 1 by norm_num) N ?_) (mul_one _).le
  intro k hk
  rw [oracle k,mul_one]
  exact mutable_transition_bound hV bad (k := k) pos
    (fun D x size => h.enter D x (size.trans_lt hk))
    (fun D x size => h.leave D x (size.trans_lt hk))
    (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
      (runAlg_compressedOracle_dbSize hV alg oracle k))

end Algorithm

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype W] {bad : (X → Option Y) → Prop} {ε δ : ℝ}

omit [DecidableEq Y] [Nonempty Y] in
theorem Progress.toMutable {N : ℕ} (h : Progress bad N ε) :
    MutableProgress bad N ε 0 := by
  refine ⟨h.nonneg,le_rfl,h.empty,h.step,?_⟩
  intro D x _ absent old
  refine FractionLE.false.mono_left ?_
  intro y restored
  apply restored
  refine h.mono ?_ old
  intro z a hit
  have ne : z ≠ x := by rintro rfl; rw [absent] at hit; contradiction
  rwa [Function.update_of_ne ne]

variable {α : Type} (comp : W → OracleComp (fun _ : X => Y) α)
  (P : W → (X → Y) → Prop)

/-- The verifier's own recorded positions certify the predicate for
every compatible database, regardless of its unqueried entries. -/
def recordedBad (bad : (X → Option Y) → Prop) (V : ℕ) (s : VerState X Y W V) :=
  ∀ D : X → Option Y, (∀ i x, verTrX s i = some x → D x = some (verTrY s i)) → bad D

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype W] in
theorem records_bad (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ y, op y y₀ = y) (V : ℕ) (cost : ∀ w, (comp w).QueryBound V)
    (witness : witnesses comp P bad)
    (a : X × (Y × W)) (H : X → Y) (hit : P a.2.2 H) :
    recordedBad bad V (verFullPerm (fun z => comp z.2.2) op x₀ y₀ V H
      (a.1,(a.2.1,(a.2.2,verRegInit x₀ y₀ V)))) := by
  let run := fun z : X × (Y × W) => comp z.2.2
  let s := verFullPerm run op x₀ y₀ V H (a.1,(a.2.1,(a.2.2,verRegInit x₀ y₀ V)))
  obtain ⟨_,hx,hy⟩ := verFullPerm_spec run op x₀ y₀ hop V H a
  let ans := trYFun y₀ (verTrY s)
  have replay : ∀ i < V, ∀ x, nextQueryAt ans i (comp a.2.2) = some x → ans i = H x := by
    intro i hi x q
    have tx : verTrX s ⟨i,hi⟩ = some x := (hx ⟨i,hi⟩).trans q
    have ty : verTrY s ⟨i,hi⟩ = H ((verTrX s ⟨i,hi⟩).getD x₀) := hy ⟨i,hi⟩
    simpa only [ans,trYFun,hi,↓reduceDIte,tx,Option.getD_some] using ty
  intro D seen
  apply witness _ _ hit D
  intro x y xy
  obtain ⟨i,hi,tx,ty⟩ := OracleReplay.trace_mem_query H ans _ (cost _) replay xy
  refine (seen ⟨i,hi⟩ x ((hx ⟨i,hi⟩).trans tx)).trans (congrArg some ?_)
  simpa only [ans,trYFun,hi,↓reduceDIte] using ty

/-- The final measurement follows Q prover queries, one call for
its last unitary and V recording queries. -/
theorem mutable_database_bound (A : Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ y, op y y₀ = y) (Q V : ℕ) (cost : ∀ w, (comp w).QueryBound V)
    (witness : witnesses comp P bad) (progress : MutableProgress bad (Q+1+V) ε δ) :
    probability A op Q P ≤ max (8 * ε) (20 * δ) * ((Q+1+V:ℕ):ℝ)^2 +
      2 * (V:ℝ) / Fintype.card Y := by
  let run := fun z : X × (Y × W) => comp z.2.2
  rw [extra_query]
  have recBound := stdQro_classicalVerifier_recording_bound run op x₀ y₀ hop
    A.unitary A.norm (Q+1) V (fun z => P z.2.2) (recordedBad bad V)
    (records_bad comp P op x₀ y₀ hop V cost witness)
  refine recBound.trans (add_le_add ?_ le_rfl)
  let alg := verCOAlg run op x₀ y₀ A.unitary A.norm (Q+1) V
  have hdb := measProb_db_liftAdv
    (isUnitary_verFinalOfComp (Y := Y) (W_aux := W) x₀ V) bad (runAlg alg (Q+1+V))
  have bound := progress.bound
    (isUnitary_permOracleV (X := X) (W_rest := W × VerReg X Y V) op) alg (fun _ => rfl)
  exact (measProb_mono (fun s h => h.1 s.2 h.2) _).trans (hdb.trans_le bound)

end Cryptix.CertiAkita.Qrom
