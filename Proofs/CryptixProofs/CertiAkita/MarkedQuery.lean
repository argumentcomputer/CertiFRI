import CryptixProofs.CertiAkita.OracleReplayTrace

/-!
# A standard-QRO bound for marked Akita verifier queries

A mark is a property of a query key and its answer, fixed before sampling
the entire oracle. The measured adversary output may choose the verifier
input adaptively. The verifier itself is an ordinary bounded oracle program.
We charge one extra query to support an arbitrary final adversary unitary.
-/

noncomputable section

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype W]

/-- A finite adversary. The readout is the work register after the
unitary at index Q, following Q calls to the standard quantum oracle. -/
structure Prover (X Y W : Type) [Fintype X] [Fintype Y] [Fintype W] where
  init : QState (X × (Y × W))
  norm : IsUnitState init
  step : ℕ → QState (X × (Y × W)) → QState (X × (Y × W))
  unitary : ∀ k, IsUnitary (step k)

/-- Born probability averaged over a uniform oracle. No compressed
database, independence of the output, or fixed proof is assumed here. -/
def probability (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) : ℝ :=
  (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H : X → Y,
    measProb (fun a => P a.2.2 H)
      (A.step Q (runWithOracle H A.step (permOracleV op) A.init Q))

omit [DecidableEq Y] [Nonempty Y] in
/-- Split an acceptance event without assuming independence of its causes. -/
theorem probability_split (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P R S : W → (X → Y) → Prop) (h : ∀ w H, P w H → R w H ∨ S w H) :
    probability A op Q P ≤ probability A op Q R + probability A op Q S := by
  unfold probability
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => ?_
  apply measProb_le_add_of_imp
  exact fun a => h a.2.2 H

omit [DecidableEq Y] [Nonempty Y] in
/-- A final oracle call leaves measurements on the work register unchanged. -/
theorem extra_query (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) :
    probability A op Q P =
      (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H : X → Y,
        measProb (fun a => P a.2.2 H)
          (runWithOracle H A.step (permOracleV op) A.init (Q+1)) := by
  unfold probability
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  let π : Equiv.Perm (X × (Y × W)) := stdOraclePerm op H
  let ψ := A.step Q (runWithOracle H A.step (permOracleV op) A.init Q)
  change measProb (fun a => P a.2.2 H) ψ =
    measProb (fun a => P a.2.2 H) (permUnitary π ψ)
  unfold measProb sqNorm
  symm
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [proj, permUnitary, Equiv.symm_apply_apply]
  rfl

def contains (mark : X → Y → Prop) (db : X → Option Y) : Prop :=
  ∃ x y, db x = some y ∧ mark x y

omit [DecidableEq Y] in
/-- Only a new answer at the updated key can introduce a first mark. -/
private theorem db_bound (mark : X → Y → Prop) {ε : ℝ}
    (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (oracle : ∀ k, alg.oracleU k = compressedOracle V) (N : ℕ) :
    measProb (fun s => contains mark s.2) (runAlg alg N) ≤ 16 * (N : ℝ)^2 * ε := by
  have mono : ∀ D x u, contains mark (Function.update D x none) →
      contains mark (Function.update D x (some u)) := by
    rintro D x u ⟨z, y, hz, h⟩
    have hne : z ≠ x := by rintro rfl; simp at hz
    exact ⟨z, y, by simpa [Function.update_of_ne hne] using hz, h⟩
  have empty : ¬ contains mark emptyDB := by simp [contains, emptyDB]
  apply qrom_rbr_hitting_bound alg (contains mark) empty (by norm_num) hε N
  intro k _
  rw [oracle k]
  have step := compressedOracle_transition_bound hV (contains mark) (k := k) hε mono
    (fun D x _ _ old => by
      apply (rate x).mono_left
      rintro u ⟨z, y, hz, h⟩
      by_cases he : z = x
      · subst he
        rw [Function.update_self, Option.some.injEq] at hz
        exact hz.symm ▸ h
      · rw [Function.update_of_ne he] at hz
        exact (old ⟨z, y, hz, h⟩).elim)
    (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
      (runAlg_compressedOracle_dbSize hV alg oracle k))
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Every execution in P encounters a marked answer among its first Nv
queries. The consistency premise is only about the actual queries in
the replay, including repetitions. Padding the verifier does not create marks. -/
def encounters {α : Type} (comp : W → OracleComp (fun _ : X => Y) α)
    (Nv : ℕ) (P : W → (X → Y) → Prop) (mark : X → Y → Prop) : Prop :=
  ∀ w H, P w H → ∀ ans : ℕ → Y,
    (∀ i < Nv, ∀ x, nextQueryAt ans i (comp w) = some x → ans i = H x) →
    ∃ i < Nv, ∃ x, nextQueryAt ans i (comp w) = some x ∧ mark x (ans i)

/-- The oracle answers may be queried in superposition. Oracle access is
any family of permutations sending the distinguished blank to the answer.
The verifier part uses the proved recording lemma for its actual program. -/
theorem marked_bound {α : Type} (comp : W → OracleComp (fun _ : X => Y) α)
    (mark : X → Y → Prop) {ε : ℝ} (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε)
    (A : Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (Q Nv : ℕ) (P : W → (X → Y) → Prop)
    (witness : encounters comp Nv P mark) :
    probability A op Q P ≤ 16 * ((Q + 1 + Nv : ℕ) : ℝ)^2 * ε +
      2 * (Nv : ℝ) / Fintype.card Y := by
  let program := fun a : X × (Y × W) => comp a.2.2
  let E := fun s : VerState X Y W Nv =>
    ∃ i : Fin Nv, ∃ x, verTrX s i = some x ∧ mark x (verTrY s i)
  let event := fun (a : X × (Y × W)) (H : X → Y) => P a.2.2 H
  have he : ∀ a H, event a H →
      E (verFullPerm program op x₀ y₀ Nv H
          (a.1, (a.2.1, (a.2.2, verRegInit x₀ y₀ Nv)))) := by
    intro a H hp
    let s := verFullPerm program op x₀ y₀ Nv H
      (a.1, (a.2.1, (a.2.2, verRegInit x₀ y₀ Nv)))
    obtain ⟨_, hx, hy⟩ := verFullPerm_spec program op x₀ y₀ hop Nv H a
    have good : ∀ i < Nv, ∀ x, nextQueryAt (trYFun y₀ (verTrY s)) i (program a) = some x →
        trYFun y₀ (verTrY s) i = H x := by
      intro i hi x h
      have heq : verTrX s ⟨i, hi⟩ = some x := (hx ⟨i, hi⟩).trans h
      have hval : verTrY s ⟨i, hi⟩ = H ((verTrX s ⟨i, hi⟩).getD x₀) := hy ⟨i, hi⟩
      simpa only [trYFun, hi, ↓reduceDIte, heq, Option.getD_some] using hval
    obtain ⟨i, hi, x, hxi, hmark⟩ := witness a.2.2 H hp _ good
    exact ⟨⟨i, hi⟩, x, (hx _).trans hxi, by simpa only [trYFun, hi, ↓reduceDIte] using hmark⟩
  rw [extra_query]
  have recBound := stdQro_classicalVerifier_recording_bound program op x₀ y₀ hop
    A.unitary A.norm (Q+1) Nv event E he
  refine recBound.trans (add_le_add ?_ le_rfl)
  let alg := verCOAlg program op x₀ y₀ A.unitary A.norm (Q+1) Nv
  have hdb := measProb_db_liftAdv
    (isUnitary_verFinalOfComp (Y := Y) (W_aux := W) x₀ Nv) (contains mark)
    (runAlg alg (Q+1+Nv))
  have bound := db_bound mark rate hε
    (isUnitary_permOracleV (X := X) (W_rest := W × VerReg X Y Nv) op)
    alg (fun _ => rfl) (Q+1+Nv)
  refine le_trans ?_ (hdb.trans_le bound)
  apply measProb_mono
  rintro s ⟨⟨i, x, hx, hm⟩, recorded⟩
  exact ⟨x, _, recorded i x hx, hm⟩

/-- It suffices to locate a mark on the ordinary sequential trace. -/
theorem trace_bound {α : Type} (comp : W → OracleComp (fun _ : X => Y) α)
    (mark : X → Y → Prop) {ε : ℝ} (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε)
    (A : Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (Q Nv : ℕ) (P : W → (X → Y) → Prop)
    (cost : ∀ w, (comp w).QueryBound Nv)
    (witness : ∀ w H, P w H → ∃ x y, (x,y) ∈ OracleReplay.trace H (comp w) ∧ mark x y) :
    probability A op Q P ≤ 16 * ((Q + 1 + Nv : ℕ) : ℝ)^2 * ε +
      2 * (Nv : ℝ) / Fintype.card Y := by
  apply marked_bound comp mark rate hε A op x₀ y₀ hop Q Nv P
  intro w H h ans hstep
  obtain ⟨x,y,hxy,hm⟩ := witness w H h
  obtain ⟨i,hi,hx,hy⟩ := OracleReplay.trace_mem_query H ans _ (cost w) hstep hxy
  exact ⟨i,hi,x,hx,hy.symm ▸ hm⟩

/-- One classical challenge at a key chosen by the measured prover. -/
theorem single_query (key : W → X) (mark : X → Y → Prop)
    {ε : ℝ} (rate : ∀ x, FractionLE (mark x) ε) (hε : 0 ≤ ε)
    (A : Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y)
    (hop : ∀ u, op u y₀ = u) (Q : ℕ) :
    probability A op Q (fun w H => mark (key w) (H (key w))) ≤
      16 * ((Q + 2 : ℕ) : ℝ)^2 * ε + 2 / Fintype.card Y := by
  let c : W → OracleComp (fun _ : X => Y) Y := fun w => OracleComp.query (key w)
  have enc : encounters c 1 (fun w H => mark (key w) (H (key w))) mark := by
    intro w H hp ans h
    refine ⟨0, Nat.zero_lt_one, key w, rfl, ?_⟩
    rw [h 0 Nat.zero_lt_one _ rfl]
    exact hp
  simpa only [Nat.cast_one, mul_one] using
    marked_bound c mark rate hε A op x₀ y₀ hop Q 1 _ enc

end Cryptix.CertiAkita.Qrom
