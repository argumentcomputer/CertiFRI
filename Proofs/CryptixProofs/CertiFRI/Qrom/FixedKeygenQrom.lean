import CryptixProofs.CertiFRI.Qrom.ConcreteBridge
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement

/-!
# Pre-Adversary Honest Classical Keygen Binding in the Standard QRO (`FixedKeygenQrom`)

Formalizes **pre-adversary honest classical keygen** in Zhandry's standard QROM over CertiFRI's
concrete finite ideal-sponge + Merkle random oracle, establishing that when the fixed-trace
commitment root `d_H = Merkle.root ... (fixedMatsF M sys T)` is computed honestly and classically
before the quantum adversary begins (and handed to the quantum adversary `advU d_H` before its
first oracle query), any accepted proof for `sys.withFixedCommit d_H` binds the extracted witness's
fixed columns to the actual fixed-trace interpolants `fixedInterp M T ci i` — not merely an
arbitrary committed root.

## Contents

1. **Generic Pre-Adversary Classical Keygen Standard-QRO Reduction
   (`stdQro_preKeygen_compressedOracle_bound`)**:
   - Models a two-stage standard-QRO game against uniform `H : X → Y`:
     1. Honest pre-adversary classical keygen runs `d_H := keygenComp.run H` (`≤ NT` classical
        queries to `H`).
     2. A `Q`-query quantum adversary `advU d_H` receives `d_H` before query 0 and interacts
        quantumly with `H` via `permOracleV opY`.
   - Reduces the uniform average probability over `H : X → Y` of any classical-verifier-checkable
     event `P_std d_H a H` to a `(NT + Q + Nv)`-query compressed-oracle bad-DB bound plus
     Zhandry's recording error `2 * Nv / |Y|`, cleanly handling both `Q = 0` and `Q > 0`.
2. **Concrete `CompInDomain` Discharge for `merkleRootComp spongeIface (fixedMats M sys T)`**:
   - `compInDomain_merkleRootComp_fixedMats`: every leaf/node hash query of the fixed-trace Merkle
     tree fits inside `PinnedSpongeQuery sys B` (`pinnedSpongeRowMax`).
   - `run_compileComp_eq` & `run_merkleRootComp_eq`: `(compileComp c).run H = c.run (oracleOf H)`
     and `pinnedFixedRootH` equals `Merkle.root (inputHasher ... (pinnedSpongeOracle sys B H))
     (fixedMatsF starkModel sys T)`.
3. **Pinned Batch Pre-Adversary Honest Keygen Standard-QRO Theorem
   (`stdQro_verifyBatchPinned_fixedKeygen_concrete_uncond`)**:
   - Uses `keyedFamily_sdoomedPinnedL` / general `KeyedFamily` over `d : Digest` (covering both
     full-cap `sdoomedPinnedFam` and 133-bit height-guarded `sdoomedPinnedFamH` /
     `sdoomedPinnedFamMultiH`), `outcome_spongeMerkleRoot`, `inBall_fixed_eq_fixedInterp`, and
     `intBalanced_batchItemsJ_of_checks`.
   - Proves that the standard-QRO probability that `advU (pinnedFixedRootH ... H)` outputs a
     covered pinned batch accepted by `batchPinnedPrunedSpongeAccepts` for
     `sys.withFixedCommit (pinnedFixedRootH ... H)` passing `statementOk` yet violating
     `BatchStatementHolds starkModel sys T B` (including fixed-column equality to `fixedInterp`)
     is at most
     `32 * (Q + Nv + 2 * NT)^2 * εmax + 96 * (Q + Nv + 2 * NT)^3 / 2^256 + 2 * (Nv + NT) / |Y|`.
-/

namespace Cryptix.CertiFRI.Qrom

open scoped BigOperators
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Merkle
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr
  Polynomial

/-! ## 1. Generic Pre-Adversary Honest Classical Keygen Standard-QRO Reduction -/

section PreKeygenRecording

variable {X Y W_aux D_out α : Type}

/-- Replaying a `QueryBound m` computation against answers agreeing with `H` yields `.pure (c.run H)`. -/
theorem replayCompAt_eq_pure_run :
    ∀ {c : OracleComp (fun _ : X => Y) α} {idx m : ℕ},
      c.QueryBound m →
      ∀ (H : X → Y) (ans : ℕ → Y),
      (∀ j < m, ∀ x, (match replayCompAt ans idx j c with
          | .pure _ => none | .queryBind x' _ => some x') = some x → ans (idx + j) = H x) →
      replayCompAt ans idx m c = .pure (c.run H)
  | .pure _, _, 0, _, _, _, _ => rfl
  | .pure _, _, _ + 1, _, _, _, _ => rfl
  | .queryBind _ _, _, 0, hb, _, _, _ => False.elim hb
  | .queryBind x qk, idx, m + 1, hb, H, ans, hStep => by
      have h0 : ans idx = H x := by simpa [replayCompAt] using hStep 0 (Nat.succ_pos m) x rfl
      simp only [replayCompAt, OracleComp.run, h0]
      exact replayCompAt_eq_pure_run (hb (H x)) H ans fun j hj x' hq => by
        have := hStep (j + 1) (Nat.succ_lt_succ hj) x' (by simpa [replayCompAt, h0] using hq)
        rwa [Nat.add_assoc, Nat.add_comm 1 j]

/-- Extract the deterministic output of a classical `NT`-query computation `keygenComp` from a
recorded `VerReg X Y NT` register (with fallback `d0` if incomplete). -/
def kgExtract (d0 : D_out) (y0 : Y) (NT : ℕ) (keygenComp : OracleComp (fun _ : X => Y) D_out)
    (r : VerReg X Y NT) : D_out :=
  match replayCompAt (trYFun y0 r.2.2) 0 NT keygenComp with
  | .pure d => d
  | .queryBind _ _ => d0

/-- Equivalence between two `VerState`s agreeing on `(x, y, trX, trY)` (ignoring `w_aux` and
`savedXY`). -/
private def verRegRel {NT : ℕ} (s₁ s₂ : VerState X Y W_aux NT) : Prop :=
  s₁.1 = s₂.1 ∧ s₁.2.1 = s₂.2.1 ∧ s₁.2.2.2.2 = s₂.2.2.2.2

private theorem verStepPerm_const_rel_succ [DecidableEq X]
    (keygenComp : OracleComp (fun _ : X => Y) D_out)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (NT : ℕ) (H : X → Y) (k : ℕ)
    {s₁ s₂ : VerState X Y W_aux NT} (hrel : verRegRel s₁ s₂) :
    verRegRel
      (stdOraclePerm opY H (verStepPerm (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT (k + 1) s₁))
      (stdOraclePerm opY H (verStepPerm (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT (k + 1) s₂)) := by
  rcases s₁ with ⟨x₁, y₁, w₁, sxy₁, trX₁, trY₁⟩
  rcases s₂ with ⟨x₂, y₂, w₂, sxy₂, trX₂, trY₂⟩
  obtain ⟨rfl, rfl, htr⟩ := hrel
  rcases Prod.ext_iff.mp htr with ⟨rfl, rfl⟩
  simp only [verStepPerm]
  split_ifs
  · dsimp only [stdOraclePerm, Equiv.trans_apply, swapTrYPerm, ctrlSwapXPerm, ctrlSwapTrXPerm,
      Equiv.coe_fn_mk, verRegRel]
    exact ⟨rfl, rfl, rfl⟩
  · dsimp only [stdOraclePerm, Equiv.refl_apply, Equiv.coe_fn_mk, verRegRel]
    exact ⟨rfl, rfl, rfl⟩

private theorem verPrefixPerm_const_rel [DecidableEq X]
    (keygenComp : OracleComp (fun _ : X => Y) D_out)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (NT : ℕ) (h0 : 0 < NT) (H : X → Y)
    (a₁ a₂ : X × (Y × W_aux)) :
    ∀ m, 1 ≤ m →
      verRegRel
        (verPrefixPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H m
          (a₁.1, (a₁.2.1, (a₁.2.2, verRegInit x0 y0 NT))))
        (verPrefixPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H m
          (a₂.1, (a₂.2.1, (a₂.2.2, verRegInit x0 y0 NT))))
  | 0, hm => by omega
  | 1, _ => by
      simp only [verPrefixPerm, Equiv.refl_trans, Equiv.trans_apply, verStepPerm, h0, ↓reduceDIte]
      dsimp only [stdOraclePerm, Equiv.trans_apply, swapXYPerm, ctrlSwapTrXPerm, ctrlSwapXPerm,
        Equiv.coe_fn_mk, verRegInit, verRegRel]
      exact ⟨rfl, rfl, rfl⟩
  | m + 2, _ => by
      have ih := verPrefixPerm_const_rel keygenComp opY x0 y0 NT h0 H a₁ a₂ (m + 1) (by omega)
      simp only [verPrefixPerm, Equiv.trans_apply]
      exact verStepPerm_const_rel_succ keygenComp opY x0 y0 NT H m ih

/-- Post-keygen permutation: applies `verFinalPerm x0 NT` followed by `swapXYPerm`, restoring the
initial adversary register `(x, y, w_aux)` while retaining the recorded keygen trace in `VerReg`. -/
def postKeygenPerm [DecidableEq X] (x0 : X) (NT : ℕ) : Equiv.Perm (VerState X Y W_aux NT) :=
  (verFinalPerm x0 NT).trans swapXYPerm

/-- The fixed keygen `VerReg` produced on classical oracle `H` by running `verFullPerm` +
`swapXYPerm` on `keygenComp` (completely independent of the adversary register `a`). -/
def keygenRegOf [DecidableEq X] (keygenComp : OracleComp (fun _ : X => Y) D_out)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (w0 : W_aux) (NT : ℕ) (H : X → Y) :
    VerReg X Y NT :=
  (swapXYPerm (verFullPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H
    (x0, (y0, (w0, verRegInit x0 y0 NT))))).2.2.2

private theorem verFinal_swap_rel [DecidableEq X] (x0 : X) (NT : ℕ) (h0 : 0 < NT)
    {p₁ p₂ : VerState X Y W_aux NT} (hrel : verRegRel p₁ p₂) :
    (swapXYPerm (verFinalPerm x0 NT p₁)).2.2.2 = (swapXYPerm (verFinalPerm x0 NT p₂)).2.2.2 := by
  rcases p₁ with ⟨x₁, y₁, w₁, sxy₁, trX₁, trY₁⟩
  rcases p₂ with ⟨x₂, y₂, w₂, sxy₂, trX₂, trY₂⟩
  obtain ⟨rfl, rfl, htr⟩ := hrel
  rcases Prod.ext_iff.mp htr with ⟨rfl, rfl⟩
  simp only [verFinalPerm, h0, ↓reduceDIte, Equiv.trans_apply, swapXYPerm, swapTrYPerm,
    ctrlSwapXPerm, Equiv.coe_fn_mk]

/-- Exact tensor-product specification of pre-adversary classical keygen on any fixed oracle `H`:
for EVERY basis state `a`, `swapXYPerm (verFullPerm (fun _ => keygenComp) ... (a, verRegInit))`
equals `(a.1, (a.2.1, (a.2.2, keygenRegOf ... H)))`, and `kgExtract` on `keygenRegOf` equals
`keygenComp.run H`. -/
theorem postKeygen_verFullPerm_spec [DecidableEq X]
    (keygenComp : OracleComp (fun _ : X => Y) D_out) (d0 : D_out)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (w0 : W_aux) (hopY : ∀ u, opY u y0 = u)
    (NT : ℕ) (hNT : keygenComp.QueryBound NT) (H : X → Y) (a : X × (Y × W_aux)) :
    swapXYPerm (verFullPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H
      (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 NT)))) =
      (a.1, (a.2.1, (a.2.2, keygenRegOf keygenComp opY x0 y0 w0 NT H))) ∧
    kgExtract d0 y0 NT keygenComp (keygenRegOf keygenComp opY x0 y0 w0 NT H) =
      keygenComp.run H := by
  have hspec_a := verFullPerm_spec (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 hopY NT H a
  have hspec_0 := verFullPerm_spec (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 hopY NT H
    (x0, (y0, w0))
  set s_a := verFullPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H
    (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 NT)))
  set s_0 := verFullPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H
    (x0, (y0, (w0, verRegInit x0 y0 NT)))
  have hreg_eq : (swapXYPerm s_a).2.2.2 = (swapXYPerm s_0).2.2.2 := by
    by_cases h0 : 0 < NT
    · exact verFinal_swap_rel x0 NT h0
        (verPrefixPerm_const_rel keygenComp opY x0 y0 NT h0 H a (x0, (y0, w0)) NT h0)
    · have hNT0 : NT = 0 := by omega
      subst hNT0
      change (swapXYPerm (swapXYPerm (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 0))))).2.2.2 =
        (swapXYPerm (swapXYPerm (x0, (y0, (w0, verRegInit x0 y0 0))))).2.2.2
      simp [swapXYPerm]
  have hs_a_eq : swapXYPerm s_a = (a.1, (a.2.1, (a.2.2, keygenRegOf keygenComp opY x0 y0 w0 NT H))) := by
    have hsaved := hspec_a.1
    rcases hs_a : s_a with ⟨xA, yA, wA, sxyA, trXA, trYA⟩
    simp only [verSavedAdv, hs_a] at hsaved
    have hwA : wA = a.2.2 := congrArg (fun p : X × (Y × W_aux) => p.2.2) hsaved
    have hsxyA : sxyA = (a.1, a.2.1) :=
      Prod.ext (congrArg (fun p : X × (Y × W_aux) => p.1) hsaved)
        (congrArg (fun p : X × (Y × W_aux) => p.2.1) hsaved)
    have hreg : ((xA, yA), (trXA, trYA)) = keygenRegOf keygenComp opY x0 y0 w0 NT H := by
      simpa [keygenRegOf, hs_a, swapXYPerm] using hreg_eq
    simp only [swapXYPerm, Equiv.coe_fn_mk, hsxyA, hwA, hreg]
  refine ⟨hs_a_eq, ?_⟩
  unfold kgExtract
  have htrY_eq : (keygenRegOf keygenComp opY x0 y0 w0 NT H).2.2 = verTrY s_0 := rfl
  rw [htrY_eq]
  have hrep := replayCompAt_eq_pure_run hNT H (trYFun y0 (verTrY s_0)) (idx := 0) (fun j hj x hq => by
    have h1 := hspec_0.2.1 ⟨j, hj⟩
    have h2 := hspec_0.2.2 ⟨j, hj⟩
    have hq' : verTrX s_0 ⟨j, hj⟩ = some x := by rw [h1]; exact hq
    simp only [Nat.zero_add, trYFun, hj, ↓reduceDIte]
    rw [h2, hq', Option.getD_some])
  rw [hrep]

/-- Lift a `D_out`-parameterized adversary step unitary `advU d k` to act on `(x, y, w_aux)`
controlled on `kgExtract d0 y0 NT keygenComp r` inside `VerState X Y W_aux NT`. -/
def ctrlKeygenAdvStep (d0 : D_out) (y0 : Y) (NT : ℕ)
    (keygenComp : OracleComp (fun _ : X => Y) D_out)
    (advU : D_out → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux)))
    (ψ : QState (VerState X Y W_aux NT)) : QState (VerState X Y W_aux NT) :=
  fun s => advU (kgExtract d0 y0 NT keygenComp s.2.2.2)
    (fun a => ψ (a.1, (a.2.1, (a.2.2, s.2.2.2)))) (s.1, (s.2.1, s.2.2.1))

private def verStateEquivProd (X Y W_aux : Type) (NT : ℕ) :
    VerState X Y W_aux NT ≃ (X × (Y × W_aux)) × VerReg X Y NT where
  toFun s := ((s.1, (s.2.1, s.2.2.1)), s.2.2.2)
  invFun p := (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem isUnitary_ctrlKeygenAdvStep [Fintype X] [Fintype Y] [Fintype W_aux]
    (d0 : D_out) (y0 : Y) (NT : ℕ) (keygenComp : OracleComp (fun _ : X => Y) D_out)
    {advU : D_out → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hU : ∀ d, IsUnitary (advU d)) :
    IsUnitary (ctrlKeygenAdvStep d0 y0 NT keygenComp advU) where
  map_add ψ φ := by
    funext s
    change advU (kgExtract d0 y0 NT keygenComp s.2.2.2)
        ((fun a => ψ (a.1, (a.2.1, (a.2.2, s.2.2.2)))) +
          (fun a => φ (a.1, (a.2.1, (a.2.2, s.2.2.2)))))
        (s.1, (s.2.1, s.2.2.1)) = _
    rw [(hU _).map_add]; rfl
  map_smul c ψ := by
    funext s
    change advU (kgExtract d0 y0 NT keygenComp s.2.2.2)
        (c • fun a => ψ (a.1, (a.2.1, (a.2.2, s.2.2.2))))
        (s.1, (s.2.1, s.2.2.1)) = _
    rw [(hU _).map_smul]; rfl
  preserve_sqNorm ψ := by
    unfold sqNorm
    conv_lhs =>
      rw [← Equiv.sum_comp (verStateEquivProd X Y W_aux NT).symm, Fintype.sum_prod_type_right]
    conv_rhs =>
      rw [← Equiv.sum_comp (verStateEquivProd X Y W_aux NT).symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (hU (kgExtract d0 y0 NT keygenComp r)).preserve_sqNorm
      (fun a => ψ (a.1, (a.2.1, (a.2.2, r))))

/-- Running `ctrlKeygenAdvStep` for `m` queries on a tensor-product state `ψ ⊗ |r₀⟩` stays a
tensor-product state `(runWithOracle H (advU d) ... ψ m) ⊗ |r₀⟩` where `d = kgExtract ... r₀`. -/
theorem runWithOracle_ctrlKeygenAdvStep [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype W_aux]
    (d0 : D_out) (y0 : Y) (NT : ℕ) (keygenComp : OracleComp (fun _ : X => Y) D_out)
    (opY : Y → Equiv.Perm Y) (H : X → Y) (r0 : VerReg X Y NT)
    (advU : D_out → ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux)))
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    (ψ : QState (X × (Y × W_aux))) :
    ∀ m : ℕ,
      runWithOracle H (fun k => ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d k))
        (permOracleV opY)
        (fun s : VerState X Y W_aux NT => if s.2.2.2 = r0 then ψ (s.1, (s.2.1, s.2.2.1)) else 0) m =
      fun s : VerState X Y W_aux NT =>
        if s.2.2.2 = r0 then
          runWithOracle H (advU (kgExtract d0 y0 NT keygenComp r0)) (permOracleV opY) ψ m
            (s.1, (s.2.1, s.2.2.1))
        else 0
  | 0 => rfl
  | m + 1 => by
      have ih := runWithOracle_ctrlKeygenAdvStep d0 y0 NT keygenComp opY H r0 advU hAdvU ψ m
      funext s
      simp only [runWithOracle, ih, permOracleV]
      by_cases hr : s.2.2.2 = r0
      · simp only [hr, ↓reduceIte, ctrlKeygenAdvStep]
      · simp only [hr, ↓reduceIte, ctrlKeygenAdvStep]
        change advU (kgExtract d0 y0 NT keygenComp s.2.2.2) m 0
          (s.1, ((opY (H s.1)).symm s.2.1, s.2.2.1)) = 0
        rw [(hAdvU _ m).map_zero]; rfl

/-- Exact tensor-product state after running `NT` pre-adversary classical keygen queries followed
by `postKeygenPerm x0 NT`. -/
theorem postKeygen_runWithOracle_eq [DecidableEq X] [DecidableEq Y]
    (keygenComp : OracleComp (fun _ : X => Y) D_out) (d0 : D_out)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (w0 : W_aux) (hopY : ∀ u, opY u y0 = u)
    (NT : ℕ) (hNT : keygenComp.QueryBound NT) (H : X → Y) (ψ0 : QState (X × (Y × W_aux))) :
    permUnitary (postKeygenPerm (W_aux := W_aux) x0 NT)
      (runWithOracle H (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
        (permOracleV opY) (liftAdvInit x0 y0 NT ψ0) NT) =
    fun s : VerState X Y W_aux NT =>
      if s.2.2.2 = keygenRegOf keygenComp opY x0 y0 w0 NT H then
        ψ0 (s.1, (s.2.1, s.2.2.1))
      else 0 := by
  have hrun :
      permUnitary (postKeygenPerm (W_aux := W_aux) x0 NT)
        (runWithOracle H (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
          (permOracleV opY) (liftAdvInit x0 y0 NT ψ0) NT) =
      permUnitary ((verFullPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H).trans
        swapXYPerm) (liftAdvInit x0 y0 NT ψ0) := by
    rw [runWithOracle_verUOfComp_eq_perm, permUnitary_comp]
    rfl
  rw [hrun]
  set π := (verFullPerm (fun _ : X × (Y × W_aux) => keygenComp) opY x0 y0 NT H).trans swapXYPerm
  set rH := keygenRegOf keygenComp opY x0 y0 w0 NT H
  have hπ : ∀ a : X × (Y × W_aux),
      π (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 NT))) = (a.1, (a.2.1, (a.2.2, rH))) :=
    fun a => (postKeygen_verFullPerm_spec keygenComp d0 opY x0 y0 w0 hopY NT hNT H a).1
  funext s
  simp only [permUnitary]
  by_cases hr : s.2.2.2 = rH
  · have hinv : π.symm s = (s.1, (s.2.1, (s.2.2.1, verRegInit x0 y0 NT))) := by
      apply π.injective
      rw [Equiv.apply_symm_apply, hπ (s.1, (s.2.1, s.2.2.1)), ← hr]
    rw [hinv]
    simp [hr, liftAdvInit]
  · simp only [hr, ↓reduceIte, liftAdvInit]
    split_ifs with hinit
    · exfalso
      set p := π.symm s
      have hp : p = (p.1, (p.2.1, (p.2.2.1, verRegInit x0 y0 NT))) := by
        rcases p with ⟨px, py, pw, pr⟩
        dsimp only at hinit
        rw [hinit]
      have h1 : π p = s := Equiv.apply_symm_apply π s
      rw [hp, hπ (p.1, (p.2.1, p.2.2.1))] at h1
      exact hr (congrArg (fun st : VerState X Y W_aux NT => st.2.2.2) h1).symm
    · rfl

/-- Combined `(NT + Q)`-query unitary adversary steps on `VerState X Y W_aux NT`:
steps `0 .. NT - 1` run pre-adversary classical keygen `verUOfComp (fun _ => keygenComp)`;
step `NT` applies `postKeygenPerm` followed by `ctrlKeygenAdvStep (advU · 0)`;
steps `NT + j + 1` apply `ctrlKeygenAdvStep (advU · (j + 1))`. -/
def preKeygenAdvSteps [DecidableEq X]
    (keygenComp : OracleComp (fun _ : X => Y) D_out) (d0 : D_out) (x0 : X) (y0 : Y) (NT : ℕ)
    (advU : D_out → ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))) :
    ℕ → QState (VerState X Y W_aux NT) → QState (VerState X Y W_aux NT) :=
  combinedSteps NT
    (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
    (fun k =>
      if k = 0 then
        fun ψ => ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d 0)
          (permUnitary (postKeygenPerm x0 NT) ψ)
      else ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d k))

theorem isUnitary_preKeygenAdvSteps [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W_aux]
    (keygenComp : OracleComp (fun _ : X => Y) D_out) (d0 : D_out) (x0 : X) (y0 : Y) (NT : ℕ)
    {advU : D_out → ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k)) (k : ℕ) :
    IsUnitary (preKeygenAdvSteps keygenComp d0 x0 y0 NT advU k) := by
  refine isUnitary_combinedSteps NT
    (isUnitary_verUOfComp (fun _ => keygenComp) x0 y0 NT) (fun j => ?_) k
  split_ifs
  · exact (isUnitary_ctrlKeygenAdvStep d0 y0 NT keygenComp fun d => hAdvU d 0).comp
      (isUnitary_permUnitary _)
  · exact isUnitary_ctrlKeygenAdvStep d0 y0 NT keygenComp fun d => hAdvU d j

/-- For `Q = Q' + 1`, running `preKeygenAdvSteps` for `NT + (Q' + 1)` queries on `liftAdvInit ψ0`
produces the exact tensor product `(runWithOracle H (advU (keygenComp.run H)) ... ψ0 (Q' + 1)) ⊗ |rH⟩`. -/
theorem runWithOracle_preKeygenAdvSteps_succ [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype W_aux]
    (keygenComp : OracleComp (fun _ : X => Y) D_out) (d0 : D_out)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (w0 : W_aux) (hopY : ∀ u, opY u y0 = u)
    (NT : ℕ) (hNT : keygenComp.QueryBound NT) (H : X → Y)
    (advU : D_out → ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux)))
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    (ψ0 : QState (X × (Y × W_aux))) (Q' : ℕ) :
    runWithOracle H (preKeygenAdvSteps keygenComp d0 x0 y0 NT advU) (permOracleV opY)
      (liftAdvInit x0 y0 NT ψ0) (NT + (Q' + 1)) =
    fun s : VerState X Y W_aux NT =>
      if s.2.2.2 = keygenRegOf keygenComp opY x0 y0 w0 NT H then
        runWithOracle H (advU (keygenComp.run H)) (permOracleV opY) ψ0 (Q' + 1)
          (s.1, (s.2.1, s.2.2.1))
      else 0 := by
  have hcomb := runWithOracle_combinedSteps H NT
    (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
    (fun k =>
      if k = 0 then
        fun ψ => ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d 0)
          (permUnitary (postKeygenPerm x0 NT) ψ)
      else ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d k))
    (permOracleV opY) (liftAdvInit x0 y0 NT ψ0) (Q' + 1)
  change runWithOracle H _ _ _ (NT + (Q' + 1)) = _
  rw [preKeygenAdvSteps, hcomb]
  set rH := keygenRegOf keygenComp opY x0 y0 w0 NT H
  have hkg := (postKeygen_verFullPerm_spec keygenComp d0 opY x0 y0 w0 hopY NT hNT H (x0, (y0, w0))).2
  have hpost := postKeygen_runWithOracle_eq keygenComp d0 opY x0 y0 w0 hopY NT hNT H ψ0
  have htail : ∀ m : ℕ,
      runWithOracle H (fun k =>
          if k = 0 then
            fun ψ => ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d 0)
              (permUnitary (postKeygenPerm x0 NT) ψ)
          else ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d k))
        (permOracleV opY)
        (runWithOracle H (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
          (permOracleV opY) (liftAdvInit x0 y0 NT ψ0) NT) (m + 1) =
      runWithOracle H (fun k => ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d k))
        (permOracleV opY)
        (fun s : VerState X Y W_aux NT => if s.2.2.2 = rH then ψ0 (s.1, (s.2.1, s.2.2.1)) else 0)
        (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [runWithOracle, ↓reduceIte, hpost]
      rfl
    | succ m ih =>
      conv_lhs => rw [runWithOracle]
      conv_rhs => rw [runWithOracle]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [ih]
  rw [htail Q', runWithOracle_ctrlKeygenAdvStep d0 y0 NT keygenComp opY H rH advU hAdvU ψ0 (Q' + 1),
    hkg]

/-- Marginal measurement probability of a tensor-product state `ψ ⊗ |rH⟩` on `VerState X Y W_aux NT`. -/
private theorem measProb_tensor_verReg [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype W_aux] [DecidableEq X] {NT : ℕ}
    (rH : VerReg X Y NT) (ψ : QState (X × (Y × W_aux)))
    (P : (X × (Y × W_aux)) → Prop) [DecidablePred P]
    (P_ext : VerState X Y W_aux NT → Prop) [DecidablePred P_ext]
    (hiff : ∀ a, P a ↔ P_ext (a.1, (a.2.1, (a.2.2, rH)))) :
    measProb P ψ =
      measProb P_ext
        (fun s : VerState X Y W_aux NT => if s.2.2.2 = rH then ψ (s.1, (s.2.1, s.2.2.1)) else 0) := by
  unfold measProb sqNorm
  conv_rhs =>
    rw [← Equiv.sum_comp (verStateEquivProd X Y W_aux NT).symm, Fintype.sum_prod_type_right]
  have hsingle : ∀ r : VerReg X Y NT,
      (∑ a : X × (Y × W_aux),
        ‖proj P_ext (fun s => if s.2.2.2 = rH then ψ (s.1, (s.2.1, s.2.2.1)) else 0)
          ((verStateEquivProd X Y W_aux NT).symm (a, r))‖ ^ 2) =
      if r = rH then ∑ a : X × (Y × W_aux), ‖proj P ψ a‖ ^ 2 else 0 := by
    intro r
    by_cases hr : r = rH
    · subst hr
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [proj, verStateEquivProd, Equiv.coe_fn_symm_mk, ↓reduceIte]
      by_cases hP : P a
      · simp [hP, (hiff a).mp hP]
      · simp [hP, mt (hiff a).mpr hP]
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [proj, verStateEquivProd, hr]
  rw [Finset.sum_congr rfl fun r _ => hsingle r]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem measProb_perm_eq {S : Type*} [Fintype S] (π : Equiv.Perm S)
    (P : S → Prop) [DecidablePred P] (ψ : QState S) :
    measProb P (permUnitary π ψ) = measProb (fun s => P (π s)) ψ := by
  unfold measProb sqNorm
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [proj, permUnitary, Equiv.symm_apply_apply]

/-- **Generic Pre-Adversary Honest Classical Keygen Standard-QRO Reduction
(`stdQro_preKeygen_compressedOracle_bound`)**:

Models a standard-QRO game against uniform `H : X → Y` where:
1. Pre-adversary honest classical keygen runs `d_H := keygenComp.run H` (`≤ NT` classical queries).
2. A `Q`-query quantum adversary `advU d_H` receives `d_H` before its first query and runs for `Q`
   quantum queries via `permOracleV opY` starting from `ψ0`.
3. A classical verifier computation `verComp d_H a` (`≤ Nv` queries) checks the output `a`.

Bounds the uniform-average standard-QRO probability of `P_std (keygenComp.run H) a H` by ANY
`(NT + Q + Nv)`-query compressed-oracle upper bound `B_co` on `BadDB`, plus Zhandry's recording
error `2 * Nv / |Y|`. Handles both `Q = 0` and `Q > 0` uniformly. -/
theorem stdQro_preKeygen_compressedOracle_bound
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype W_aux]
    (keygenComp : OracleComp (fun _ : X => Y) D_out) (d0 : D_out)
    (NT : ℕ) (hNT : keygenComp.QueryBound NT)
    (verComp : D_out → (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) α)
    (opY : Y → Equiv.Perm Y) (x0 : X) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : D_out → ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (P_std : D_out → (X × (Y × W_aux)) → (X → Y) → Prop)
    [∀ H, DecidablePred (fun a => P_std (keygenComp.run H) a H)]
    (BadDB : (X → Option Y) → Prop) [DecidablePred BadDB]
    (hImp : ∀ (d : D_out) (a : X × (Y × W_aux)) (H : X → Y) (D : X → Option Y)
        (trX : Fin Nv → Option X) (trY : Fin Nv → Y),
      d = keygenComp.run H →
      P_std d a H →
      (∀ k : Fin Nv, trX k = nextQueryAt (trYFun y0 trY) k.val (verComp d a)) →
      (∀ (k : Fin Nv) (x : X), trX k = some x → H x = trY k) →
      (∀ (k : Fin Nv) (x : X), trX k = some x → D x = some (trY k)) →
      BadDB D)
    {B_co : ℝ}
    (hBad : ∀ (W_co : Type) [Fintype W_co] (alg : QQueryAlgorithm (X × (Y × W_co)) X Y),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV opY)) →
      measProb (fun s : COState (X × (Y × W_co)) X Y => BadDB s.2)
        (runAlg alg (NT + Q + Nv)) ≤ B_co) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a => P_std (keygenComp.run H) a H)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV opY) ψ0 Q) ≤
      B_co + 2 * (Nv : ℝ) / (Fintype.card Y : ℝ) := by
  classical
  have hNonemptyW : Nonempty W_aux := by
    by_contra h
    have hemp : (Finset.univ : Finset (X × (Y × W_aux))) = ∅ := by
      ext ⟨_, _, w⟩; exact False.elim (h ⟨w⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let w0 : W_aux := Classical.arbitrary W_aux
  let extDecode : VerState X Y W_aux NT → D_out × (X × (Y × W_aux)) := fun s =>
    let s' := if Q = 0 then postKeygenPerm x0 NT s else s
    (kgExtract d0 y0 NT keygenComp s'.2.2.2, (s'.1, (s'.2.1, s'.2.2.1)))
  let compExt : VerState X Y W_aux NT → OracleComp (fun _ : X => Y) α := fun s =>
    let da := extDecode s
    verComp da.1 da.2
  let P_ext : VerState X Y W_aux NT → (X → Y) → Prop := fun s H =>
    let da := extDecode s
    da.1 = keygenComp.run H ∧ P_std da.1 da.2 H
  let E : VerState X Y (W_aux × VerReg X Y NT) Nv → Prop := fun st =>
    let da := extDecode (verSavedAdv st)
    ∃ H : X → Y,
      da.1 = keygenComp.run H ∧
      P_std da.1 da.2 H ∧
      (∀ (k : Fin Nv) (x : X), verTrX st k = some x → H x = verTrY st k) ∧
      (∀ k : Fin Nv, verTrX st k =
        nextQueryAt (trYFun y0 (verTrY st)) k.val (verComp da.1 da.2))
  have hProbEq : ∀ H : X → Y,
      measProb (fun a => P_std (keygenComp.run H) a H)
        (runWithOracle H (advU (keygenComp.run H)) (permOracleV opY) ψ0 Q) =
      measProb (fun s => P_ext s H)
        (runWithOracle H (preKeygenAdvSteps keygenComp d0 x0 y0 NT advU) (permOracleV opY)
          (liftAdvInit x0 y0 NT ψ0) (NT + Q)) := by
    intro H
    set rH := keygenRegOf keygenComp opY x0 y0 w0 NT H
    have hkg := (postKeygen_verFullPerm_spec keygenComp d0 opY x0 y0 w0 hopY NT hNT H (x0, (y0, w0))).2
    cases Q with
    | zero =>
      have hrun0 :
          runWithOracle H (preKeygenAdvSteps keygenComp d0 x0 y0 NT advU) (permOracleV opY)
            (liftAdvInit x0 y0 NT ψ0) (NT + 0) =
          runWithOracle H (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
            (permOracleV opY) (liftAdvInit x0 y0 NT ψ0) NT :=
        runWithOracle_combinedSteps H NT
          (verUOfComp (fun _ : X × (Y × W_aux) => keygenComp) x0 y0 NT)
          (fun k =>
            if k = 0 then
              fun ψ => ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d 0)
                (permUnitary (postKeygenPerm x0 NT) ψ)
            else ctrlKeygenAdvStep d0 y0 NT keygenComp (fun d => advU d k))
          (permOracleV opY) (liftAdvInit x0 y0 NT ψ0) 0
      rw [hrun0]
      have hpost := postKeygen_runWithOracle_eq keygenComp d0 opY x0 y0 w0 hopY NT hNT H ψ0
      change measProb (fun a => P_std (keygenComp.run H) a H) ψ0 = _
      rw [measProb_tensor_verReg rH ψ0 (fun a => P_std (keygenComp.run H) a H)
        (fun s' => kgExtract d0 y0 NT keygenComp s'.2.2.2 = keygenComp.run H ∧
          P_std (kgExtract d0 y0 NT keygenComp s'.2.2.2) (s'.1, (s'.2.1, s'.2.2.1)) H)
        (fun a => by
          change P_std (keygenComp.run H) a H ↔
            kgExtract d0 y0 NT keygenComp rH = keygenComp.run H ∧
            P_std (kgExtract d0 y0 NT keygenComp rH) a H
          rw [hkg]
          exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩)]
      rw [← hpost, measProb_perm_eq]
      rfl
    | succ Q' =>
      rw [runWithOracle_preKeygenAdvSteps_succ keygenComp d0 opY x0 y0 w0 hopY NT hNT H advU hAdvU ψ0 Q']
      exact measProb_tensor_verReg rH _ (fun a => P_std (keygenComp.run H) a H)
        (fun s => P_ext s H) (fun a => by
          change P_std (keygenComp.run H) a H ↔
            kgExtract d0 y0 NT keygenComp rH = keygenComp.run H ∧
            P_std (kgExtract d0 y0 NT keygenComp rH) a H
          rw [hkg]
          exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩)
  have hPE : ∀ s H, P_ext s H →
      E (verFullPerm compExt opY x0 y0 Nv H (s.1, (s.2.1, (s.2.2, verRegInit x0 y0 Nv)))) := by
    intro s H ⟨hd_eq, hP⟩
    obtain ⟨hSaved, hTrX, hTrY⟩ := verFullPerm_spec compExt opY x0 y0 hopY Nv H s
    dsimp only [E]
    rw [hSaved]
    refine ⟨H, hd_eq, hP, ?_, hTrX⟩
    intro k x htx
    have hk := hTrY k
    rw [htx, Option.getD_some] at hk
    exact hk.symm
  have hrec := stdQro_classicalVerifier_recording_bound compExt opY x0 y0 hopY
    (isUnitary_preKeygenAdvSteps keygenComp d0 x0 y0 NT hAdvU)
    (isUnitState_liftAdvInit x0 y0 NT hψ0) (NT + Q) Nv P_ext E hPE
  have hco_le :
      measProb (fun st : COState (VerState X Y (W_aux × VerReg X Y NT) Nv) X Y =>
          E st.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX st.1 k = some x → st.2 x = some (verTrY st.1 k))
        (liftAdv (verFinalOfComp x0 Nv)
          (runAlg (verCOAlg compExt opY x0 y0
            (isUnitary_preKeygenAdvSteps keygenComp d0 x0 y0 NT hAdvU)
            (isUnitState_liftAdvInit x0 y0 NT hψ0) (NT + Q) Nv) (NT + Q + Nv))) ≤ B_co := by
    have himp_st : ∀ st : COState (VerState X Y (W_aux × VerReg X Y NT) Nv) X Y,
        (E st.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX st.1 k = some x → st.2 x = some (verTrY st.1 k)) →
        BadDB st.2 := by
      intro st ⟨⟨H, hd_eq, hP, hTrH, hTrNext⟩, hRec⟩
      exact hImp _ _ H st.2 (verTrX st.1) (verTrY st.1) hd_eq hP hTrNext hTrH hRec
    have hmono := measProb_mono himp_st
      (liftAdv (verFinalOfComp x0 Nv)
        (runAlg (verCOAlg compExt opY x0 y0
          (isUnitary_preKeygenAdvSteps keygenComp d0 x0 y0 NT hAdvU)
          (isUnitState_liftAdvInit x0 y0 NT hψ0) (NT + Q) Nv) (NT + Q + Nv)))
    have hdb := measProb_db_liftAdv
      (isUnitary_verFinalOfComp (Y := Y) (W_aux := W_aux × VerReg X Y NT) x0 Nv)
      BadDB
      (runAlg (verCOAlg compExt opY x0 y0
        (isUnitary_preKeygenAdvSteps keygenComp d0 x0 y0 NT hAdvU)
        (isUnitState_liftAdvInit x0 y0 NT hψ0) (NT + Q) Nv) (NT + Q + Nv))
    exact (hmono.trans_eq hdb).trans
      (hBad ((W_aux × VerReg X Y NT) × VerReg X Y Nv)
        (verCOAlg compExt opY x0 y0
          (isUnitary_preKeygenAdvSteps keygenComp d0 x0 y0 NT hAdvU)
          (isUnitState_liftAdvInit x0 y0 NT hψ0) (NT + Q) Nv)
        (fun _ => rfl))
  have hsum_eq :
      (∑ H : X → Y, measProb (fun a => P_std (keygenComp.run H) a H)
        (runWithOracle H (advU (keygenComp.run H)) (permOracleV opY) ψ0 Q)) =
      (∑ H : X → Y, measProb (fun s => P_ext s H)
        (runWithOracle H (preKeygenAdvSteps keygenComp d0 x0 y0 NT advU) (permOracleV opY)
          (liftAdvInit x0 y0 NT ψ0) (NT + Q))) :=
    Finset.sum_congr rfl fun H _ => hProbEq H
  rw [hsum_eq]
  exact hrec.trans (add_le_add hco_le le_rfl)

end PreKeygenRecording

/-! ## 2. `compileComp` Run Identity & `CompInDomain` for `merkleRootComp` -/

section FixedTreeComp

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Executing `bridge.compileComp encQuery c` against `H` produces the exact same return value as
executing `c` against `bridge.oracleOf encQuery H`. -/
theorem run_compileComp_eq {X Y : Type} {α : Type*}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (H : X → Y) :
    ∀ (c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α),
      (bridge.compileComp encQuery c).run H = c.run (bridge.oracleOf encQuery H)
  | .pure _ => rfl
  | .queryBind q k => by
    unfold SpongeDbBridge.compileComp
    cases hq : encQuery q with
    | some x =>
      simp only [OracleComp.run, SpongeDbBridge.oracleOf, hq]
      exact run_compileComp_eq bridge encQuery H (k (bridge.ansOf x (H x) q))
    | none =>
      simp only [OracleComp.run, SpongeDbBridge.oracleOf, hq]
      exact run_compileComp_eq bridge encQuery H (k (defaultAnsSponge q))

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `nodeFromComp` run against `f` returns `Merkle.Tree.nodeFrom (funHasher I f) ms dist h j`. -/
theorem run_nodeFromComp_eq {Q : Type} {A : Q → Type} {α D' : Type}
    (I : HashIface Q A α D') (ms : List (Merkle.Matrix α)) (f : ∀ x, A x) :
    ∀ dist h j,
      (nodeFromComp I ms dist h j).run f = Merkle.Tree.nodeFrom (funHasher I f) ms dist h j
  | 0, _, _ => rfl
  | dist + 1, h, j => by
    rw [nodeFromComp, Merkle.Tree.nodeFrom, Merkle.Tree.injectAt]
    simp only [OracleComp.run_bind, run_nodeFromComp_eq I ms f dist]
    split_ifs <;> rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `merkleRootComp I ms` run against `f` returns `Merkle.root (funHasher I f) ms`. -/
theorem run_merkleRootComp_eq {Q : Type} {A : Q → Type} {α D' : Type}
    (I : HashIface Q A α D') (ms : List (Merkle.Matrix α)) (f : ∀ x, A x) :
    (merkleRootComp I ms).run f = Merkle.root (funHasher I f) ms :=
  run_nodeFromComp_eq I ms f _ 0 0

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem length_groupAt_le_sum_rows {α : Type} (ms : List (Merkle.Matrix α)) (h j : ℕ) :
    (Merkle.Tree.groupAt ms h j).length ≤ (ms.map fun m => (m.row j).size).sum := by
  induction ms with
  | nil => simp [Merkle.Tree.groupAt]
  | cons m rest ih =>
    simp only [Merkle.Tree.groupAt, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hm : m.logHeight = h
    · simp only [hm, decide_true, ↓reduceIte, List.flatMap_cons, List.length_append,
        Array.length_toList]
      omega
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Every query of `nodeFromComp spongeIface ms` lies in `concreteEncQuery` whenever every grouped
row of `ms` has length at most `rowMax`. -/
theorem compInDomain_nodeFromComp {stepMax chunkMax rowMax : ℕ}
    (ms : List (Merkle.Matrix K))
    (hrow : ∀ h j, (Merkle.Tree.groupAt ms h j).length ≤ rowMax)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q) :
    ∀ dist h j,
      CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
        (nodeFromComp (spongeIface (Msg := SpongeStarkMsg F EF D_dig)
          (Chal := UTensorChal K fslots slots width)) ms dist h j) f
  | 0, h, j => by
    unfold nodeFromComp hashRowsComp
    have hsz : (Merkle.Tree.groupAt ms h j).toArray.size ≤ rowMax := by
      simpa using hrow h j
    refine ⟨?_, trivial⟩
    simp only [spongeIface, concreteEncQuery, InSpongeQueryBound, hsz, ↓reduceDIte]; rfl
  | dist + 1, h, j => by
    rw [nodeFromComp, compInDomain_bind]
    refine ⟨compInDomain_nodeFromComp ms hrow f dist (h + 1) (2 * j), ?_⟩
    rw [compInDomain_bind]
    refine ⟨compInDomain_nodeFromComp ms hrow f dist (h + 1) (2 * j + 1), ?_⟩
    rw [compInDomain_bind]
    refine ⟨⟨by simp [spongeIface, concreteEncQuery, InSpongeQueryBound]; rfl, trivial⟩, ?_⟩
    split_ifs
    · rw [compInDomain_bind]
      have hsz : (Merkle.Tree.groupAt ms h j).toArray.size ≤ rowMax := by
        simpa using hrow h j
      refine ⟨⟨by simp only [spongeIface, concreteEncQuery, InSpongeQueryBound, hsz,
        ↓reduceDIte]; rfl, trivial⟩,
        ⟨by simp [spongeIface, concreteEncQuery, InSpongeQueryBound]; rfl, trivial⟩⟩
    · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `merkleRootComp spongeIface ms` is in `CompInDomain` whenever every grouped row of `ms` has
length at most `rowMax`. -/
theorem compInDomain_merkleRootComp {stepMax chunkMax rowMax : ℕ}
    (ms : List (Merkle.Matrix K))
    (hrow : ∀ h j, (Merkle.Tree.groupAt ms h j).length ≤ rowMax)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q) :
    CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
      (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D_dig)
        (Chal := UTensorChal K fslots slots width)) ms) f :=
  compInDomain_nodeFromComp ms hrow f _ 0 0

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem preprocessedWidth_le_maxWidthBound (sys : System F D_dig) (d : ℕ) {ci : ℕ}
    (hci : ci < sys.circuits.size) :
    (sys.circuits.getD ci default).preprocessedWidth ≤ maxWidthBound sys d := by
  have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_max_left ..
      · exact (ih hrest).trans (Nat.le_max_right ..)
  have hget : sys.circuits.getD ci default = sys.circuits[ci] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci]
  rw [hget]
  have hmem : sys.circuits[ci] ∈ sys.circuits.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hci)
  have hle :
      max (max sys.circuits[ci].mainWidth sys.circuits[ci].stage2Width)
        (max (sys.circuits[ci].quotientDegree * d) sys.circuits[ci].preprocessedWidth) ≤
      maxWidthBound sys d :=
    hfold _ _ (List.mem_map.mpr ⟨sys.circuits[ci], hmem, rfl⟩)
  omega

omit [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Every grouped row of `fixedMats M sys T` has length at most `sys.circuits.size * maxWidthBound sys d`. -/
theorem length_groupAt_fixedMats_le (M : StarkModel F EF K) (sys : System F D_dig)
    (T : FixedTrace F) (d h j : ℕ) :
    (Merkle.Tree.groupAt (fixedMats M sys T) h j).length ≤
      sys.circuits.size * maxWidthBound sys d := by
  have h1 := length_groupAt_le_sum_rows (fixedMats M sys T) h j
  have hsum : ∀ (l : List (Merkle.Matrix K)) (C : ℕ),
      (∀ m ∈ l, (m.row j).size ≤ C) → (l.map fun m => (m.row j).size).sum ≤ l.length * C := by
    intro l C hl
    induction l with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hm := hl m List.mem_cons_self
      have hr := ih fun m' hm' => hl m' (List.mem_cons_of_mem m hm')
      omega
  have hlen : (fixedMats M sys T).length ≤ sys.circuits.size := by
    unfold fixedMats
    exact (List.length_filterMap_le ..).trans (by simp)
  have hrow_each : ∀ m ∈ fixedMats M sys T, (m.row j).size ≤ maxWidthBound sys d := by
    intro m hm
    obtain ⟨ci, hci_mem, hci_eq⟩ := List.mem_filterMap.mp hm
    have hci_lt : ci < sys.circuits.size := List.mem_range.mp hci_mem
    split at hci_eq
    · cases hci_eq
    · have hmeq : m = fixedMatrix M sys.fri.logBlowup T ci
          sys.circuits[ci].preprocessedWidth := (Option.some.inj hci_eq).symm
      have hget : sys.circuits[ci] = sys.circuits.getD ci default := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci_lt]
      rw [hmeq, hget]
      simpa [fixedMatrix] using preprocessedWidth_le_maxWidthBound sys d hci_lt
  exact (h1.trans (hsum _ _ hrow_each)).trans (Nat.mul_le_mul_right _ hlen)

omit [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `merkleRootComp spongeIface (fixedMats M sys T)` is unconditionally in `CompInDomain` for any
`rowMax ≥ sys.circuits.size * maxWidthBound sys d` (in particular, `pinnedSpongeRowMax`). -/
theorem compInDomain_merkleRootComp_fixedMats {stepMax chunkMax rowMax : ℕ}
    (M : StarkModel F EF K) (sys : System F D_dig) (T : FixedTrace F) (d : ℕ)
    (hrowMax : sys.circuits.size * maxWidthBound sys d ≤ rowMax)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q) :
    CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
      (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D_dig)
        (Chal := UTensorChal K fslots slots width)) (fixedMats M sys T)) f :=
  compInDomain_merkleRootComp (fixedMats M sys T)
    (fun h j => (length_groupAt_fixedMats_le M sys T d h j).trans hrowMax) f

end FixedTreeComp

/-! ## 3. Concrete Pre-Adversary Honest Keygen Standard-QRO for Pinned Batches -/

section PinnedFixedKeygenStdQro

open Cryptix.CertiFRI.P3.GoldilocksExt3

/-- The honest classical pre-adversary fixed-trace commitment root under concrete ideal-sponge
oracle `H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width`: literally the Merkle
root of `fixedMatsF starkModel sys T` hashed with `pinnedSpongeOracle sys B H` (the ideal-sponge
counterpart of `FixedKeygen.fixedRoot sys T`). -/
noncomputable def pinnedFixedRootH {fslots slots width : ℕ}
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (B : Bounds)
    (H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : Digest :=
  Merkle.root
    (inputHasher starkModel.toFieldModel (hasherOf (spongeToFS s₀ (pinnedSpongeOracle sys B H))))
    (fixedMatsF starkModel sys T)

/-- **Unconditional Pre-Adversary Honest Classical Keygen Standard-QRO Soundness (Base-Field Tuples)
for CertiFRI's Concrete Pinned Batch Verifier (`stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond`)**:

Models pre-adversary honest classical keygen over the concrete finite ideal-sponge + Merkle oracle
`H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width`:
1. Honest classical keygen runs `d_H := pinnedFixedRootH s₀ sys T B H` (`≤ NT := fixedRootQueries
   starkModel sys T` classical hash queries) BEFORE the quantum adversary begins.
2. The `Q`-query quantum adversary `advU d_H` receives `d_H` before query 0 and interacts quantumly
   with `H` via `permOracleV pinnedOpY`, outputting a batch attempt `attempt d_H a`.
3. Under any keyed family `doomedFam` over `d : Digest` (covering both full-cap
   `sdoomedPinnedFam` and 133-bit height-guarded `sdoomedPinnedFamH` / `sdoomedPinnedFamMultiH`),
   the uniform average probability over `H` that `batchPinnedPrunedSpongeAccepts` accepts
   `attempt d_H a` for `sys.withFixedCommit d_H`, `BatchCoveredPinned` holds, `P_att` holds,
   `statementOk` holds, AND **`¬ BatchStatementHoldsBase starkModel sys T B` (binding every fixed
   column to `fixedInterp starkModel T ci i`, integer `IntBalancedBy`, AND base-field `TuplesBase`
   polynomial coefficients!)** is at most:
   `32 * (Q + Nv + 2 * NT)^2 * εmax + 96 * (Q + Nv + 2 * NT)^3 / 2^256 + 2 * (Nv + NT) / |Y|`.

Zero abstract `SpongeDbBridge`, zero `CompInDomain`, zero `hAcc`. -/
theorem stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hkey : balanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepMax := pinnedSpongeMaxSteps B.toBounds 32
  set chunkMax := pinnedSpongeChunkMax sys B.toBounds 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let keygenComp : OracleComp (fun _ : PinnedSpongeQuery sys B.toBounds =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery rootCompSponge
  have hNT_qb : keygenComp.QueryBound NT :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkg_run : ∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      keygenComp.run H = pinnedFixedRootH s₀ sys T B.toBounds H := fun H => by
    dsimp only [keygenComp, rootCompSponge, pinnedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sys T (pinnedSpongeOracle sys B.toBounds H)]
  let verCompSponge : Digest →
      (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun d a =>
      rootCompSponge.bind fun _ =>
        batchComp s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity (attempt d a)
  let verComp : Digest →
      (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : PinnedSpongeQuery sys B.toBounds =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun d a => bridge.compileComp encQuery (verCompSponge d a)
  have hVerQb : ∀ d a, (verComp d a).QueryBound (Nv + NT) := fun d a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity (attempt d a)).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity
        (attempt d a)).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (PinnedSpongeQuery sys B.toBounds) := by
    by_contra h
    have hemp : (Finset.univ : Finset (PinnedSpongeQuery sys B.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let x0 : PinnedSpongeQuery sys B.toBounds := Classical.arbitrary _
  let BadDB : (PinnedSpongeQuery sys B.toBounds → Option (PinnedSpongeAns fslots slots width)) →
      Prop :=
    DbHasSpongeBad bridge s₀ stepMax (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepMax (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbrSound_collapseDoomed h0 (hstep_doomedAll hkeyed h0 hstepFam) stepMax
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_co))
        (PinnedSpongeQuery sys B.toBounds) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT + Q + (Nv + NT) = Q + Nv + 2 * NT := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (d : Digest)
      (a : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))
      (H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width)
      (D : PinnedSpongeQuery sys B.toBounds → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (PinnedSpongeQuery sys B.toBounds))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      d = keygenComp.run H →
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp d a)) →
      (∀ (k : Fin (Nv + NT)) (x : PinnedSpongeQuery sys B.toBounds), trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : PinnedSpongeQuery sys B.toBounds), trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro d a H D trX trY hd_eq ⟨haccH, hcov, hPatt, hstmt, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set pa := attempt d a
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp d a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb d a) H (trYFun pinnedY0 trY) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdomH : CompInDomain encQuery (verCompSponge d a) (pinnedSpongeOracle sys B.toBounds H) := by
      rw [compInDomain_bind]
      refine ⟨compInDomain_merkleRootComp_fixedMats starkModel sys T 3 (Nat.le_max_left ..) _, ?_⟩
      exact compInDomain_batchComp_of_accepts s₀ starkModel sys' B.toBounds multiArity hcap hfixed
        (pinnedSpongeOracle sys B.toBounds H) pa haccH hcov
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hXH hXD hdomH
    obtain ⟨l', _, hlu, _, hgood⟩ := goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam)
      s₀ stepMax D hnoBad
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD (pinnedSpongeOracle sys B.toBounds H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v hqv => by
      simp [f_D, ← hlu q, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v := fun q v hqv =>
      hfD q v (by rw [hlu q]; exact hlD q v hqv)
    obtain ⟨r_out, l₁, hroot_ver, hbatch_ver⟩ := outcome_bind.mp hout_ver
    have hl₁_H : ∀ q v, l₁.dlookup q = some v → pinnedSpongeOracle sys B.toBounds H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hbatch_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      rw [hd_eq, hkg_run H, pinnedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have haccD : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
        hcap hfixed hmainW hbatch_ver hlH hlfD hcov haccH
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hbatch_ver.prefix))
    have hbatchD : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa)
        l' ((verComp d a).run H) l' :=
      outcome_of_dlookup_subset hbatch_ver (fun q v hqv => by rw [hlu q]; exact hlD q v hqv)
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepMax l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hgood_pin : GoodLogSponge
        (sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d)) s₀ stepMax l' := by
      have heqFam : doomedFam d =
          sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d) :=
        funext fun msgs => funext fun chals => propext (hDom d msgs chals)
      exact heqFam ▸ hgood_d
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts haccD hcov
    have hpre : PreOk sys B.toBounds pa.batch.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have hviol := verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ starkModel sys' θ B.toBounds
      multiArity hcap (V d) (Pd d) (hPd d) hplain Fp3Model.two_ne_zero
      hfixed hheightOk hmainW hθρ hθ1 hgood_pin hfD pa hbatchD haccD hcov
      (fun hpr => hdecV d pa hcov hPatt hpr) (hshardV d)
    refine hviol fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
    have := fp3Model_charP
    obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
      intBalanced_batchItemsJ_of_checks (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
        (fun q hq => (hpairs q hq).2) hbal hkey hstmt
    have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
      (by rw [batchPinnedPrunedSpongeAccepts] at haccD; exact haccD)
    refine ⟨w, ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
      ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩,
      fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
    · exact natDegree_le_iff_degree_le.mpr
        (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
    · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
      exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
        (heights_of_accepts haccD hhdr) hθ hp hfix (hpairs q hq).1 i hi
  have hmain := stdQro_preKeygen_compressedOracle_bound keygenComp default NT hNT_qb verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun d a H =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
        (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
      P_att (attempt d a) ∧
      statementOk sys (preambleClaims (attempt d a).batch.preamble)
        (attempt d a).batch.preamble.messages = true ∧
      ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
    BadDB hImp hBad
  have hEqSum :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (keygenComp.run H))
            multiArity (pinnedSpongeOracle sys B.toBounds H) (attempt (keygenComp.run H) a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (keygenComp.run H)) B.toBounds
            (attempt (keygenComp.run H) a) ∧
          P_att (attempt (keygenComp.run H) a) ∧
          statementOk sys (preambleClaims (attempt (keygenComp.run H) a).batch.preamble)
            (attempt (keygenComp.run H) a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt (keygenComp.run H) a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [hkg_run H]
  rw [hEqSum]
  exact hmain

/-- **Corollary (`BatchStatementHolds`):** forgets `TuplesBase` from
`stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond`. -/
theorem stdQro_verifyBatchPinned_fixedKeygen_concrete_uncond
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hkey : balanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHolds starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHolds starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  have hbase := stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond s₀ sys T θ B multiArity
    hcap doomedFam hkeyed V Pd hPd hDom P_att hdecV hshardV hplain hmainW hfixed hheightOk
    hθ0 hθ1 hgap h0 hstepFam hkey hT hAdvU hψ0 Q Nv hNv attempt
  have hmono :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHolds starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) :=
    Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ⟨h1, h2, h3, h4, hnot⟩ =>
        ⟨h1, h2, h3, h4, fun hbase => hnot hbase.holds⟩) _
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hbase

end PinnedFixedKeygenStdQro

end Cryptix.CertiFRI.Qrom
