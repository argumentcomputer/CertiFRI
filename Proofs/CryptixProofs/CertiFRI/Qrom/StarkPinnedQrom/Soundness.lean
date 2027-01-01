import CryptixProofs.CertiFRI.Qrom.StdEquiv
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.SpongeBound
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom.AcceptCongrMulti

/-!
# End-to-End Concrete QROM and Unconditional Standard-QRO Soundness

Parts 6–8 of the QROM soundness proof for CertiFRI's executable pinned batch STARK verifiers:
- Part 6: End-to-end concrete compressed-oracle QROM soundness (`qrom_soundness_verifyBatchPinned`,
  `qrom64_verifyBatchPinned_digest32`, `qrom128_verifyBatchPinned_digest64`, and arity specializations).
- Part 7: Generalized height/degree-guarded QROM soundness (`verifyBatchPinnedPrunedSpongeJ_good_of_variant`,
  `ForgePinnedWith`, `qrom64_verifyBatchPinned_digest32_of_pinPcsStep*`).
- Part 8: Oracle bridge (`compileComp`, `outcome_of_compileComp_recorded`), oracle-independent
  witness predicate (`BatchHasWitness`), and unconditional standard-QRO soundness theorems
  (`stdQro_verifyBatchPinned_uncond_of_pinPcsStep`,
  `stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep*`).
-/

namespace Cryptix.CertiFRI.Qrom

open scoped BigOperators
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark

/-! ## Part 6: End-to-End Concrete QROM Soundness for Pinned STARK Verifiers -/

section EndToEndPinnedQrom

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Fintype K] [Inhabited D_dig] [DecidableEq D_dig]
  [Fintype D_dig] [Nonempty D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ} {X W Y : Type}
  [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- **Unconditional `QromBcsLiftingModel D_dig` for CertiFRI's Executable Pinned Batch Verifier**
(`verifyBatchTensorPinned` when `multiArity = false`, `verifyBatchTensorMultiArityPinned`
when `multiArity = true`), with explicit compressed-oracle constants `C1 = 32, C2 = 96`
(`≤ cms19Conservative = ⟨32, 128⟩`), zero abstract `Forge`, zero undischarged `hForge`,
zero custom axioms, and zero `sorry`s. -/
noncomputable def qrom_bcs_model_verifyBatchPinned
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    QromBcsLiftingModel D_dig where
  C1 := 32
  C2 := 96
  hC1 := by norm_num
  hC2 := by norm_num
  Q := Q
  Nv := Nv
  ε_rbr := εmax
  hε_nonneg := h0
  forgeProb := measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv))
  hforge_nonneg := measProb_nonneg _ _
  hbound := by
    let _ : DecidablePred (DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B
        (pinPcs multiArity M sys θ)))) := Classical.decPred _
    have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
      hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have hrbr : RbrSound (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B
          (pinPcs multiArity M sys θ)))
        (fun _ => εmax) :=
      rbrSound_collapseDoomed h0
        (fun msgs _ hlen hd m =>
          (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots
            (pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery hpcs) hlen m hd).mono_right
            (hε msgs.length))
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
    have himp : ∀ s, ForgePinned bridge s₀ M sys θ B multiArity attempt s →
        DbHasSpongeBad bridge s₀
          (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
          (collapseDoomed (sdoomedPinnedL M sys (batchVariant sys B N) θ B
            (pinPcs multiArity M sys θ))) s.2 :=
      fun s hs => forgePinned_implies_flip_or_collision bridge s₀ M sys θ B multiArity
        hpcs.hcap hplain h2 hfixed hheightOk hN hcast hmainW hθρ hθ1 attempt s hs
    have hmono := measProb_mono himp (runAlg alg (Q + Nv))
    have hbad := compressed_oracle_sponge_bad_bound bridge hObs hExtract (s₀ := s₀) hrbr
      (fun _ _ => le_rfl) h0 hV alg hO (Q + Nv)
    have hNcast : ((Q + Nv : ℕ) : ℝ) = (Q + Nv : ℝ) := Nat.cast_add Q Nv
    rw [hNcast] at hbad
    exact hmono.trans hbad

/-- **End-to-End Concrete QROM Soundness for `verifyBatchTensorPinned` &
`verifyBatchTensorMultiArityPinned` (`qrom_soundness_verifyBatchPinned`).**
Directly bounds the Born-rule measurement probability of the concrete forgery event
`ForgePinned` (accepted by `batchPinnedPrunedSpongeAccepts`, covered by `BatchCoveredPinned`,
verifier queries recorded in the database, and violating `BatchViolatesPinnedJ`) after
`Q + Nv` compressed-oracle queries:
```
measProb (ForgePinned ...) (runAlg alg (Q + Nv))
  ≤ 32 * (Q + Nv) ^ 2 * εmax + 96 * (Q + Nv) ^ 3 / |D_dig|.
``` -/
theorem qrom_soundness_verifyBatchPinned
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      32 * (Q + Nv : ℝ) ^ 2 * εmax +
      96 * (Q + Nv : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) :=
  (qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    hV alg hO Q Nv attempt).hbound

/-- **End-to-End 64-bit QROM Soundness over 32-byte `Cryptix.CertiFRI.P3.Digest` (`|Digest| = 2 ^ 256`)**
for both `verifyBatchTensorPinned` (`multiArity = false`) and
`verifyBatchTensorMultiArityPinned` (`multiArity = true`): at `εmax ≤ (3 / 4) / 2 ^ 133` and
`Q + Nv ≤ 2 ^ 64`, `measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchPinned_digest32
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_soundness_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Strict sub-unit 64-bit QROM corollary over 32-byte `Cryptix.CertiFRI.P3.Digest`:
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) < 1` for all `Q + Nv ≤ 2 ^ 64`. -/
theorem qrom64_verifyBatchPinned_digest32_sub_one
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) < 1 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_sub_one_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Quadratic advantage decay corollary over 32-byte `Cryptix.CertiFRI.P3.Digest`:
for any `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`,
`measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem qrom64_verifyBatchPinned_digest32_decay
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_advantage_decay_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v6 hs hQ

/-- **End-to-End 128-bit QROM Soundness over 64-byte `Cryptix.CertiFRI.P3.Digest64` (`|Digest64| = 2 ^ 512`)**
for both `verifyBatchTensorPinned` (`multiArity = false`) and
`verifyBatchTensorMultiArityPinned` (`multiArity = true`): at `εmax ≤ (3 / 4) / 2 ^ 261` and
`Q + Nv ≤ 2 ^ 128`, `measProb (ForgePinned ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 128) ^ 2`. -/
theorem qrom128_verifyBatchPinned_digest64
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest64 K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest64) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest64)
    (θ : ℝ) (B : Bounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v7 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 261)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 128)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest64)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B multiArity attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B multiArity attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  let m := qrom_bcs_model_verifyBatchPinned bridge hObs hExtract s₀ M sys θ B multiArity hplain h2
    hmainW hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    hpcs hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_soundness_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned, cms19Conservative]; norm_num)
    hε_v7 hQ

/-- Specialized 64-bit QROM soundness for binary-arity `verifyBatchTensorPinned`
(`multiArity = false`) over 32-byte `Cryptix.CertiFRI.P3.Digest`. -/
theorem qrom64_verifyBatchTensorPinned_digest32
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF Cryptix.CertiFRI.P3.Digest K) (hs : SupportedP M sys v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B false attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B false attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32 bridge hObs hExtract s₀ M sys θ B false hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
    hε_v6 hV alg hO hQ attempt

/-- Specialized 64-bit QROM soundness for variable-arity `verifyBatchTensorMultiArityPinned`
(`multiArity = true`) over 32-byte `Cryptix.CertiFRI.P3.Digest`. -/
theorem qrom64_verifyBatchTensorMultiArityPinned_digest32
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF Cryptix.CertiFRI.P3.Digest K) (hs : SupportedP M sys v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinned bridge s₀ M sys θ B true attempt)] :
    measProb (ForgePinned bridge s₀ M sys θ B true attempt) (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 :=
  qrom64_verifyBatchPinned_digest32 bridge hObs hExtract s₀ M sys θ B true hplain h2 hmainW
    hfixed hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth
    ⟨hcap, hpcs⟩ hε h0 hε_v6 hV alg hO hQ attempt

end EndToEndPinnedQrom

/-! ## Part 7: Generalized Height/Degree-Guarded QROM Soundness (Arbitrary `sys.maxLogDegree`)

Real decoded wire keys (`Key.toPinnedSystem`) set `sys.maxLogDegree := twoAdicity - logBlowup`
(`30` for inner `v6`, `28` for Endpoint 1), which exceeds the `sys.maxLogDegree ≤ 23` global bound
assumed by the unguarded PCS theorems. This section generalizes `verifyBatchPinnedPrunedSpongeJ_good`,
`ForgePinned`, and the end-to-end compressed-oracle QROM theorems to ANY `Variant` `V` and ANY
guarded `PinPcsState` `Pd` (such as `pinPcsBinH` and `pinPcsMultiH`) with per-header active
log-degree guard `BatchLogDegLE Dmax`. -/

section GeneralizedVariantQrom

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-- Every active trace log-degree in every shard header of `a` is at most `Dmax`. -/
def BatchLogDegLE (Dmax : ℕ) (a : PAttemptPruned F EF D_dig) : Prop :=
  ∀ hdr ∈ a.batch.preamble.headers,
    ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax

/-- Generalized deterministic pinned batch soundness in a good log of `sdoomedPinnedL M sys V θ B Pd`,
for ANY variant `V` and ANY height/challenge-guarded `PinPcsState` `Pd` implying
`pinPcs multiArity M sys θ` along `V` (covering both binary and variable-arity folding and
arbitrary `sys.maxLogDegree`). -/
theorem verifyBatchPinnedPrunedSpongeJ_good_of_variant
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL M sys V θ B Pd) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D_dig)
    {l₀ : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdec : PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ) (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i) :
    ¬ BatchViolatesPinnedJ s₀ M sys θ l f a := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk hproof
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.covered.claims h hh).1
      (hcov.covered.claims h hh).2
  have hdec' := hdec hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsAll (Array.getElem_mem h0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  have hone : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (pinVals M (a.pinned.getD i #[]))) θ (M.baseRows (spongeCommittedRow l))
          proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2)
          (M.ext.toModel (claimsAccumulator (pinnedChalsOf s₀ M sys f a).2.1
            (pinnedChalsOf s₀ M sys f a).2.2 hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        PinnedTranscript (sdoomedPinnedL M sys V θ B Pd)
          m0 pm l
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : V.shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i :=
      hshardV _ i proof hi
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedSponge s₀ M sys θ B multiArity hcap V hfixed
      hheightOk hθρ hθ1 hP sdoomedPinnedL_nil hgood hf proof m0 pm [observeNat i]
      (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec' hpre
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1 _
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 (hdr := hdr)
      (by rw [hshardIdx]; exact hh)
      (by rw [hshardIdx, pinsOf_pinnedMessage hpinsAll]) hpinsP hactive hstage1 hlogs
      (by
        rw [hdigs, ← hstage1]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), rfl⟩))
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ hz hβ hγ hs' rfl hcheck
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨-, -, msgs, chals, hPm, hml, hcl3, hraw0, hraw1, hcom0, hzf, hβf, hγf⟩ :=
    hone 0 hdr0 proof0 hh0 hproof0
  have htwoPairs : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs⟩ := hparts _ _ _ hh hproof
    obtain ⟨-, htwo, -⟩ := hone _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec') hpre hcov.rows htwoPairs
  rw [hraw1, pinsOf_pinnedMessage hpinsAll] at hpd
  have htake : (chals.take 3).map (·.field) =
      [tFieldAt chals 0, tFieldAt chals 1, tFieldAt chals 2] := by
    match chals, hcl3 with
    | c0 :: c1 :: c2 :: rest, _ => rfl
  rw [htake, hzf, hβf, hγf] at hpd
  have hd : PinnedDoomed M sys (M.baseRows (spongeCommittedRow l)) θ pre (batchPinVals M a.pinned)
      [M.ext.toModel (pinnedChalsOf s₀ M sys f a).1, M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1,
        M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2] := by
    refine (pinnedDoomed_congr (fun hdr hh => ?_) (fun root hroot => ?_) _ _).mp hpd
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩)
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
  exact fun hviol => hviol (exists_balanced_of_pinnedChecks h2 hplain a.pinned hsz
    (fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩)
    hd hmsgs hzero)

section ForgeWith

variable {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- Generalized concrete forgery event pairing `ForgePinned` with an attempt filter `P_att`
(e.g. `BatchLogDegLE 23` for decoded production keys with arbitrary `sys.maxLogDegree`). -/
def ForgePinnedWith
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (P_att : PAttemptPruned F EF D_dig → Prop)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    (s : COState (X × W) X Y) : Prop :=
  ForgePinned bridge s₀ M sys θ B multiArity attempt s ∧ P_att (attempt s.1)

omit [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y] in
/-- Direct `hForge` discharge for any variant `V` and guarded `PinPcsState` `Pd`. -/
theorem forgePinnedWith_implies_flip_or_collision
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF D_dig → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ) (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    (s : COState (X × W) X Y)
    (hforge : ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt s) :
    DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))
      s.2 := by
  by_contra hno
  obtain ⟨⟨f, hf, hacc, hcov, ⟨l₀, b, hout⟩, hviol⟩, hPatt⟩ := hforge
  obtain ⟨l', _, hlu, hcom, hgood⟩ := goodLogSponge_of_not_dbBad bridge
    (sdoomedPinnedL M sys V θ B Pd)
    s₀ (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) s.2 hno
  have hf' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (by rwa [← hlu x])
  have hout' : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys (attempt s.1).batch.preamble)
      (pinnedMessage (attempt s.1).pinned) (attempt s.1).pinned
      ((attempt s.1).batch.proofs.toList.take B.shards) 0) l' b l' :=
    outcome_of_dlookup_subset hout (fun q y hqy => by rwa [hlu q])
  have hviol' : BatchViolatesPinnedJ s₀ M sys θ l' f (attempt s.1) :=
    (batchViolatesPinnedJ_congr_committedRow s₀ M sys θ hcom f (attempt s.1)).mpr hviol
  exact verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ M sys θ B multiArity hcap V Pd hP
    hplain h2 hfixed hheightOk hmainW hθρ hθ1 hgood hf' (attempt s.1) hout' hacc hcov
    (hdecV (attempt s.1) hcov hPatt) hshardV hviol'

/-- Generalized `QromBcsLiftingModel D_dig` for any `Variant` `V` and guarded `PinPcsStep` `Pd`
(supporting arbitrary `sys.maxLogDegree`, including real decoded production keys). -/
noncomputable def qrom_bcs_model_verifyBatchPinned_of_pinPcsStep
    [Fintype K] [Fintype D_dig] [Nonempty D_dig]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF D_dig → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ) (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    (Q Nv : ℕ)
    (attempt : X × W → PAttemptPruned F EF D_dig)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    QromBcsLiftingModel D_dig where
  C1 := 32
  C2 := 96
  hC1 := by norm_num
  hC2 := by norm_num
  Q := Q
  Nv := Nv
  ε_rbr := εmax
  hε_nonneg := h0
  forgeProb := measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
    (runAlg alg (Q + Nv))
  hforge_nonneg := measProb_nonneg _ _
  hbound := by
    let _ : DecidablePred (DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))) := Classical.decPred _
    have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
      hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have hrbr : RbrSound (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))
        (fun _ => εmax) :=
      rbrSound_collapseDoomed h0
        (fun msgs _ hlen hd m =>
          (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
            (hε msgs.length))
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
    have himp : ∀ s, ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt s →
        DbHasSpongeBad bridge s₀
          (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
          (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2 :=
      fun s hs => forgePinnedWith_implies_flip_or_collision bridge s₀ M sys θ B multiArity hcap
        V Pd hP P_att hdecV hshardV hplain h2 hfixed hheightOk hmainW hθρ hθ1 attempt s hs
    have hmono := measProb_mono himp (runAlg alg (Q + Nv))
    have hbad := compressed_oracle_sponge_bad_bound bridge hObs hExtract (s₀ := s₀) hrbr
      (fun _ _ => le_rfl) h0 hV alg hO (Q + Nv)
    have hNcast : ((Q + Nv : ℕ) : ℝ) = (Q + Nv : ℝ) := Nat.cast_add Q Nv
    rw [hNcast] at hbad
    exact hmono.trans hbad

/-- Generalized 64-bit QROM soundness over 32-byte `Cryptix.CertiFRI.P3.Digest` for any `Variant` `V` and
guarded `PinPcsStep` `Pd` (arbitrary `sys.maxLogDegree`):
`measProb (ForgePinnedWith ... P_att ...) (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 64) ^ 2`. -/
theorem qrom64_verifyBatchPinned_digest32_of_pinPcsStep [Fintype K]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  let m := qrom_bcs_model_verifyBatchPinned_of_pinPcsStep bridge hObs hExtract s₀ M sys θ B
    multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed hheightOk hθ0 hθ1 hgap hL
    hεpcs hfslots hstep hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_soundness_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Strict sub-unit (`< 1`) corollary of `qrom64_verifyBatchPinned_digest32_of_pinPcsStep`. -/
theorem qrom64_verifyBatchPinned_digest32_of_pinPcsStep_sub_one [Fintype K]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
        (runAlg alg (Q + Nv)) < 1 := by
  let m := qrom_bcs_model_verifyBatchPinned_of_pinPcsStep bridge hObs hExtract s₀ M sys θ B
    multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed hheightOk hθ0 hθ1 hgap hL
    hεpcs hfslots hstep hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_sub_one_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    hε_v6 hQ

/-- Quadratic advantage decay corollary (`≤ 1 / 2 ^ (2 * s)`) of
`qrom64_verifyBatchPinned_digest32_of_pinPcsStep`. -/
theorem qrom64_verifyBatchPinned_digest32_of_pinPcsStep_decay [Fintype K]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    {V_o : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_o x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_o)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (attempt : X × W → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    [DecidablePred (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)] :
    measProb (ForgePinnedWith bridge s₀ M sys θ B multiArity P_att attempt)
        (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  let m := qrom_bcs_model_verifyBatchPinned_of_pinPcsStep bridge hObs hExtract s₀ M sys θ B
    multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed hheightOk hθ0 hθ1 hgap hL
    hεpcs hfslots hstep hε h0 hV alg hO Q Nv attempt
  exact qrom_bcs_advantage_decay_v6_of_model m
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    (by dsimp only [m, qrom_bcs_model_verifyBatchPinned_of_pinPcsStep, cms19Conservative]; norm_num)
    hε_v6 hs hQ

end ForgeWith

end GeneralizedVariantQrom

/-! ## Part 8: Unconditional Standard-QRO Soundness (Zero Assumed `hAcc`)

Closes the remaining standard-QRO soundness gap completely:
1. Compiles CertiFRI's concrete bounded-query verifier computation `shardsCompPinnedSponge`
   into a concrete `(X → Y)` oracle computation `bridge.compileComp encQuery (batchComp ...)`
   executed by the reversible transcript-recording unitary `verUOfComp` from `StdEquiv.lean`.
2. Proves query-completeness congruence (`batchPinnedPrunedSpongeAccepts_congr_of_outcome`):
   any two `STAnsSponge` oracles agreeing on the `Outcome` log of `shardsCompPinnedSponge`
   make `batchPinnedPrunedSpongeAccepts` return the exact same acceptance verdict (for both
   binary-arity `verifyBatchTensorPinned` and variable-arity `verifyBatchTensorMultiArityPinned`).
3. Defines the purely classical, oracle-independent witness predicate `BatchHasWitness` whose
   negation implies `BatchViolatesPinnedJ` for every log `l` and oracle `f`.
4. Composes `stdQro_classicalVerifier_recording_bound` (Zhandry's recording lemma, sharp error
   `2 * Nv / |Y|`), `measProb_db_liftAdv`, `forgePinnedWith_implies_flip_or_collision`, and
   `compressed_oracle_sponge_bad_bound`, and absorbs `2 * Nv / |Y|` cleanly into
   `((Q + Nv) / 2 ^ 64) ^ 2` (and `< 1` at `Q + Nv ≤ 2 ^ 64`) over 32-byte `Cryptix.CertiFRI.P3.Digest`. -/

section UnconditionalStdQro

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ### 8A. Oracle Bridge & Compiled Verifier Computation -/


/-- Canonical fallback `UTensorAns` (zero field elements and zero bit-slots). -/
def defaultUTensorAns : UTensorAns K fslots slots width :=
  (fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos width⟩)

/-- Canonical fallback answer for `STAnsSponge` on unencoded queries. -/
def defaultAnsSponge :
    ∀ q, STAnsSponge F EF D_dig K fslots slots width q
  | .chal _ _ _ => ((default : D_dig), defaultUTensorAns)
  | .other _ => (default : D_dig)

/-- Decode a single compressed-oracle answer `(x, y)` into an answer for sponge query `q`. -/
def SpongeDbBridge.ansOf {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y) (x : X) (y : Y) :
    (q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig)) →
      STAnsSponge F EF D_dig K fslots slots width q
  | .chal _ _ _ => ((bridge.obs x y).getD default, bridge.extractChal y)
  | .other _ => (bridge.obs x y).getD default

/-- Canonical `STAnsSponge` oracle induced by a classical random oracle `H : X → Y` via
`bridge` and partial query encoder `encQuery`. -/
def SpongeDbBridge.oracleOf {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (H : X → Y) : ∀ q, STAnsSponge F EF D_dig K fslots slots width q :=
  fun q =>
    match encQuery q with
    | some x => bridge.ansOf x (H x) q
    | none => defaultAnsSponge q

/-- Compile any `STAnsSponge` oracle computation `c` into a concrete `(X → Y)` oracle
computation by encoding each query via `encQuery` (falling back to `defaultAnsSponge` without
querying if `encQuery q = none`). -/
def SpongeDbBridge.compileComp {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    {α : Type*} :
    OracleComp (STAnsSponge F EF D_dig K fslots slots width) α →
      OracleComp (fun _ : X => Y) α
  | .pure v => .pure v
  | .queryBind q k =>
    match encQuery q with
    | some x => .queryBind x fun y => bridge.compileComp encQuery (k (bridge.ansOf x y q))
    | none => bridge.compileComp encQuery (k (defaultAnsSponge q))

/-- Predicate asserting that every query issued by `c` when executed against `f` lies in the
finite encoded domain of `encQuery`. -/
def CompInDomain {X : Type}
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    {α : Type*} :
    OracleComp (STAnsSponge F EF D_dig K fslots slots width) α →
      (∀ q, STAnsSponge F EF D_dig K fslots slots width q) → Prop
  | .pure _, _ => True
  | .queryBind q k, f => (encQuery q).isSome ∧ CompInDomain encQuery (k (f q)) f

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem compInDomain_bind {X : Type}
    {encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X}
    {α β : Type*} {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
    {k : α → OracleComp (STAnsSponge F EF D_dig K fslots slots width) β}
    {f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q} :
    CompInDomain encQuery (c.bind k) f ↔
      CompInDomain encQuery c f ∧ CompInDomain encQuery (k (c.run f)) f := by
  induction c with
  | pure v => simp [CompInDomain, OracleComp.bind, OracleComp.run]
  | queryBind q cont ih =>
    simp only [CompInDomain, OracleComp.bind, OracleComp.run, ih, and_assoc]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_compileComp {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    {α : Type*} :
    ∀ {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α} {n : ℕ},
      c.QueryBound n → (bridge.compileComp encQuery c).QueryBound n
  | .pure _, _, _ => trivial
  | .queryBind _ _, 0, hb => False.elim hb
  | .queryBind q k, n + 1, hb => by
    unfold SpongeDbBridge.compileComp
    cases hq : encQuery q with
    | some x =>
      intro y
      exact queryBound_compileComp bridge encQuery (hb (bridge.ansOf x y q))
    | none =>
      exact (queryBound_compileComp bridge encQuery (hb (defaultAnsSponge q))).mono (Nat.le_succ n)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem SpongeDbBridge.decodeEntry_ansOf {X Y : Type}
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    {x : X} {y : Y}
    {q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig)}
    (hdec : bridge.decQuery x = some q)
    (hobs : (bridge.obs x y).isSome) :
    bridge.decodeEntry x y = some ⟨q, bridge.ansOf x y q⟩ := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hobs
  cases q <;> simp [SpongeDbBridge.decodeEntry, SpongeDbBridge.ansOf, hdec, hd]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
private theorem outcome_of_compileComp_recorded_aux {X Y : Type} [Fintype X] [DecidableEq X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (H : X → Y) (D : X → Option Y)
    {α : Type*} :
    ∀ {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
      {lX₀ lX₁ : Log (fun _ : X => Y)} {v : α},
      Outcome (bridge.compileComp encQuery c) lX₀ v lX₁ →
      (∀ x y, lX₁.dlookup x = some y → H x = y) →
      (∀ x y, lX₁.dlookup x = some y → D x = some y) →
      CompInDomain encQuery c (bridge.oracleOf encQuery H) →
      ∀ (lS₀ : Log (STAnsSponge F EF D_dig K fslots slots width)),
        (∀ q a, lS₀.dlookup q = some a → bridge.oracleOf encQuery H q = a) →
        (∀ q a, lS₀.dlookup q = some a → (bridge.dbLog D).dlookup q = some a) →
        ∃ lS₁ : Log (STAnsSponge F EF D_dig K fslots slots width),
          Outcome c lS₀ v lS₁ ∧
          (∀ q a, lS₁.dlookup q = some a → bridge.oracleOf encQuery H q = a) ∧
          (∀ q a, lS₁.dlookup q = some a → (bridge.dbLog D).dlookup q = some a)
  | .pure a, _, _, _, houtX, _, _, _, lS₀, hlH, hlD => by
      obtain ⟨rfl, _⟩ := outcome_pure.mp houtX
      exact ⟨lS₀, ⟨rfl, rfl⟩, hlH, hlD⟩
  | .queryBind q k, lX₀, lX₁, v, houtX, hH, hD, hdom, lS₀, hlH, hlD => by
      obtain ⟨hdom_q, hdom_k⟩ := hdom
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdom_q
      unfold SpongeDbBridge.compileComp at houtX
      rw [hx] at houtX
      have hStep : ∃ y lX', lX₁.dlookup x = some y ∧
          Outcome (bridge.compileComp encQuery (k (bridge.ansOf x y q))) lX' v lX₁ := by
        cases hluX : lX₀.dlookup x with
        | some y =>
          rw [outcome_queryBind_of_lookup hluX] at houtX
          exact ⟨y, lX₀, dlookup_of_prefix hluX houtX.prefix, houtX⟩
        | none =>
          rw [outcome_queryBind_of_fresh hluX] at houtX
          obtain ⟨y, hy⟩ := houtX
          have hlu1 : (lX₀ ++ ([⟨x, y⟩] : Log (fun _ : X => Y))).dlookup x = some y := by
            rw [List.dlookup_append, hluX, Option.none_or, List.dlookup_cons_eq]
          exact ⟨y, lX₀ ++ [⟨x, y⟩], dlookup_of_prefix hlu1 hy.prefix, hy⟩
      obtain ⟨y, lX', hlX_x, hout_k⟩ := hStep
      have hHx : H x = y := hH x y hlX_x
      have hDx : D x = some y := hD x y hlX_x
      have hfq : bridge.oracleOf encQuery H q = bridge.ansOf x y q := by
        simp [SpongeDbBridge.oracleOf, hx, hHx]
      rw [hfq] at hdom_k
      have hdecx : bridge.decQuery x = some q := hEnc q x hx
      have hobsx : (bridge.obs x y).isSome := hObsSome x y (by simp [hdecx])
      have hmemD : (⟨q, bridge.ansOf x y q⟩ :
          Sigma (STAnsSponge F EF D_dig K fslots slots width)) ∈ bridge.dbLog D :=
        (bridge.mem_dbLog_iff D _).mpr ⟨x, y, hDx, bridge.decodeEntry_ansOf hdecx hobsx⟩
      have hluD : (bridge.dbLog D).dlookup q = some (bridge.ansOf x y q) :=
        (dlookup_eq_some_iff_of_nodup_fst (bridge.nodup_map_fst_dbLog D)).mpr hmemD
      cases hluS : lS₀.dlookup q with
      | some a =>
        have ha : a = bridge.ansOf x y q := by
          rw [← hfq]
          exact (hlH q a hluS).symm
        subst ha
        obtain ⟨lS₁, houtS, hlH₁, hlD₁⟩ :=
          outcome_of_compileComp_recorded_aux bridge encQuery hEnc hObsSome H D hout_k hH hD hdom_k
            lS₀ hlH hlD
        exact ⟨lS₁, (outcome_queryBind_of_lookup hluS _ _ _).mpr houtS, hlH₁, hlD₁⟩
      | none =>
        have hlH' : ∀ q' a',
            (lS₀ ++ ([⟨q, bridge.ansOf x y q⟩] : Log (STAnsSponge F EF D_dig K fslots slots width))).dlookup q' = some a' →
            bridge.oracleOf encQuery H q' = a' := by
          intro q' a' h'
          rw [List.dlookup_append] at h'
          cases h1 : lS₀.dlookup q' with
          | some a1 =>
            rw [h1, Option.some_or, Option.some.injEq] at h'
            subst h'; exact hlH q' a1 h1
          | none =>
            rw [h1, Option.none_or] at h'
            by_cases hqq' : q' = q
            · subst hqq'
              simp only [List.dlookup_cons_eq, Option.some.injEq] at h'
              rw [← h', hfq]
            · simp [List.dlookup] at h'
              exact absurd h'.1.symm hqq'
        have hlD' : ∀ q' a',
            (lS₀ ++ ([⟨q, bridge.ansOf x y q⟩] : Log (STAnsSponge F EF D_dig K fslots slots width))).dlookup q' = some a' →
            (bridge.dbLog D).dlookup q' = some a' := by
          intro q' a' h'
          rw [List.dlookup_append] at h'
          cases h1 : lS₀.dlookup q' with
          | some a1 =>
            rw [h1, Option.some_or, Option.some.injEq] at h'
            subst h'; exact hlD q' a1 h1
          | none =>
            rw [h1, Option.none_or] at h'
            by_cases hqq' : q' = q
            · subst hqq'
              simp only [List.dlookup_cons_eq, Option.some.injEq] at h'
              rw [← h', hluD]
            · simp [List.dlookup] at h'
              exact absurd h'.1.symm hqq'
        obtain ⟨lS₁, houtS, hlH₁, hlD₁⟩ :=
          outcome_of_compileComp_recorded_aux bridge encQuery hEnc hObsSome H D hout_k hH hD hdom_k
            (lS₀ ++ [⟨q, bridge.ansOf x y q⟩]) hlH' hlD'
        exact ⟨lS₁, (outcome_queryBind_of_fresh hluS _ _ _).mpr ⟨bridge.ansOf x y q, houtS⟩, hlH₁, hlD₁⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- Lift a recorded `(X → Y)` verifier execution outcome (`Outcome (bridge.compileComp encQuery c)`)
to a `STAnsSponge` outcome log `l_ver` whose lookups agree with both `bridge.oracleOf encQuery H`
and `bridge.dbLog D`. -/
theorem outcome_of_compileComp_recorded {X Y : Type} [Fintype X] [DecidableEq X]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    {H : X → Y} {D : X → Option Y}
    {α : Type*} {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
    {lX₁ : Log (fun _ : X => Y)} {v : α}
    (houtX : Outcome (bridge.compileComp encQuery c) [] v lX₁)
    (hH : ∀ x y, lX₁.dlookup x = some y → H x = y)
    (hD : ∀ x y, lX₁.dlookup x = some y → D x = some y)
    (hdom : CompInDomain encQuery c (bridge.oracleOf encQuery H)) :
    ∃ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width),
      Outcome c [] v l_ver ∧
      (∀ q a, l_ver.dlookup q = some a → bridge.oracleOf encQuery H q = a) ∧
      (∀ q a, l_ver.dlookup q = some a → (bridge.dbLog D).dlookup q = some a) :=
  outcome_of_compileComp_recorded_aux bridge encQuery hEnc hObsSome H D houtX hH hD hdom []
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)

/-! ### 8B. Purely Classical, Oracle-Independent Witness Predicate (`BatchHasWitness`) -/

/-- Oracle-independent witness existence for a pinned batch attempt `a`:
there exists a family of degree-bounded polynomial tuples `w` (one per active `(shard, circuit)`
pair) and some challenges `(z₀, β, γ)` such that every active pair satisfies all circuit
constraints (`¬ CircCFail`), stage-1 projections match the pinned values at `z₀` (`SelPinned`),
and all lookup items across the batch are balanced (`Balanced`).

Its negation `¬ BatchHasWitness M sys a` is a **purely classical, oracle-independent false
statement** implying `BatchViolatesPinnedJ s₀ M sys θ l f a` for EVERY log `l`, oracle `f`, and
proximity parameter `θ`. -/
def BatchHasWitness (M : StarkModel F EF K) (sys : System F D_dig)
    (a : PAttemptPruned F EF D_dig) : Prop :=
  ∃ (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → Polynomial K)
    (z₀ β γ : K),
    (∀ q ∈ shardPairs a.batch.preamble,
      (∀ i, (w q.1 q.2.2 i).degree < (2 ^ q.2.1.logDegrees.getD q.2.2.2 0 + 1 : ℕ)) ∧
      ¬ CircCFail M sys q.2.1.logDegrees β γ
        (lookupSum β γ (claimItems M q.2.1.claims))
        (accsOf M a.batch.proofs q.1) q.2.2
        (colsOfTuple (sys.circuits.getD q.2.2.1 default)
          (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
    SelPinned sys a.batch.preamble z₀ (batchPinVals M a.pinned)
      (fun h p => projTuple1 _ (w h p)) ∧
    Balanced (batchItemsJ M sys a.batch.preamble fun h p => projTuple1 _ (w h p))

/-- `¬ BatchHasWitness M sys a` implies `BatchViolatesPinnedJ s₀ M sys θ l f a` for every
log `l`, oracle `f`, and proximity parameter `θ`. -/
theorem batchViolatesPinnedJ_of_not_batchHasWitness
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    (l : Log (STAnsSponge F EF D_dig K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (a : PAttemptPruned F EF D_dig)
    (hno : ¬ BatchHasWitness M sys a) :
    BatchViolatesPinnedJ s₀ M sys θ l f a := by
  rintro ⟨w, hpairs, hsel, hbal⟩
  exact hno ⟨w,
    M.ext.toModel (pinnedChalsOf s₀ M sys f a).1,
    M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1,
    M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2,
    fun q hq => ⟨(hpairs q hq).1.1, (hpairs q hq).2⟩, hsel, hbal⟩

/-! ### 8D. Unconditional Standard-QRO Soundness Theorems (Zero Assumed `hAcc`) -/

section UncondStdQroTheorems

private theorem nonempty_of_isUnitState_prod {X W : Type*} [Fintype X] [Fintype W]
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0) : Nonempty X := by
  by_contra h
  have hemp : (Finset.univ : Finset (X × W)) = ∅ := by
    ext ⟨x, _⟩
    exact False.elim (h ⟨x⟩)
  unfold IsUnitState sqNorm at hψ0
  rw [hemp, Finset.sum_empty] at hψ0
  norm_num at hψ0

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem card_digest_le_card_of_obs {X Y : Type} [Fintype D_dig] [Nonempty D_dig]
    [Fintype Y] [Nonempty Y]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hx : ∃ x : X, (bridge.decQuery x).isSome) :
    (Fintype.card D_dig : ℝ) ≤ (Fintype.card Y : ℝ) := by
  obtain ⟨x, hdecx⟩ := hx
  let y0 : Y := Classical.arbitrary Y
  obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp (hObsSome x y0 hdecx)
  obtain ⟨S, hScard, hSmem⟩ := hObs x z0
  have hy0_mem : y0 ∈ S := hSmem y0 hz0
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨y0, hy0_mem⟩
  have hDpos : (0 : ℝ) < (Fintype.card D_dig : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := D_dig)
  have hle : (1 : ℝ) ≤ (1 / (Fintype.card D_dig : ℝ)) * (Fintype.card Y : ℝ) := h1.trans hScard
  rw [one_div_mul_eq_div, one_le_div hDpos] at hle
  exact hle

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem compInDomain_deriveSpongeA_one {X : Type}
    {encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X}
    {s₀ : D_dig}
    {next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig}
    {digCap : ℕ → ℕ}
    {f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q} :
    ∀ {k : ℕ}, 1 ≤ k →
      CompInDomain encQuery (deriveSpongeA s₀ next digCap k) f →
      CompInDomain encQuery (deriveSpongeA s₀ next digCap 1) f
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, h => h
  | k + 2, _, h => by
    rw [deriveSpongeA, compInDomain_bind] at h
    exact compInDomain_deriveSpongeA_one (k := k + 1) (by omega) h.1

omit [DecidableEq F] [DecidableEq EF] in
private theorem exists_encQuery_some_of_accepts_compInDomain {X : Type}
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    {f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {a : PAttemptPruned F EF D_dig}
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdom : CompInDomain encQuery (batchComp s₀ M sys B multiArity a) f) :
    ∃ q, (encQuery q).isSome := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨_, hall⟩, _⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  have h0p : 0 < a.batch.proofs.size := hsz ▸ h0
  have h0B : 0 < B.shards := lt_of_lt_of_le h0 hcov.covered.shards
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨proof0, hp0⟩ : ∃ proof0, a.batch.proofs[0]? = some proof0 :=
    ⟨_, Array.getElem?_eq_getElem h0p⟩
  have hshard0 : shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.2
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 0 hdr0
      (a.pinned.getD 0 #[]) proof0 = true := by
    refine hall ((hdr0, proof0), 0) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh0, hp0⟩
  simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at hshard0
  obtain ⟨⟨⟨⟨hshape0, hactive0⟩, _⟩, _⟩, _, hcheck0⟩ := hshard0
  have hpm : pm ≠ [] := by
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsOk (Array.mem_of_getElem? hh0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpinsP : shardPinsOk sys proof0.active (a.pinned.getD 0 #[]) = true := by
    have hp := hpinsOk
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi_pin : 0 < a.pinned.size := by rw [hpsz]; exact h0
    have hpi : a.pinned[0]? = some (a.pinned.getD 0 #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_pin, Option.getD_some]
    rw [← hactive0]
    refine hpall (hdr0, a.pinned.getD 0 #[]) (List.mem_iff_getElem?.mpr ⟨0, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh0, hpi⟩
  set next0 := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
    (proof0.withPaths #[] #[]) m0 pm [observeNat 0] (a.pinned.getD 0 #[])
  set ms0 := fun j => next0 j (fsTranscriptA fFS next0 j)
  obtain ⟨hz, _, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms0) rfl rfl hpm
    (by
      show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next0 2)))] = _
      rw [tLastField_fsTranscriptA_S fFS next0 1]; rfl)
  have hs' := hs.observe fFS M.toFieldModel (observeNat 0)
  have htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof0.active proof0.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) := by
    cases multiArity with
    | false =>
      exact (unprune_checkPinned M sys hfixed fFS proof0 m0 pm [observeNat 0] (a.pinned.getD 0 #[])
        hshape0 hpinsP _ _ _ _ _ hz hγ hs' hcheck0).1
    | true =>
      exact (unprune_checkPinnedMulti M sys (hcap rfl) hfixed fFS proof0 m0 pm [observeNat 0]
        (a.pinned.getD 0 #[]) hshape0 hpinsP _ _ _ _ _ hz hγ hs' hcheck0).1
  have htake : ∃ rest, a.batch.proofs.toList.take B.shards = proof0 :: rest := by
    cases hl : a.batch.proofs.toList.take B.shards with
    | nil =>
      have hlen := congrArg List.length hl
      simp only [List.length_take, Array.length_toList, List.length_nil] at hlen
      omega
    | cons p rest =>
      have hget : (a.batch.proofs.toList.take B.shards)[0]? = some p := by simp [hl]
      rw [List.getElem?_take_of_lt h0B, Array.getElem?_toList, hp0, Option.some.injEq] at hget
      exact ⟨rest, by rw [hget]⟩
  obtain ⟨rest, htake⟩ := htake
  unfold batchComp at hdom
  rw [htake] at hdom
  simp only [shardsCompPinnedSponge, compInDomain_bind] at hdom
  have hdom_sh : CompInDomain encQuery
      (shardCompPinnedSponge s₀ M sys B multiArity proof0 m0 pm [observeNat 0]
        (a.pinned.getD 0 #[])) f := hdom.1
  have hdom_d1 : CompInDomain encQuery
      (deriveSpongeA s₀ next0 (pinnedSpongeDigCap B) 1) f := by
    cases multiArity with
    | false =>
      change CompInDomain encQuery
        (shardCompPinnedBinSponge s₀ M sys B proof0 m0 pm [observeNat 0] (a.pinned.getD 0 #[])) f
        at hdom_sh
      rw [shardCompPinnedBinSponge, dite_eq_left htwo] at hdom_sh
      dsimp only at hdom_sh
      rw [compInDomain_bind] at hdom_sh
      exact compInDomain_deriveSpongeA_one (by omega) hdom_sh.1
    | true =>
      change CompInDomain encQuery
        (shardCompPinnedMultiSponge s₀ M sys B proof0 m0 pm [observeNat 0] (a.pinned.getD 0 #[])) f
        at hdom_sh
      rw [shardCompPinnedMultiSponge, dite_eq_left (hcap rfl), dite_eq_left htwo] at hdom_sh
      dsimp only at hdom_sh
      rw [compInDomain_bind] at hdom_sh
      exact compInDomain_deriveSpongeA_one (by omega) hdom_sh.1
  have hm0_le : (digestsIn (next0 0 .nil)).length ≤ pinnedSpongeDigCap B 0 := by
    have : next0 0 .nil = m0 := rfl
    rw [this]
    simpa [pinnedSpongeDigCap, starkSpongeDigCap] using
      digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  simp only [deriveSpongeA, OracleComp.bind, ite_eq_left hm0_le, compInDomain_bind] at hdom_d1
  have hsteps := hdom_d1.1
  cases hsp : splitToSponge (next0 0 .nil) with
  | nil => exact absurd hsp (splitToSponge_ne_nil _)
  | cons st rest_sp =>
    rw [hsp] at hsteps
    exact ⟨.chal 0 s₀ st, hsteps.1⟩

/-- **Unconditional Standard-QRO Soundness for CertiFRI's Concrete Executable Pinned STARK Verifier
(`stdQro_verifyBatchPinned_uncond_of_pinPcsStep`)** — ZERO assumed `hAcc`!

For any `Q`-query quantum adversary `advU` interacting with a uniform classical random oracle
`H : X → Y` via any reversible permutation oracle `permOracleV opY` (including `xorOracleV`),
the average probability over uniform `H : X → Y` that `advU` outputs a covered attempt `a`
satisfying `P_att a` and `FalseStmt a` (e.g. `¬ BatchHasWitness M sys a`) whose verifier queries
lie in `encQuery`'s domain and which is **accepted by CertiFRI's concrete executable verifier**
`batchPinnedPrunedSpongeAccepts` against `bridge.oracleOf encQuery H` is at most
`32 * (Q + Nv)^2 * εmax + 96 * (Q + Nv)^3 / |D_dig| + 2 * Nv / |Y|`,
for any verifier query budget `Nv ≥ B.shards * shardQueriesPinnedSponge sys B twoAdicity`. -/
theorem stdQro_verifyBatchPinned_uncond_of_pinPcsStep
    [Fintype K] [Fintype D_dig] [Nonempty D_dig]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF D_dig K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : D_dig),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card D_dig : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF D_dig) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF D_dig → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF D_dig)
    (FalseStmt : PAttemptPruned F EF D_dig → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF D_dig K fslots slots width))
      (f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) +
        2 * (Nv : ℝ) / (Fintype.card Y : ℝ) := by
  have : Nonempty X := nonempty_of_isUnitState_prod hψ0
  let x0 : X := Classical.arbitrary X
  let comp : (X × (Y × W_aux)) → OracleComp (fun _ : X => Y) Bool := fun a =>
    bridge.compileComp encQuery (batchComp s₀ M sys B multiArity (attempt a))
  let P_std : (X × (Y × W_aux)) → (X → Y) → Prop := fun a H =>
    batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
      true ∧
    BatchCoveredPinned sys B (attempt a) ∧
    P_att (attempt a) ∧
    CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
      (bridge.oracleOf encQuery H) ∧
    FalseStmt (attempt a)
  let E : VerState X Y W_aux Nv → Prop := fun s =>
    let a := attempt (verSavedAdv s)
    BatchCoveredPinned sys B a ∧ P_att a ∧ FalseStmt a ∧
    ∃ H : X → Y,
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) a = true ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity a) (bridge.oracleOf encQuery H) ∧
      (∀ (k : Fin Nv) (x : X), verTrX s k = some x → H x = verTrY s k) ∧
      (∀ k : Fin Nv, verTrX s k =
        nextQueryAt (trYFun y0 (verTrY s)) k.val (comp (verSavedAdv s)))
  let _ : DecidablePred E := Classical.decPred E
  let _ : DecidablePred (DbHasSpongeBad bridge s₀
    (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
    (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))) := Classical.decPred _
  have hPE : ∀ a H, P_std a H →
      E (verFullPerm comp opY x0 y0 Nv H (a.1, (a.2.1, (a.2.2, verRegInit x0 y0 Nv)))) := by
    intro a H ⟨hacc, hcov, hPatt, hdom, hfls⟩
    obtain ⟨hSaved, hTrX, hTrY⟩ := verFullPerm_spec comp opY x0 y0 hopY Nv H a
    dsimp only [E]
    rw [hSaved]
    refine ⟨hcov, hPatt, hfls, H, hacc, hdom, ?_, hTrX⟩
    intro k x htx
    have hk := hTrY k
    rw [htx, Option.getD_some] at hk
    exact hk.symm
  have hrec := stdQro_classicalVerifier_recording_bound comp opY x0 y0 hopY hAdvU hψ0 Q Nv P_std E hPE
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have himp : ∀ s : COState (VerState X Y W_aux Nv) X Y,
      (E s.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k)) →
      DbHasSpongeBad bridge s₀
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2 := by
    intro s ⟨hE, hRec⟩
    obtain ⟨hcov, hPatt, hfls, H, haccH, hdomH, hTrH, hTrNext⟩ := hE
    let a := attempt (verSavedAdv s.1)
    have hqb : (comp (verSavedAdv s.1)).QueryBound Nv :=
      (queryBound_compileComp bridge encQuery
        (queryBound_batchComp s₀ M sys B multiArity a)).mono hNv
    have hStep : ∀ k < Nv, ∀ x,
        nextQueryAt (trYFun y0 (verTrY s.1)) k (comp (verSavedAdv s.1)) = some x →
        trYFun y0 (verTrY s.1) k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace hqb H (trYFun y0 (verTrY s.1)) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → s.2 x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : verTrX s.1 ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : verTrY s.1 ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery hEnc hObsSome houtX hXH hXD hdomH
    let f_D : ∀ q, STAnsSponge F EF D_dig K fslots slots width q :=
      fun q => ((bridge.dbLog s.2).dlookup q).getD (bridge.oracleOf encQuery H q)
    have hfD : ∀ q v, (bridge.dbLog s.2).dlookup q = some v → f_D q = v := by
      intro q v hqv; simp [f_D, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v :=
      fun q v hqv => hfD q v (hlD q v hqv)
    have haccD : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f_D a = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ M sys B multiArity hcap hfixed hmainW
        hout_ver hlH hlfD hcov haccH
    have houtD : Outcome (batchComp s₀ M sys B multiArity a)
        (bridge.dbLog s.2) ((comp (verSavedAdv s.1)).run H) (bridge.dbLog s.2) :=
      outcome_of_dlookup_subset hout_ver hlD
    have hforge : ForgePinnedWith bridge s₀ M sys θ B multiArity P_att
        (fun st : VerState X Y W_aux Nv => attempt (verSavedAdv st)) s :=
      ⟨⟨f_D, hfD, haccD, hcov, ⟨bridge.dbLog s.2, _, houtD⟩, hFalse _ _ _ hfls⟩, hPatt⟩
    exact forgePinnedWith_implies_flip_or_collision bridge s₀ M sys θ B multiArity hcap
      V Pd hP P_att hdecV hshardV hplain h2 hfixed hheightOk hmainW hθρ hθ1
      (fun st : VerState X Y W_aux Nv => attempt (verSavedAdv st)) s hforge
  have hmono := measProb_mono himp
    (liftAdv (verFinalOfComp x0 Nv)
      (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv)))
  have hdb_eq := measProb_db_liftAdv (isUnitary_verFinalOfComp (Y := Y) (W_aux := W_aux) x0 Nv)
    (DbHasSpongeBad bridge s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)))
    (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))
  have hrbr : RbrSound (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedPinnedL M sys V θ B Pd))
      (fun _ => εmax) :=
    rbrSound_collapseDoomed h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
          (hε msgs.length))
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
  have hbad := compressed_oracle_sponge_bad_bound bridge hObs hExtract (s₀ := s₀) hrbr
    (fun _ _ => le_rfl) h0 (isUnitary_permOracleV opY)
    (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (fun _ => rfl) (Q + Nv)
  have hco_le : measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
        E s.1 ∧ ∀ (k : Fin Nv) (x : X), verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k))
      (liftAdv (verFinalOfComp x0 Nv)
        (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))) ≤
      32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (Fintype.card D_dig : ℝ) := by
    calc _ ≤ measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
              DbHasSpongeBad bridge s₀
                (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
                (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2)
            (liftAdv (verFinalOfComp x0 Nv)
              (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv))) := hmono
      _ = measProb (fun s : COState (VerState X Y W_aux Nv) X Y =>
              DbHasSpongeBad bridge s₀
                (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
                (collapseDoomed (sdoomedPinnedL M sys V θ B Pd)) s.2)
            (runAlg (verCOAlg comp opY x0 y0 hAdvU hψ0 Q Nv) (Q + Nv)) := hdb_eq
      _ ≤ _ := hbad
  exact hrec.trans (add_le_add hco_le le_rfl)

set_option maxRecDepth 4000 in
/-- Absorption of Zhandry's `2 * Nv / |Y|` recording error alongside the `C₁ = 32, C₂ = 96`
compressed-oracle bound over 32-byte `Digest` (`|Y| ≥ 2 ^ 256`, `εmax ≤ (3 / 4) / 2 ^ 133`,
`Q + Nv ≤ 2 ^ 64`) into `(7 / 8) * ((Q + Nv) / 2 ^ 64) ^ 2`. -/
private theorem v6_qrom_q1_bound_with_recording {εmax : ℝ} {Q Nv : ℕ} {cardY : ℝ}
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (hQ : Q + Nv ≤ 2 ^ 64)
    (hY : (2 : ℝ) ^ 256 ≤ cardY) :
    32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
      96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
      2 * (Nv : ℝ) / cardY ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) / 2 ^ 64) ^ 2) := by
  set N : ℝ := (Q + Nv : ℝ)
  have hN_cast : ((Q + Nv : ℕ) : ℝ) = N := Nat.cast_add Q Nv
  have hN_nn : 0 ≤ N := by positivity
  have hN_le : N ≤ (2 : ℝ) ^ 64 := by
    rw [← hN_cast]; exact_mod_cast hQ
  have hterm1 : 32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax ≤ (3 / 4 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
    rw [hN_cast]
    calc 32 * N ^ 2 * εmax ≤ 32 * N ^ 2 * ((3 / 4 : ℝ) / 2 ^ 133) :=
          mul_le_mul_of_nonneg_left hε_v6 (by positivity)
      _ = (3 / 4 : ℝ) * ((N / 2 ^ 64) ^ 2) := by ring
  have hterm2 : 96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
    rw [hN_cast]
    have hN3 : N ^ 3 ≤ (2 : ℝ) ^ 64 * N ^ 2 := by
      calc N ^ 3 = N * N ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ 64 * N ^ 2 := mul_le_mul_of_nonneg_right hN_le (sq_nonneg N)
    calc 96 * N ^ 3 / (2 : ℝ) ^ 256
        ≤ 96 * ((2 : ℝ) ^ 64 * N ^ 2) / (2 : ℝ) ^ 256 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 (by norm_num)) (by positivity)
      _ = (96 / (2 : ℝ) ^ 64) * ((N / 2 ^ 64) ^ 2) := by ring
      _ ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hterm3 : 2 * (Nv : ℝ) / cardY ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) := by
    rcases Nat.eq_zero_or_pos Nv with rfl | hNv_pos
    · simp only [Nat.cast_zero, mul_zero, zero_div]
      positivity
    · have h1_le_Nv : (1 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hNv_pos
      have hNv_le_N : (Nv : ℝ) ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) Q]
      have hNv_le_sq : (Nv : ℝ) ≤ N ^ 2 := by nlinarith
      have hY_pos : (0 : ℝ) < cardY := lt_of_lt_of_le (by positivity) hY
      calc 2 * (Nv : ℝ) / cardY
          ≤ 2 * (Nv : ℝ) / (2 : ℝ) ^ 256 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hY
        _ ≤ 2 * N ^ 2 / (2 : ℝ) ^ 256 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNv_le_sq (by norm_num))
              (by positivity)
        _ = (2 / (2 : ℝ) ^ 128) * ((N / 2 ^ 64) ^ 2) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N / 2 ^ 64) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

/-- **Unconditional 64-Bit Standard-QRO Soundness over 32-Byte `Cryptix.CertiFRI.P3.Digest`
(`(7 / 8) * ((Q + Nv) / 2 ^ 64) ^ 2`)** — core bound implying `≤ ((Q + Nv) / 2 ^ 64) ^ 2`,
`< 1`, and `≤ 1 / 2 ^ (2 * s)`. Zero assumed `hAcc` and arbitrary `sys.maxLogDegree`. -/
private theorem stdQro64_verifyBatchPinned_digest32_uncond_core [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) / 2 ^ 64) ^ 2) := by
  by_cases hx : ∃ x : X, (bridge.decQuery x).isSome
  · have hcardD : (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ) = (2 : ℝ) ^ 256 := by
      rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
    have hY : (2 : ℝ) ^ 256 ≤ (Fintype.card Y : ℝ) := by
      rw [← hcardD]
      exact card_digest_le_card_of_obs bridge hObs hObsSome hx
    have hmain := stdQro_verifyBatchPinned_uncond_of_pinPcsStep bridge encQuery hEnc hObs hObsSome
      hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed
      hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 opY y0 hopY hAdvU hψ0 Q Nv hNv attempt
      FalseStmt hFalse
    rw [hcardD] at hmain
    exact hmain.trans (v6_qrom_q1_bound_with_recording hε_v6 hQ hY)
  · have hzero : ∀ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) = 0 := by
      intro H
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬ (batchPinnedPrunedSpongeAccepts s₀ M sys multiArity
            (bridge.oracleOf encQuery H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a)) := by
        rintro ⟨hacc, hcov, _, hdom, _⟩
        obtain ⟨q, hq⟩ := exists_encQuery_some_of_accepts_compInDomain encQuery s₀ M sys B
          multiArity hcap hfixed hmainW hacc hcov hdom
        obtain ⟨x, hqx⟩ := Option.isSome_iff_exists.mp hq
        exact hx ⟨x, by simp [hEnc q x hqx]⟩
      simp [proj, hnot]
    simp only [hzero, Finset.sum_const_zero, mul_zero]
    positivity

/-- **Unconditional 64-Bit Standard-QRO Soundness over 32-Byte `Cryptix.CertiFRI.P3.Digest`**:
`≤ ((Q + Nv) / 2 ^ 64) ^ 2` for all `Q + Nv ≤ 2 ^ 64`, with ZERO assumed `hAcc` and arbitrary
`sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  have h := stdQro64_verifyBatchPinned_digest32_uncond_core bridge encQuery hEnc hObs hObsSome
    hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed
    hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 hε_v6 opY y0 hopY hAdvU hψ0 hQ hNv attempt
    FalseStmt hFalse
  nlinarith [sq_nonneg ((Q + Nv : ℝ) / 2 ^ 64)]

/-- **Unconditional Sub-Unit (`< 1`) 64-Bit Standard-QRO Soundness over 32-Byte `Digest`**
for all `Q + Nv ≤ 2 ^ 64`. Zero assumed `hAcc` and arbitrary `sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_sub_one [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) < 1 := by
  have h := stdQro64_verifyBatchPinned_digest32_uncond_core bridge encQuery hEnc hObs hObsSome
    hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW hfixed
    hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 hε_v6 opY y0 hopY hAdvU hψ0 hQ hNv attempt
    FalseStmt hFalse
  have hle1 : (Q + Nv : ℝ) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ((Q + Nv : ℕ) : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast hQ
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using this
  have hnn : 0 ≤ (Q + Nv : ℝ) / 2 ^ 64 := by positivity
  have hsq : ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 ≤ 1 := by nlinarith
  linarith

/-- **Unconditional Quadratic Advantage Decay (`≤ 1 / 2 ^ (2 * s)`) 64-Bit Standard-QRO Soundness
over 32-Byte `Digest`** for any `s ≤ 64` and `Q + Nv ≤ 2 ^ (64 - s)`.
Zero assumed `hAcc` and arbitrary `sys.maxLogDegree`. -/
theorem stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep_decay [Fintype K]
    {W_aux X Y : Type} [Fintype W_aux] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y]
    (bridge : SpongeDbBridge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width X Y)
    (encQuery : SpongeQuery (SpongeStarkMsg F EF Cryptix.CertiFRI.P3.Digest) Cryptix.CertiFRI.P3.Digest
      (HashQuery K Cryptix.CertiFRI.P3.Digest) → Option X)
    (hEnc : ∀ q x, encQuery q = some x → bridge.decQuery x = some q)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest),
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => bridge.obs x y = some z)
        (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest : ℝ)))
    (hObsSome : ∀ x y, (bridge.decQuery x).isSome → (bridge.obs x y).isSome)
    (hExtract : ∀ (p : UTensorAns K fslots slots width → Prop) (e : ℝ),
      Cryptix.CertiFRI.Oracle.FractionLE p e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Cryptix.CertiFRI.P3.Digest) (M : StarkModel F EF K) (sys : System F Cryptix.CertiFRI.P3.Digest)
    (θ : ℝ) (B : Bounds) (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant F EF Cryptix.CertiFRI.P3.Digest) (Pd : PinPcsState M sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL M sys V θ B Pd msgs chals →
      sdoomedPinnedL M sys V θ B (pinPcs multiArity M sys θ) msgs chals)
    (P_att : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : EF) (i : ℕ)
      (proof : Proof F EF Cryptix.CertiFRI.P3.Digest (PrunedPaths Cryptix.CertiFRI.P3.Digest)
        (PrunedPaths Cryptix.CertiFRI.P3.Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hε_v6 : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (opY : Y → Equiv.Perm Y) (y0 : Y) (hopY : ∀ u, opY u y0 = u)
    {advU : ℕ → QState (X × (Y × W_aux)) → QState (X × (Y × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (X × (Y × W_aux))} (hψ0 : IsUnitState ψ0)
    {s Q Nv : ℕ} (hs : s ≤ 64) (hQ : Q + Nv ≤ 2 ^ (64 - s))
    (hNv : B.shards * shardQueriesPinnedSponge sys B (TwoAdicOps.twoAdicity (F := F)) ≤ Nv)
    (attempt : X × (Y × W_aux) → PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest)
    (FalseStmt : PAttemptPruned F EF Cryptix.CertiFRI.P3.Digest → Prop)
    (hFalse : ∀ (l : Log (STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width))
      (f : ∀ x, STAnsSponge F EF Cryptix.CertiFRI.P3.Digest K fslots slots width x) a,
      FalseStmt a → BatchViolatesPinnedJ s₀ M sys θ l f a)
    [∀ H, DecidablePred (fun a : X × (Y × W_aux) =>
      batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H) (attempt a) =
        true ∧
      BatchCoveredPinned sys B (attempt a) ∧
      P_att (attempt a) ∧
      CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
        (bridge.oracleOf encQuery H) ∧
      FalseStmt (attempt a))] :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y,
        measProb (fun a : X × (Y × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ M sys multiArity (bridge.oracleOf encQuery H)
            (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain encQuery (batchComp s₀ M sys B multiArity (attempt a))
            (bridge.oracleOf encQuery H) ∧
          FalseStmt (attempt a))
        (runWithOracle H advU (permOracleV opY) ψ0 Q) ≤
      1 / (2 : ℝ) ^ (2 * s) := by
  have hQ64 : Q + Nv ≤ 2 ^ 64 := hQ.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le 64 s))
  have h := stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep bridge encQuery hEnc hObs
    hObsSome hExtract s₀ M sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain h2 hmainW
    hfixed hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0 hε_v6 opY y0 hopY hAdvU hψ0 hQ64
    hNv attempt FalseStmt hFalse
  refine h.trans ?_
  have hdiv : (Q + Nv : ℝ) / 2 ^ 64 ≤ 1 / (2 : ℝ) ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s = (2 : ℝ) ^ 64 := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have hQr : (Q + Nv : ℝ) ≤ (2 : ℝ) ^ (64 - s) := by
      have : ((Q + Nv : ℕ) : ℝ) ≤ ((2 ^ (64 - s) : ℕ) : ℝ) := by exact_mod_cast hQ
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using this
    calc (Q + Nv : ℝ) * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (64 - s) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hQr (by positivity)
      _ = (2 : ℝ) ^ 64 := hpow
  have hsq : ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  refine hsq.trans_eq ?_
  rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]

end UncondStdQroTheorems

end UnconditionalStdQro

end Cryptix.CertiFRI.Qrom
