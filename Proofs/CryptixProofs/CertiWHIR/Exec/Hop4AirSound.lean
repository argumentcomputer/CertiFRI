import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.Framing
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.Algebra
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.CoreChipBase
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.CoreChipCpu
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.CoreChipMain
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.HoareGadgets
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.WhirVerMath
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.WhirVerMerkleCh
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.WhirVerMain
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.ZkMask

/-!
# Soundness & Refinement Proofs for `Cryptix.CertiWHIR.Hop4Air` (`CoreChipAir` v2 & `WhirVerAir`, `WHIR-in-WHIR`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 soundness proofs for the
`Ix 0.6.0` Option D2 (`WHIR-in-WHIR`) bound `Hop 4` verifier (`whir-d2-interface-spec.md` §1–§8).

### A. Unconditionally Proved Components
1. **Exact Framing, `WhirEnvelopeHeaderV2`, Production Geometry, `root_0`-First, & Public-Statement Binding:**
   - `decodeWhirEnvelopeV2_sound`, `decodeWhirEnvelopeV2_rejects_v1_stub`,
     `decodeWhirEnvelopeV2_rejects_oversized` (`< 560_000` ZK),
     `decodeWhirEnvelopeV2_rejects_oversized_transparent` (`< 512_000` Trans),
     `decodeWhirEnvelopeV2_rejects_reserved_flags`, plus exact Option A (`m_4 = 23`) / `Hop 4a` (`m = 24`)
     production geometry enforcement (`enforceProdGeometry = true`).
   - `unpackAirEnvelope_sound`, `digest64PubIoTuples_toModel_injective`,
     `verifyBoundHop4{Transparent,Zk}For{Prog,WhirVer}With_binds_root0_and_whir`,
     `verifyBoundHop4EnvelopeForWhirVerWith_sound`, `hop4ZkMaskLayout_{22,23}_totalSlots`,
     `hop4ProdParams_zk_layouts_valid`, and kernel-checked Option A `m_4 = 23` `WhirMCA.FullQrom259OK` certs.
2. **Explicitly Quantified Sumcheck, `4`-Ary GKR, Schwartz-Zippel, & ZOOK `ExtraMaskOpening` Semantics (`Fp5Model`):**
   - `hop4_gkr_layer_rbr_sound`, `hop4_outer_air_rbr_sound`, `hop4_shift_batch_rbr_sound`,
     `foldResiduals_schwartz_zippel`, `hop4_gkr_pub_rat_sound`,
     `hop4_pub_io_balance_implies_exact_digests` (`0..11` direct),
     `hop4_bridged_pub_io_balance_implies_exact_digests` (`0..15` bridged `Hop 4b`).
   - `evalMsbSparseWeight_eq_msb_mle`, `verifyWhirZkWithWeightWith_binds_extraMask`,
     `extraMask_betaMask_schwartz_zippel`, `extraMask_zookRho_schwartz_zippel`,
     `zookMaskHypercubeSum_eq_bool_sum`, `addZookSumWeights_inner`, `addZookEvalWeights_inner`,
     `addGkrSpillWeights_inner`, `buildHop4ZkMaskBatch_inner`, and `buildHop4ZkMaskBatch_eta_schwartz_zippel`.
3. **Row-Level Algebraic Soundness & Acyclic DAG-Flow Simulation (`CoreChipAir` v2 & `WhirVerAir` §8):**
   - General acyclic DAG flow extraction (`dag_flow_extract_path`, `dag_flow_covers_range`,
     `mem_chain_step_sound`), unconditional `d_pub` isolation (`dPub_never_touches_statement_io`
     for all `stmtIdx < 16` via `romIoBaseFixed = 0x10000`), `DomH0Lut(32)` soundness
     (`domH0LutTuple_valid_for_all_32`), and P0-1/P0-2 algebraic guard theorems.
   - Exact per-row algebraic soundness of EVERY `CoreChipAir` v2 chip (`sRom`, `sMem`, `dPack`,
     `dChain`, `sCpuAlu`, `sCpuMemExt`, `sCpuIo`) and EVERY `WhirVerAir` §8 chip (`whirVerSubSelector`,
     `ext5DagResiduals`, `sDagAuth`, `whirVerDMerkle`, `fsmMathA`, `fsmMathB`, `fsmMerkle`, `fsmCh`),
     culminating in `microVm_air_sound` and `whirVerAir_sound` (extracting concrete accepting
     `runMicroVm` / `runWhirVerFsm` runs from any satisfying `CoreChipAirV2Trace` / `WhirVerAirTrace`).
4. **Generic Micro-VM Hoare-Logic Gadget Library (`ExecLeads`, `CodeAt`, `asm*`):**
   - Compositional forward-execution lemmas for `runMicroVmFuel` (`execLeads_trans`, `failTrap_never_accepts`,
     and `asm*` read/split/hash/check gadgets).

### B. Explicit Proof Boundaries (Not Yet End-to-End Mechanized)
- **Verifier → Trace Extraction:** `verifyBoundHop4*` acceptance unfolds to `verifyAirSection* = some outer`
  plus `verifyTransparentMultiWith` / `verifyWhirZkWithWeightWith`; extracting a concrete
  `WhirVerAirTrace` / `CoreChipAirV2Trace` (including `Model.Balanced`, `mem_consistent`,
  `WhirVerChRpc`, and ROM/DAG collision-resistance binding) from an accepting WHIR + GKR + sumcheck
  verifier transcript is an explicit soundness boundary.
- **Compiled Guest Schedule Refinement:** The compositional capstone theorems
  (`hop4_air_implies_verifyBoundHop3Transparent`, `hop4_air_implies_verifyTransparentMulti`,
  `hop4_bridge_zk_implies_verifyTransparentMulti`, `hop4_core_air_implies_verifyTransparentMulti`)
  explicitly parameterize over `hScheduleSound` / `h4bSound` / `h4aSound` / `hProgSound`
  asserting that the compiled production `WhirVerConfig` schedule (or Micro-VM ROM) accepts only
  valid inner `Hop 3` / `Hop 4a` envelopes.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 6. Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.decodeWhirEnvelopeV2_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decodeWhirEnvelopeV2_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.verifyBoundHop4EnvelopeForWhirVerWith_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop4EnvelopeForWhirVerWith_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_pub_io_balance_implies_exact_digests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_pub_io_balance_implies_exact_digests

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.microVm_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms microVm_air_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.whirVerSubSelector_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVerSubSelector_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.ext5DagResiduals_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ext5DagResiduals_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.sDagAuth_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sDagAuth_row_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.whirVerAir_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms whirVerAir_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_air_implies_verifyBoundHop3Transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_air_implies_verifyBoundHop3Transparent

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_air_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_air_implies_verifyTransparentMulti

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_bridged_pub_io_balance_implies_exact_digests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_bridged_pub_io_balance_implies_exact_digests

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.evalMsbSparseWeight_eq_msb_mle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalMsbSparseWeight_eq_msb_mle

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.verifyWhirZkWithWeightWith_binds_extraMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyWhirZkWithWeightWith_binds_extraMask

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.extraMask_betaMask_schwartz_zippel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extraMask_betaMask_schwartz_zippel

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.zookMaskHypercubeSum_eq_bool_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zookMaskHypercubeSum_eq_bool_sum

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.buildHop4ZkMaskBatch_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms buildHop4ZkMaskBatch_inner

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.buildHop4ZkMaskBatch_eta_schwartz_zippel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms buildHop4ZkMaskBatch_eta_schwartz_zippel

/--
info: 'Cryptix.CertiWHIR.hop4V7JM23ZkCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4V7JM23ZkCert_ok

/--
info: 'Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4Cdhz25M23ZkCert_ok

/--
info: 'Cryptix.CertiWHIR.hop4V7JM23TransCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4V7JM23TransCert_ok

/--
info: 'Cryptix.CertiWHIR.hop4Cdhz25M23TransCert_ok' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.hop4Cdhz25M23TransCert_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4V7JM23ZkLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4V7JM23ZkLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4Cdhz25M23ZkLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4Cdhz25M23ZkLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4V7JM23TransLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4V7JM23TransLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4Cdhz25M23TransLadder_fullQrom259_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hop4Cdhz25M23TransLadder_fullQrom259_ok

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.p0_1_shiftInOfArray_requires_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p0_1_shiftInOfArray_requires_40

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.p0_2_whirVer_no_constExt5Lut_and_dagPush_pinned_to_p2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p0_2_whirVer_no_constExt5Lut_and_dagPush_pinned_to_p2

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.p1_2_verifyWhirZkWithWeight_extraMask_guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms p1_2_verifyWhirZkWithWeight_extraMask_guards

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.hop4_bridge_zk_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hop4_bridge_zk_implies_verifyTransparentMulti

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.verifyBoundHop4Envelope_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop4Envelope_sound

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.prodWhirVerConfigFor_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodWhirVerConfigFor_valid

/--
info: 'Cryptix.CertiWHIR.Exec.Hop4AirSound.pinned_section_8_7_digests_match_hex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pinned_section_8_7_digests_match_hex

end Cryptix.CertiWHIR.Exec.Hop4AirSound
