import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHeadlinePer
import Cryptix.CertiFRI.P3.ZkSizeChecksPer

/-!
# Soundness of the runnable size conditions, per-circuit widths

The opened values of zeros `zeroRef` of the key's per-circuit layout (`keyClPer`, `keyPre`) have
the row sizes `zeroSizesPer` of the executable model, when `P + 1` is the number of active
circuits (`sizes_zeroRef`). The claim shape and the claimed values of the claims at the reference
run depend on the opened values only through these sizes, so the claim shape of `zeroRef` is the
executable `shapePer` (`shapeOf_eq`), and its claimed values are empty exactly when those of
`modelClaimsPer` are.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.P3.ZkConcreteChecks Cryptix.CertiFRI.P3.ZkShapeOracle Cryptix.CertiFRI.P3.ZkSizeChecks
open Cryptix.CertiFRI.Merkle (dimsOf)

theorem sizes_zerosOf (sz : List (List ℕ)) :
    (zerosOf sz).map (·.map Array.size) = (sz.map List.toArray).toArray := by
  simp [zerosOf, Function.comp_def]

theorem ofFn_eq_range {α : Type} {n : ℕ} (f : ℕ → α) :
    Array.ofFn (n := n) (fun c => f c.val) = ((List.range n).map f).toArray := by
  apply Array.ext'
  simp only [Array.toList_ofFn, List.ofFn_eq_map]
  exact List.ext_getElem (by simp) fun i _ _ => by simp

variable (pk : ProvingKey) (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (Sn : ℕ → ℕ)
  {P WR : ℕ}

/-- The model shard proof of the per-circuit zeros of the key. -/
abbrev mShard : Wire.ZkShardProof :=
  modelShardPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn WR

/-- The shard proof of `zeroRef` at the reference run. -/
noncomputable abbrev zShard : Wire.ZkShardProof :=
  shardWith pk.pub refRun (zeroRef (S := fun c => Sn c.val) (P := P) (WR := WR) (keyClPer pk)
    (keyPre pk fv)) emptyFri

theorem map_finRange_eq {α : Type} {n : ℕ} (f : ℕ → α) (g : Fin n → α)
    (h : ∀ c : Fin n, g c = f c.val) : (List.finRange n).map g = (List.range n).map f :=
  List.ext_getElem (by simp) fun i _ _ => by simp [h]

theorem sizes_stage1 :
    (zShard pk fv Sn (P := P) (WR := WR)).stage1Opened.map (·.map Array.size) =
      (mShard pk Sn (WR := WR)).stage1Opened.map (·.map Array.size) := by
  simp only [zShard, mShard, shardWith, modelShardPer, zeroRef, zeroOpened, sizes_zerosOf]
  apply Array.ext'
  simp [zeroSizesPer, zeroRow, length_keyClPer_main, List.ofFn_eq_map]
  exact map_finRange_eq _ _ fun c => by simp; rfl

theorem sizes_stage2 (hP : P + 1 = nOf pk) :
    (zShard pk fv Sn (P := P) (WR := WR)).stage2Opened.map (·.map Array.size) =
      (mShard pk Sn (WR := WR)).stage2Opened.map (·.map Array.size) := by
  simp only [zShard, mShard, shardWith, modelShardPer, zeroRef, zeroOpened, sizes_zerosOf]
  apply Array.ext'
  simp [zeroSizesPer, zeroRow, length_keyClPer_stage2, List.ofFn_eq_map]
  congr 1
  · exact map_finRange_eq _ _ fun c => by simp; rfl
  · have hP2 : P + 1 = nAct pk.pub.active := hP
    have hP' : P = nAct pk.pub.active - 1 := by omega
    by_cases h : 1 < nAct pk.pub.active
    · simp only [show 1 < nOf pk from h, h, ↓reduceIte, hP']
      simp
    · simp only [show ¬ 1 < nOf pk from h, h, ↓reduceIte]
      simp

theorem sizes_quotient :
    (zShard pk fv Sn (P := P) (WR := WR)).quotientOpened.map (·.map Array.size) =
      (mShard pk Sn (WR := WR)).quotientOpened.map (·.map Array.size) := by
  simp only [zShard, mShard, shardWith, modelShardPer, zeroRef, zeroOpened, sizes_zerosOf]
  apply Array.ext'
  simp [zeroSizesPer, zeroRow, List.ofFn_eq_map]
  exact map_finRange_eq _ _ fun c => by simp

theorem sizes_pre :
    (zShard pk fv Sn (P := P) (WR := WR)).preprocessedOpened.map (·.map Array.size) =
      (mShard pk Sn (WR := WR)).preprocessedOpened.map (·.map Array.size) := by
  simp only [zShard, mShard, shardWith, modelShardPer, zeroRef, zeroOpened, sizes_zerosOf]
  apply Array.ext'
  simp [zeroSizesPer, keyPre, preSizes]
  rw [show WholeProof.preSlots pk = ZkShapeOracle.preSlots pk.pub.sys from rfl]
  refine List.map_congr_left fun ci _ => ?_
  by_cases h : (activeIndices pk.pub.active).idxOf ci < nOf pk ∧
      pk.pub.active.getD ci false = true
  · have h' : (activeIndices pk.pub.active).idxOf ci < nAct pk.pub.active ∧
        pk.pub.active[ci]?.getD false = true := by simpa [nAct] using h
    simp only [Function.comp, preRows, h, h', and_self, ↓reduceDIte, ↓reduceIte]
    simp
  · have h' : ¬ ((activeIndices pk.pub.active).idxOf ci < nAct pk.pub.active ∧
        pk.pub.active[ci]?.getD false = true) := by simpa [nAct] using h
    simp only [Function.comp, preRows, h, h', ↓reduceDIte, ↓reduceIte]
    simp

/-- **The claim shape of the per-circuit zeros of the key is the executable `shapePer`.** -/
theorem shapeOf_eq (hP : P + 1 = nOf pk) :
    shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv) =
      shapePer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn WR :=
  WholeProof.claimShape_openingClaimsZk pk.pub.sys (zShard pk fv Sn (P := P) (WR := WR))
    (mShard pk Sn (WR := WR)) _ _ rfl rfl (sizes_stage1 pk fv Sn) (sizes_stage2 pk fv Sn hP)
    (sizes_quotient pk fv Sn) (sizes_pre pk fv Sn)

/-- The claims of the per-circuit zeros have a claimed value when the executable claims do. -/
theorem claimValues_ne_nil (hP : P + 1 = nOf pk)
    (h : (claimValues (modelClaimsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn WR)).isEmpty
      = false) :
    (claimValues (claimsOfRun pk.pub refRun
      (zeroRef (S := fun c => Sn c.val) (P := P) (WR := WR) (keyClPer pk) (keyPre pk fv)))).toList
        ≠ [] := by
  intro he
  have h0 := (WholeProof.claimValues_nil_iff (WholeProof.claimValSizes_openingClaimsZk pk.pub.sys
    (zShard pk fv Sn (P := P) (WR := WR)) (mShard pk Sn (WR := WR)) _ GoldilocksExt3.zero rfl rfl
    (sizes_stage1 pk fv Sn) (sizes_stage2 pk fv Sn hP) (sizes_quotient pk fv Sn)
    (sizes_pre pk fv Sn))).mp he
  have h1 : (claimValues (modelClaimsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn
      WR)).size = 0 := by
    rw [← Array.length_toList]
    exact List.length_eq_zero_iff.mpr h0
  exact absurd (Array.size_eq_zero_iff.mp h1) (by simpa using h)

theorem c1Of_eq (hP : P + 1 = nOf pk) :
    c1Of (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv) =
      c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn WR := by
  show tensorNumChallenges (maxWidth (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk
    (keyClPer pk) (keyPre pk fv))) = _
  rw [shapeOf_eq pk fv Sn hP]
  rfl

theorem kOpen_eq (hP : P + 1 = nOf pk) :
    tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv))) =
      kOpenPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn WR := by
  rw [shapeOf_eq pk fv Sn hP]
  rfl

/-- The tensor size of the per-circuit zeros of the key is the executable `tsPer`. -/
theorem tsOf_eq (hP : P + 1 = nOf pk) :
    tsOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv) =
      tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn WR := by
  show c1Of (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv) +
    tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv))) = _
  rw [c1Of_eq pk fv Sn hP, kOpen_eq pk fv Sn hP]
  rfl

/-- **The fixed tree fits the first domain** from `fixedHB` on its dimensions. -/
theorem fixedH_of_fixedHB
    (h : fixedHB pk.pub.sys pk.pub.active pk.pub.logDegrees (dimsOf pk.fixed).toList = true) :
    Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub :=
  of_decide_eq_true h

end Cryptix.CertiFRI.Zk.WholeProofPer
