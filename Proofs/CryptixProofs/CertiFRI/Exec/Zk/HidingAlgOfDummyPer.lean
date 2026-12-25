import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfDummy
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfObsPer

/-!
# The dummy algebraic part, per-circuit widths

`HidingAlgOfDummy.lean` for the per-circuit layout: the dummy has constant rows of zeros of the
layout's widths, no accumulators, opened values of zeros of the sizes of the layout's columns
(`zeroOpened`, circuit `c` with a quotient row of `3 · S c` zeros) and a final polynomial of `D`
zero coefficients. The conditions about the dummy alone reduce to the claims of the reference
zeros `zeroRef` at the reference run.

* `dimsLe_dummy`, `memoShape_dummy`: the dimension and shape bounds;
* `hshD_dummy`, `hround_dummy`, `hQc_dummy`, `hM_dummy`: the conditions on the dummy's claims,
  its first folding round and its STARK prefix.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}

section Def

/-- **The dummy's content**: constant rows of zeros, opened values of zeros of the layout's
sizes, `D` zero coefficients of the final polynomial. -/
def dummyVals (n : ℕ) (S : Fin n → ℕ) (P WR : ℕ) {w : Fin n → ℕ}
    (cl : (c : Fin n) → ColLayout (w c))
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : AlgValues where
  stage1 j _ := Array.replicate (W.stage1 j) default
  stage2 _ _ j _ := Array.replicate (W.stage2 j) default
  accs _ _ := #[]
  quotient _ _ _ j _ := Array.replicate (W.quotient j) default
  opened ch := zeroOpened n S P WR cl (pre ch)
  friRound _ _ _ i _ := zeroRow (W.round i)
  finalPoly _ _ _ := zeroRow D

/-- **The dummy algebraic part.** -/
def algDummy (pk : ProvingKey) (n : ℕ) (S : Fin n → ℕ) (P WR : ℕ) {w : Fin n → ℕ}
    (cl : (c : Fin n) → ColLayout (w c))
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : HidingAlg :=
  algOf pk.pub W (dummyVals n S P WR cl pre W D)

end Def

section Dummy

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (W : AlgWidths) (D : ℕ)

theorem sizes_dummy (hpre : PreFixed pre) (ch : StarkChal) :
    openedSizes ((dummyVals n S P WR cl pre W D).opened ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  openedSizes_zeroOpened cl pre hpre ch

/-- **`DimsLe` of the dummy.** -/
theorem dimsLe_dummy (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    DimsLe pk (algDummy pk n S P WR cl pre W D) (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  dimsLe_of_sizes pk W _ (sizes_dummy cl pre W D hpre) hfixed

/-- **`MemoShape` of the dummy**, with the salt table of the first domain. -/
theorem memoShape_dummy (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ []) :
    MemoShape pk (algDummy pk n S P WR cl pre W D)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  memoShape_of_sizes pk W _ (sizes_dummy cl pre W D hpre) h0 h1 h2 hfixed hsh

/-- The claim shape of the dummy at every drawn prefix is that of the reference zeros at the
reference run. -/
theorem claimShape_clOf_dummy (hpre : PreFixed pre) (x : PreZ) (z : Ext × ChallengerState) :
    claimShape (clOf pk (algDummy pk n S P WR cl pre W D) x z) =
      claimShape (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  claimShape_of_sizes pk (sizes_dummy cl pre W D hpre _) _ _

/-- **The condition `hshD` on the dummy's claims**, from the claims of the reference zeros at the
reference run. -/
theorem hshD_dummy (hpre : PreFixed pre) {C1 : ℕ}
    (h0 : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ≤ C1 ∧
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) = kOpen ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ []) :
    ∀ x z, 2 ≤ tensorNumChallenges (mwOf pk (algDummy pk n S P WR cl pre W D) x z) ∧
      tensorNumChallenges (mwOf pk (algDummy pk n S P WR cl pre W D) x z) ≤ C1 ∧
      tensorNumChallenges (moOf pk (algDummy pk n S P WR cl pre W D) x z) = kOpen ∧
      (claimValues (clOf pk (algDummy pk n S P WR cl pre W D) x z)).toList ≠ [] := by
  intro x z
  unfold mwOf moOf
  rw [claimShape_clOf_dummy pk cl pre W D hpre x z]
  exact ⟨h0.1, h0.2.1, h0.2.2.1, fun he =>
    h0.2.2.2 ((claimValues_of_sizes pk (sizes_dummy cl pre W D hpre _) _ refRun).mp he)⟩

/-- **The condition `hround`**: the dummy's claims fold in at least one round, when the key's
schedule has one. -/
theorem hround_dummy (h1 : 1 ≤ (pubSchedule pk.pub).length) :
    ∀ x z, 1 ≤ (scheduleOfShape pk.pub.sys.fri
      (claimShape (clOf pk (algDummy pk n S P WR cl pre W D) x z))).length := by
  intro x z
  unfold clOf
  rw [scheduleOfShape_claimsOfRun]
  exact h1

/-- **The condition `hQc`**: the commitment of the dummy's first folding round makes at most the
queries of a tree of the first domain. -/
theorem hQc_dummy :
    ∀ (salts : HidingSalts) x z (t : TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [(algDummy pk n S P WR cl pre W D).friRound
          (mkSR (algDummy pk n S P WR cl pre W D) x z).ch t #[] 0] (salts.fri 0)).QueryBound
        (treeQ (pubLogMaxHeight pk.pub)) := by
  intro salts x z t
  refine qb_saltedCommitO .v6ZkSingle saltedExt3EntriesBytes _ _ ?_
  rw [maxLogHeight_singleton]
  exact roundLogHeight_le pk.pub 0

/-- **The condition `hM`** on the dummy's STARK prefix, `Mz = 3 · treeQ h + 3 · extQ` at the
first domain. -/
theorem hM_dummy :
    ∀ salts cls, (preZO pk (algDummy pk n S P WR cl pre W D) salts cls).QueryBound
      (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ) :=
  qb_preZO pk (maxLogHeight_layBatch_le _ _ _ _) (fun _ _ => maxLogHeight_layBatch_le _ _ _ _)
    (fun _ _ _ => maxLogHeight_layBatch_le _ _ _ _)

end Dummy

end Cryptix.CertiFRI.Zk.WholeProofPer
