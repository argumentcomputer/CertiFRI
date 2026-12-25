import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfGen

/-!
# The dummy algebraic part

The dummy is the algebraic part on the layout of the key with constant content: rows of zeros of
the layout's widths, no accumulators, opened values of zeros of the sizes of the layout's columns
(`zeroOpened`) and a final polynomial of `D` zero coefficients. Its opened values have the sizes
of the honest ones and of every laid-out view, so the shape conditions of the whole-proof theorem
that compare it with a layout hold, and those about the dummy alone reduce to the claims of the
reference zeros `zeroRef` at the reference run.

* `obsEmptyEq_dummy_lay`, `claimShapeEq_dummy_lay`: the comparisons with any layout;
* `dimsLe_dummy`, `memoShape_dummy`: the dimension and shape bounds;
* `hshD_dummy`, `hround_dummy`, `hQc_dummy`, `hM_dummy`: the conditions on the dummy's claims,
  its first folding round and its STARK prefix.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

variable {n w S P R WR kOpen mw mo nR : ℕ}

section Def

/-- **The dummy's content**: constant rows of zeros, opened values of zeros of the layout's
sizes, `D` zero coefficients of the final polynomial. -/
def dummyVals (n S P WR : ℕ) (cl : Fin n → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : AlgValues where
  stage1 j _ := Array.replicate (W.stage1 j) default
  stage2 _ _ j _ := Array.replicate (W.stage2 j) default
  accs _ _ := #[]
  quotient _ _ _ j _ := Array.replicate (W.quotient j) default
  opened ch := zeroOpened n S P WR cl (pre ch)
  friRound _ _ _ i _ := zeroRow (W.round i)
  finalPoly _ _ _ := zeroRow D

/-- **The dummy algebraic part.** -/
def algDummy (pk : ProvingKey) (n S P WR : ℕ) (cl : Fin n → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : HidingAlg :=
  algOf pk.pub W (dummyVals n S P WR cl pre W D)

end Def

section Dummy

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (D : ℕ)

theorem sizes_dummy (hpre : PreFixed pre) (ch : StarkChal) :
    openedSizes ((dummyVals n S P WR cl pre W D).opened ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  openedSizes_zeroOpened cl pre hpre ch

/-- **`ObsEmptyEq` between the dummy and any layout.** -/
theorem obsEmptyEq_dummy_lay (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk (algDummy pk n S P WR cl pre W D) (algLay pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_of_sizes pk W _ (sizes_dummy cl pre W D hpre)
    (sizes_lay pk C₀ numAt cl pre L D hpre cls c v) fun ch sched betas => by
      show (zeroRow D).toList = [] ↔ (layFin D v.2.2 ch sched betas).toList = []
      rw [finalPoly_nil_iff_lay D v.2.2 ch sched betas]
      simp [zeroRow]

/-- **`ClaimShapeEq` and `SameDimsK` between the dummy and any layout.** -/
theorem claimShapeEq_dummy_lay (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk (algDummy pk n S P WR cl pre W D) (algLay pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk (algDummy pk n S P WR cl pre W D)
        (algLay pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_of_sizes pk W _ (sizes_dummy cl pre W D hpre)
    (sizes_lay pk C₀ numAt cl pre L D hpre cls c v)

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

/-- The STARK prefix makes at most three tree queries and three extension samples. -/
theorem qb_preZO {alg : HidingAlg} {h : ℕ}
    (h1 : Merkle.maxLogHeight (dimsOf alg.stage1).toList ≤ h)
    (h2 : ∀ x y, Merkle.maxLogHeight (dimsOf (alg.stage2 x y)).toList ≤ h)
    (h3 : ∀ x y z, Merkle.maxLogHeight (dimsOf (alg.quotient x y z)).toList ≤ h)
    (salts : HidingSalts) (cls : ByteZk.Claims) :
    (preZO pk alg salts cls).QueryBound (3 * treeQ h + 3 * extQ) := by
  unfold preZO
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedEntriesBytes _ _ h1)
    (m := 2 * treeQ h + 3 * extQ) (fun c1 => ?_) (by omega)
  refine qb_bind_le (qb_lookupChallengesO .v6ZkSingle _) (m := 2 * treeQ h + extQ)
    (fun lc => ?_) (by omega)
  refine qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedEntriesBytes _ _ (h2 _ _))
    (m := treeQ h + extQ) (fun c2 => ?_) (by omega)
  refine qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (m := treeQ h) (fun alpha => ?_) (by omega)
  exact qb_bind_le (qb_saltedCommitO .v6ZkSingle saltedEntriesBytes _ _ (h3 _ _ _))
    (fun _ => queryBound_pure _ 0) (by omega)

/-- **The condition `hM`** on the dummy's STARK prefix, `Mz = 3 · treeQ h + 3 · extQ` at the
first domain. -/
theorem hM_dummy :
    ∀ salts cls, (preZO pk (algDummy pk n S P WR cl pre W D) salts cls).QueryBound
      (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ) :=
  qb_preZO pk (maxLogHeight_layBatch_le _ _ _ _) (fun _ _ => maxLogHeight_layBatch_le _ _ _ _)
    (fun _ _ _ => maxLogHeight_layBatch_le _ _ _ _)

end Dummy

end Cryptix.CertiFRI.Zk.WholeProof
