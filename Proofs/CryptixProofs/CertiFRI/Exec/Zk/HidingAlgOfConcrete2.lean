import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay2
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfDummy

/-!
# The premises of the whole-proof theorem for the shifted engine and layout

The shifted honest engine `algHonest2` and layout `algLay2` differ from `algHonest`, `algLay` only
in the content of the folding rounds and of the final polynomial, so the opened values have the
same sizes and the final polynomial still has `D` coefficients. The shape, dimension, observation
and `GenOk` conditions follow from the generic `*_of_sizes`, `genOk_algOf`; the round rows agree
by `friRow_reproduce2`.

* `roundRowsAgree2`, `roundRowsAgree_honest_lay2`: the full round rows agree at the opened
  positions;
* `obsEmptyEq_honest_lay2`, `claimShapeEq_honest_lay2`, `dimsLe_honest2`, `dimsLe_lay2`,
  `memoShape_honest2`, `memoShape_lay2`, `genOk_honest_lay2`: the comparisons and bounds;
* `obsEmptyEq_dummy_lay2`, `claimShapeEq_dummy_lay2`: the comparisons of the dummy with a layout.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-! ## Round rows -/

section RoundRows

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

/-- **The shifted honest and laid-out round codewords have the same full rows at the opened
round positions.** -/
theorem roundRowsAgree2 {i : ℕ} (hi : i < (pubSchedule pk.pub).length) {j : ℕ}
    (hj : j ∈ saltNodes 0 (Array.ofFn (n := pk.pub.sys.fri.numQueries) fun k =>
      c.indices.getD k.val 0 >>> cumLogArity (pubSchedule pk.pub) (i + 1))) :
    (frozenRound (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl
        pre L W sc D claimsOf wt r) c i).row j =
      (frozenRound (algLay2 pk C₀ numAt cl pre L W D (claimsOf wt) c
        (viewOf2 pk C₀ numAt L sc Pq claimsOf wt c r)) c i).row j := by
  have hm := mem_of_mem_saltNodes_zero hj
  rw [Array.toList_ofFn, List.mem_ofFn] at hm
  obtain ⟨k, rfl⟩ := hm
  exact friRow_reproduce2 pk C₀ numAt L sc Pq (claimsOf wt) wt c r hi k

/-- **`RoundRowsAgree` between the shifted honest engine and its layout**, at the claims of the
witness. -/
theorem roundRowsAgree_honest_lay2 :
    RoundRowsAgree pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (algLay2 pk C₀ numAt cl pre L W D (claimsOf wt) c
        (viewOf2 pk C₀ numAt L sc Pq claimsOf wt c r)) c := by
  intro i hi j hj
  rw [scheduleOfShape_claimsOfRun] at hi hj
  exact roundRowsAgree2 pk C₀ numAt cl pre L W sc D Pq claimsOf wt c r hi hj

end RoundRows

/-! ## Sizes, observations, shapes -/

section Concrete

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (claimsOf : WitBG n w P → ByteZk.Claims)

/-- The shifted honest opened values have the reference sizes. -/
theorem sizes_honest2 (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (ch : StarkChal) :
    openedSizes ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
      (claimsOf wt) wt r
      (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
      (honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r)).opened
        ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  (openedSizes_honestOpened C₀ numAt cl pre (claimsOf wt) wt r ch).trans
    (openedSizes_zeroOpened cl pre hpre ch)

/-- The opened values of a laid-out view of the shifted model have the reference sizes. -/
theorem sizes_lay2 (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead)
    (ch : StarkChal) :
    openedSizes ((viewVals cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre v
      (layFri pk.pub v.2.2) (layFin2 pk.pub D v.2.2)).opened ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  (openedSizes_viewVals cl pre _ _ v _ _ ch).trans (openedSizes_zeroOpened cl pre hpre ch)

theorem finalPoly_nil_iff_honest2 (wt : WitBG n w P) (r : Rand C₀ WR) (ch : StarkChal)
    (sched : TensorSchedule Ext) (betas : Array Ext) :
    (honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r ch sched
        betas).toList = [] ↔ D = 0 := by
  simp [honestFin2]

theorem finalPoly_nil_iff_lay2 (b : FriRead) (ch : StarkChal) (sched : TensorSchedule Ext)
    (betas : Array Ext) : (layFin2 pk.pub D b ch sched betas).toList = [] ↔ D = 0 := by
  simp [layFin2]

/-- **`ObsEmptyEq` between the shifted honest engine and any layout.** -/
theorem obsEmptyEq_honest_lay2 (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (algLay2 pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_of_sizes pk W _ (sizes_honest2 pk C₀ numAt cl pre L sc D claimsOf hpre wt r)
    (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v) fun ch sched betas =>
      (finalPoly_nil_iff_honest2 pk C₀ numAt L sc D claimsOf wt r ch sched betas).trans
        (finalPoly_nil_iff_lay2 pk D v.2.2 ch sched betas).symm

/-- **`ClaimShapeEq` and `SameDimsK` between the shifted honest engine and any layout.** -/
theorem claimShapeEq_honest_lay2 (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk
        (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc
          D claimsOf wt r)
        (algLay2 pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk
        (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc
          D claimsOf wt r)
        (algLay2 pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_of_sizes pk W _ (sizes_honest2 pk C₀ numAt cl pre L sc D claimsOf hpre wt r)
    (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v)

/-- **`DimsLe` of the shifted honest engine.** -/
theorem dimsLe_honest2 (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) :
    DimsLe pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  dimsLe_of_sizes pk W _ (sizes_honest2 pk C₀ numAt cl pre L sc D claimsOf hpre wt r) hfixed

/-- **`DimsLe` of any layout** of the shifted model. -/
theorem dimsLe_lay2 (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    DimsLe pk (algLay2 pk C₀ numAt cl pre L W D cls c v)
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  dimsLe_of_sizes pk W _ (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v) hfixed

/-- **`MemoShape` of the shifted honest engine**, with the salt table of the first domain. -/
theorem memoShape_honest2 (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ [])
    (wt : WitBG n w P) (r : Rand C₀ WR) :
    MemoShape pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  memoShape_of_sizes pk W _ (sizes_honest2 pk C₀ numAt cl pre L sc D claimsOf hpre wt r) h0 h1
    h2 hfixed hsh

/-- **`MemoShape` of any layout** of the shifted model, with the salt table of the first
domain. -/
theorem memoShape_lay2 (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ [])
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    MemoShape pk (algLay2 pk C₀ numAt cl pre L W D cls c v)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  memoShape_of_sizes pk W _ (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v) h0 h1 h2 hfixed hsh

/-- **`GenOk` between the shifted honest engine and any layout**, at every frozen challenge
record and opened values. -/
theorem genOk_honest_lay2 {nF : ℕ} (hnF : (pubSchedule pk.pub).length ≤ nF)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead)
    (c₀ : RunChal) (O₀ : Opened) :
    GenOk pk
      (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (algLay2 pk C₀ numAt cl pre L W D cls c v) c₀ O₀ nF (pubLogMaxHeight pk.pub + 1)
      (2 ^ pubLogMaxHeight pk.pub) :=
  genOk_algOf pk W _ _ c₀ O₀ hnF hfixed

end Concrete

/-! ## The dummy against a layout -/

section Dummy

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (D : ℕ)

/-- **`ObsEmptyEq` between the dummy and any layout** of the shifted model. -/
theorem obsEmptyEq_dummy_lay2 (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk (algDummy pk n S P WR cl pre W D) (algLay2 pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_of_sizes pk W _ (sizes_dummy cl pre W D hpre)
    (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v) fun ch sched betas => by
      show (zeroRow D).toList = [] ↔ (layFin2 pk.pub D v.2.2 ch sched betas).toList = []
      rw [finalPoly_nil_iff_lay2 pk D v.2.2 ch sched betas]
      simp [zeroRow]

/-- **`ClaimShapeEq` and `SameDimsK` between the dummy and any layout** of the shifted model. -/
theorem claimShapeEq_dummy_lay2 (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk (algDummy pk n S P WR cl pre W D)
        (algLay2 pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk (algDummy pk n S P WR cl pre W D)
        (algLay2 pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_of_sizes pk W _ (sizes_dummy cl pre W D hpre)
    (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v)

end Dummy

end Cryptix.CertiFRI.Zk.WholeProof
