import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete2

/-!
# The premises of the whole-proof theorem for the engine with a public addition

The honest engine `algHonest3` differs from `algHonest2` only in the content of the folding rounds
and of the final polynomial, so its opened values have the reference sizes and its final
polynomial has `D` coefficients. The layout of a view is `algLay2`, so the conditions that read
only the layout and the dummy (`dimsLe_lay2`, `memoShape_lay2`, `obsEmptyEq_dummy_lay2`,
`claimShapeEq_dummy_lay2`) hold as they are.

* `roundRowsAgree3`, `roundRowsAgree_honest_lay3`: the full round rows agree at the opened
  positions;
* `obsEmptyEq_honest_lay3`, `claimShapeEq_honest_lay3`, `dimsLe_honest3`, `memoShape_honest3`,
  `genOk_honest_lay3`: the comparisons and bounds of the honest engine.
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
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

/-- **The honest and laid-out round codewords have the same full rows at the opened round
positions.** -/
theorem roundRowsAgree3 {i : ℕ} (hi : i < (pubSchedule pk.pub).length) {j : ℕ}
    (hj : j ∈ saltNodes 0 (Array.ofFn (n := pk.pub.sys.fri.numQueries) fun k =>
      c.indices.getD k.val 0 >>> cumLogArity (pubSchedule pk.pub) (i + 1))) :
    (frozenRound (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r) c i).row j =
      (frozenRound (algLay2 pk C₀ numAt cl pre L W D (claimsOf wt) c
        (viewOf3 pk C₀ numAt L sc Pq fx claimsOf wt c r)) c i).row j := by
  have hm := mem_of_mem_saltNodes_zero hj
  rw [Array.toList_ofFn, List.mem_ofFn] at hm
  obtain ⟨k, rfl⟩ := hm
  exact friRow_reproduce3 pk C₀ numAt L sc Pq fx (claimsOf wt) wt c r hi k

/-- **`RoundRowsAgree` between the honest engine and its layout**, at the claims of the
witness. -/
theorem roundRowsAgree_honest_lay3 :
    RoundRowsAgree pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
      (algLay2 pk C₀ numAt cl pre L W D (claimsOf wt) c
        (viewOf3 pk C₀ numAt L sc Pq fx claimsOf wt c r)) c := by
  intro i hi j hj
  rw [scheduleOfShape_claimsOfRun] at hi hj
  exact roundRowsAgree3 pk C₀ numAt cl pre L W sc D Pq fx claimsOf wt c r hi hj

end RoundRows

/-! ## Sizes, observations, shapes -/

section Concrete

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims)

/-- The honest opened values have the reference sizes. -/
theorem sizes_honest3 (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (ch : StarkChal) :
    openedSizes ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
      (claimsOf wt) wt r (honestFri3 pk C₀ numAt L sc fx (claimsOf wt) wt r)
      (honestFin3 pk C₀ numAt L sc D fx (claimsOf wt) wt r)).opened ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  (openedSizes_honestOpened C₀ numAt cl pre (claimsOf wt) wt r ch).trans
    (openedSizes_zeroOpened cl pre hpre ch)

theorem finalPoly_nil_iff_honest3 (wt : WitBG n w P) (r : Rand C₀ WR) (ch : StarkChal)
    (sched : TensorSchedule Ext) (betas : Array Ext) :
    (honestFin3 pk C₀ numAt L sc D fx (claimsOf wt) wt r ch sched betas).toList = [] ↔
      D = 0 := by
  simp [honestFin3]

/-- **`ObsEmptyEq` between the honest engine and any layout.** -/
theorem obsEmptyEq_honest_lay3 (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
      (algLay2 pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_of_sizes pk W _ (sizes_honest3 pk C₀ numAt cl pre L sc D fx claimsOf hpre wt r)
    (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v) fun ch sched betas =>
      (finalPoly_nil_iff_honest3 pk C₀ numAt L sc D fx claimsOf wt r ch sched betas).trans
        (finalPoly_nil_iff_lay2 pk D v.2.2 ch sched betas).symm

/-- **`ClaimShapeEq` and `SameDimsK` between the honest engine and any layout.** -/
theorem claimShapeEq_honest_lay3 (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
        (algLay2 pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
        (algLay2 pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_of_sizes pk W _ (sizes_honest3 pk C₀ numAt cl pre L sc D fx claimsOf hpre wt r)
    (sizes_lay2 pk C₀ numAt cl pre L D hpre cls c v)

/-- **`DimsLe` of the honest engine.** -/
theorem dimsLe_honest3 (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) :
    DimsLe pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  dimsLe_of_sizes pk W _ (sizes_honest3 pk C₀ numAt cl pre L sc D fx claimsOf hpre wt r) hfixed

/-- **`MemoShape` of the honest engine**, with the salt table of the first domain. -/
theorem memoShape_honest3 (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ [])
    (wt : WitBG n w P) (r : Rand C₀ WR) :
    MemoShape pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  memoShape_of_sizes pk W _ (sizes_honest3 pk C₀ numAt cl pre L sc D fx claimsOf hpre wt r) h0 h1
    h2 hfixed hsh

/-- **`GenOk` between the honest engine and any layout.** -/
theorem genOk_honest_lay3 {nF : ℕ} (hnF : (pubSchedule pk.pub).length ≤ nF)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead)
    (c₀ : RunChal) (O₀ : Opened) :
    GenOk pk (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
      (algLay2 pk C₀ numAt cl pre L W D cls c v) c₀ O₀ nF (pubLogMaxHeight pk.pub + 1)
      (2 ^ pubLogMaxHeight pk.pub) :=
  genOk_algOf pk W _ _ c₀ O₀ hnF hfixed

end Concrete

end Cryptix.CertiFRI.Zk.WholeProof
