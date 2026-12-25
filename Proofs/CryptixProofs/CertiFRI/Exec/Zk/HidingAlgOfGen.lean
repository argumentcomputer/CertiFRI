import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfObs
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenGen
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRoundRows
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenOpened

/-!
# The frozen-prover premises on the layout

Two algebraic parts on the layout with the same widths commit matrices of the same dimensions
whatever their content, every committed matrix is no taller than the first domain, and the
folding schedule of any claims is the key's. So they meet `GenOk` at every frozen challenge
record and opened values, for the salt table of `pubLogMaxHeight + 1` heights and
`2 ^ pubLogMaxHeight` rows, when the schedule has at most `nF` rounds and the fixed traces fit the
first domain.

* `dimsFit_of_height`: the height groups of a group of height at most `h` fit the salt table of
  `h + 1` heights and `2 ^ h` rows;
* `genOk_algOf`: **`GenOk`** on the layout;
* `genOk_honest_lay`: **`GenOk`** between the honest engine and any layout;
* `roundRowsAgree_honest_lay`: `roundRowsAgree` in the form `RoundRowsAgree`, whose schedule is
  read off the claims of the run.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Stark (saltGroups)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

theorem dimsFit_of_height {T : Type} {ms : List (Matrix T)} {h : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ h) :
    DimsFit (h + 1) (2 ^ h) (saltGroups (dimsOf ms).toList) := fun x hx => by
  have hx' := (mem_saltGroups.mp hx).1
  exact ⟨by omega, Nat.pow_le_pow_right (by norm_num) (by omega)⟩

theorem roundLogHeight_le (pub : SinglePublic) (i : ℕ) :
    roundLogHeight pub i ≤ pubLogMaxHeight pub :=
  Nat.sub_le _ _

/-- **`GenOk` on the layout**, at every frozen challenge record `c₀` and opened values `O₀`. -/
theorem genOk_algOf (pk : ProvingKey) (W : AlgWidths) (V V' : AlgValues) (c₀ : RunChal)
    (O₀ : Opened) {nF : ℕ} (hnF : (pubSchedule pk.pub).length ≤ nF)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    GenOk pk (algOf pk.pub W V) (algOf pk.pub W V') c₀ O₀ nF (pubLogMaxHeight pk.pub + 1)
      (2 ^ pubLogMaxHeight pk.pub) where
  d1 := dimsOf_layBatch _ _ _ _ _
  d2 := dimsOf_layBatch _ _ _ _ _
  d3 := dimsOf_layBatch _ _ _ _ _
  dR _ := rfl
  f1 := dimsFit_of_height (maxLogHeight_layBatch_le _ _ _ _)
  f2 := dimsFit_of_height (maxLogHeight_layBatch_le _ _ _ _)
  f3 := dimsFit_of_height (maxLogHeight_layBatch_le _ _ _ _)
  fR i _ := dimsFit_of_height (by
    rw [maxLogHeight_singleton]
    exact roundLogHeight_le pk.pub i)
  nR sr := by
    rw [scheduleOfShape_claimsOfRun]
    exact hnF
  hIn sr := by
    rw [logMaxHeight_claimsOfRun]
    exact ⟨maxLogHeight_layBatch_le _ _ _ _, maxLogHeight_layBatch_le _ _ _ _,
      maxLogHeight_layBatch_le _ _ _ _, hfixed⟩
  hRd sr i _ := by
    rw [logMaxHeight_claimsOfRun, scheduleOfShape_claimsOfRun, frozenRound,
      maxLogHeight_singleton]
    show pubLogMaxHeight pk.pub ≤
      roundLogHeight pk.pub i + cumLogArity (pubSchedule pk.pub) (i + 1)
    unfold roundLogHeight
    omega

section Concrete

variable {n w S P R WR kOpen mw mo nR : ℕ}
variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (claimsOf : WitBG n w P → ByteZk.Claims)

/-- **`GenOk` between the honest engine and any layout**, at every frozen challenge record and
opened values. -/
theorem genOk_honest_lay {nF : ℕ} (hnF : (pubSchedule pk.pub).length ≤ nF)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead)
    (c₀ : RunChal) (O₀ : Opened) :
    GenOk pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (algLay pk C₀ numAt cl pre L W D cls c v) c₀ O₀ nF (pubLogMaxHeight pk.pub + 1)
      (2 ^ pubLogMaxHeight pk.pub) :=
  genOk_algOf pk W _ _ c₀ O₀ hnF hfixed

/-- **`RoundRowsAgree` between the honest engine and its layout**, at the claims of the
witness: the schedule of the claims of any run is the key's. -/
theorem roundRowsAgree_honest_lay
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR) :
    RoundRowsAgree pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (algLay pk C₀ numAt cl pre L W D (claimsOf wt) c
        (viewOf pk C₀ numAt L sc Pq claimsOf wt c r)) c := by
  intro i hi j hj
  rw [scheduleOfShape_claimsOfRun] at hi hj
  exact roundRowsAgree pk C₀ numAt cl pre L W sc D Pq claimsOf wt c r hi hj

end Concrete

end Cryptix.CertiFRI.Zk.WholeProof
