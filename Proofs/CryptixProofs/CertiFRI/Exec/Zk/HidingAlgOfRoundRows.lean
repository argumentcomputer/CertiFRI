import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenGen
import CryptixProofs.CertiFRI.P3.HidingMmcsCongr

/-!
# The round rows of the layout agree in full with the honest ones

The leaf of a folding round hashes the full row of the round codeword, the opened entry
included. At every row a query opens in round `i` (`saltNodes 0` of the shifted query indices),
the honest round codeword and the laid-out one have the same row (`roundRowsAgree`), by
`friRow_reproduce`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- A node of level `0` is one of the indices. -/
theorem mem_of_mem_saltNodes_zero {indices : Array ℕ} {j : ℕ}
    (hj : j ∈ saltNodes 0 indices) : j ∈ indices.toList := by
  unfold saltNodes at hj
  have h1 := List.mem_mergeSort.mp (HidingMmcsCongr.mem_of_mem_eraseRepsBy _ hj)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
  simpa using ha

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR)

/-- **The honest and the laid-out round codewords have the same full rows at the opened round
positions.** -/
theorem roundRowsAgree {i : ℕ} (hi : i < (pubSchedule pk.pub).length) {j : ℕ}
    (hj : j ∈ saltNodes 0 (Array.ofFn (n := pk.pub.sys.fri.numQueries) fun k =>
      c.indices.getD k.val 0 >>> cumLogArity (pubSchedule pk.pub) (i + 1))) :
    (frozenRound (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl
        pre L W sc D claimsOf wt r) c i).row j =
      (frozenRound (algLay pk C₀ numAt cl pre L W D (claimsOf wt) c
        (viewOf pk C₀ numAt L sc Pq claimsOf wt c r)) c i).row j := by
  have hm := mem_of_mem_saltNodes_zero hj
  rw [Array.toList_ofFn, List.mem_ofFn] at hm
  obtain ⟨k, rfl⟩ := hm
  exact friRow_reproduce pk C₀ numAt L sc Pq (claimsOf wt) wt c r hi k

end Cryptix.CertiFRI.Zk.WholeProof
