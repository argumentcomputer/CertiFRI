import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyData
import Cryptix.CertiFRI.P3.ZkConcreteChecks

/-!
# Soundness of the runnable key conditions

`keyOk_of_keyOkB`: a key whose system, bitmap and log trace heights pass
`Cryptix.CertiFRI.P3.ZkConcreteChecks.keyOkB` satisfies `KeyOk` for the batch `keyData pk fv`, the opened
fixed traces `keyPre pk fv` and any layout at the levels `keyLvl`, given the conditions that read
the sizes of the zeros of the layout (`kOpenEq`, `width`, `memoB`, `proverB`) and the fixed
matrices (`fixedH`). The runnable definitions are those of the model: the log degrees of the
claims, the first domain, the schedule, the layers, the shape and the levels check are
definitionally `pubLogDegrees`, `pubLogMaxHeight`, `pubSchedule`, `pubLayers`, `keyShapeOk` and
`levelsOkB` at `keyShape`, `keyLvl` (`logDegs_eq`, …).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (dimsOf)
open Polynomial

namespace KeyOkB

open Cryptix.CertiFRI.P3.ZkConcreteChecks

variable (pub : ByteZk.SinglePublic)

theorem logDegs_eq : logDegs pub.sys pub.active pub.logDegrees = pubLogDegrees pub := rfl

theorem logMax_eq : logMax pub.sys pub.active pub.logDegrees = pubLogMaxHeight pub := rfl

theorem sched_eq : sched pub.sys pub.active pub.logDegrees = pubSchedule pub := rfl

theorem layers_eq : layers pub.active pub.logDegrees = pubLayers pub := rfl

theorem shapeB_eq : shapeB pub.active pub.logDegrees = keyShapeOk pub := rfl

theorem levelsB_eq :
    levelsB pub.sys pub.active pub.logDegrees = levelsOkB pub (keyShape pub) (keyLvl pub) := rfl

end KeyOkB

open Cryptix.CertiFRI.P3.ZkConcreteChecks in
/-- **`KeyOk` from the runnable check**, at the batch, column layout and opened fixed traces of
the key and a layout at the levels of the key's layers. -/
theorem keyOk_of_keyOkB (pk : ProvingKey) (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    {S P WR kOpen : ℕ} (L : DecodeZk.Layout (nOf pk) (keyW pk) S P (rOf pk))
    (hL : L.lvl = keyLvl pk.pub) (fuel nF B : ℕ)
    (h : keyOkB pk.pub.sys pk.pub.active pk.pub.logDegrees S P fuel nF = true)
    (hkOpen : tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := S) (P := P) (WR := WR) pk (keyCl pk) (keyPre pk fv))) = kOpen)
    (hwidth : 2 ≤ c1Of (S := S) (P := P) (WR := WR) pk (keyCl pk) (keyPre pk fv) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) (keyCl pk) (keyPre pk fv)))).toList ≠ [])
    (hmemo : memoQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tsOf (S := S) (P := P) (WR := WR) pk (keyCl pk) (keyPre pk fv))
        ≤ B)
    (hprover : proverQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tsOf (S := S) (P := P) (WR := WR) pk (keyCl pk) (keyPre pk fv))
        ≤ B)
    (hfixedH : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk (keyData pk fv) (keyPre pk fv) L fuel nF B := by
  simp only [keyOkB, Bool.and_eq_true] at h
  obtain ⟨hsh, hlv, hlay, hS, hP, hlm, hsum, har, hr1, hrF, hd0, hd1, hd2, hfu, hcs⟩ := h
  have hne : ∀ i, (!((logDegs pk.pub.sys pk.pub.active pk.pub.logDegrees).getD i []).isEmpty) =
      true → (pubLogDegrees pk.pub).getD i [] ≠ [] := fun i hi he => by
    rw [KeyOkB.logDegs_eq, he] at hi
    simp at hi
  have hc : ∀ c : Fin (nOf pk), circB pk.pub.sys pk.pub.active pk.pub.logDegrees S c.val = true :=
    fun c => List.all_eq_true.mp hcs c.val (List.mem_range.mpr c.isLt)
  have hc' : ∀ c : Fin (nOf pk), Admissible.circuitZerosPlainOk (keyCirc pk c) = true ∧
      Admissible.circuitLookupsPlainOk (keyCirc pk c) = true ∧
      lookupGroups (keyCirc pk c).graph.lookups.size (keyCirc pk c).lookupGroupSize * 3 ≤
        (keyCirc pk c).stage2Width ∧
      (max (keyCirc pk c).lookupGroupSize 1 + 1) *
        max (Admissible.maxNodeDeg (2 * 2 ^ keyK pk c - 1) (2 ^ keyK pk c - 1)
          (keyCirc pk c).graph.nodes)
          (max (2 * 2 ^ keyK pk c - 1)
            (2 ^ keyK pk c - 1 + (2 * 2 ^ (keyShape pk.pub).logN (keyShape pk.pub).lm - 1))) <
        (S + 1) * 2 ^ keyK pk c := fun c => by
    have := hc c
    simp only [circB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hok := keyShape_ok (pub := pk.pub) hsh
  have hk32 : ∀ c, keyK pk c ≤ 32 := fun c => by rw [keyK_eq]; exact (hok _).2
  exact
    { shape := hsh
      levels := by rw [hL]; exact hlv
      layers := of_decide_eq_true hlay
      slices := of_decide_eq_true hS
      pubs := of_decide_eq_true hP
      logMax := of_decide_eq_true hlm
      schedSum := of_decide_eq_true hsum
      arities := fun a ha => of_decide_eq_true (List.all_eq_true.mp har a ha)
      rounds := of_decide_eq_true hr1
      roundsF := of_decide_eq_true hrF
      deg0 := hne 0 hd0
      deg1 := hne 1 hd1
      deg2 := hne 2 hd2
      fixedH := hfixedH
      fuelLt := of_decide_eq_true hfu
      preFixed := keyPre_fixed pk fv
      kOpenEq := hkOpen
      width := hwidth
      memoB := hmemo
      proverB := hprover
      hk := keyK_eq pk
      plain := fun c => plainOk_of_plainB (by
        unfold plainB
        rw [Bool.and_eq_true]
        exact ⟨(hc' c).1, (hc' c).2.1⟩)
      fixBase := keyFixed_base pk fv
      fixDeg := fun c j => keyFixed_deg pk fv c (hk32 c) j
      numDeg := fun c => (hc' c).2.2.2
      wid := fun c => by
        show _ ≤ (keyCl pk c).stage2.length
        rw [length_keyCl_stage2]
        exact (hc' c).2.2.1
      nodup := keyCl_nodup pk
      disj := keyCl_disj pk }

end Cryptix.CertiFRI.Zk.WholeProof
