import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyOkB
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfWidthsPer
import Cryptix.CertiFRI.P3.ZkConcreteChecksTight

/-!
# Soundness of the runnable key conditions, per-circuit widths and slices

`keyOk_of_keyOkBTight`: a key whose system, bitmap and log trace heights pass
`Cryptix.CertiFRI.P3.ZkConcreteChecks.keyOkBTight` at the slice counts `Sn` satisfies `KeyOkPer` for the
per-circuit batch `keyDataPer pk fv` (circuit `c` on its own `keyWPer pk c` columns, laid out by
`keyClPer pk c`), the slice counts `S c = Sn c`, the opened fixed traces `keyPre pk fv` and any
layout at the levels `keyLvl`, given the conditions that read the sizes of the zeros of the
layout (`kOpenEq`, `width`, `memoB`, `proverB`) and the fixed matrices (`fixedH`).

The runnable bound `numBoundB` of each circuit is the bound `numBoundDeg` of the model, so the
check's `numBoundB … < (S c + 1) · 2 ^ k` is the field `numDeg` of `KeyOkPer`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (dimsOf)
open Polynomial

open Cryptix.CertiFRI.P3.ZkConcreteChecks in
/-- **`KeyOkPer` from the runnable check**, at the per-circuit batch, column layout and opened
fixed traces of the key, the slice counts of the check and a layout at the levels of the key's
layers. -/
theorem keyOk_of_keyOkBTight (pk : ProvingKey) (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField)
    (Sn : ℕ → ℕ) {P WR kOpen : ℕ}
    (L : DecodeZkPer.Layout (nOf pk) (keyWPer pk) (fun c => Sn c.val) P (rOf pk))
    (hL : L.lvl = keyLvl pk.pub) (fuel nF B : ℕ)
    (h : keyOkBTight pk.pub.sys pk.pub.active pk.pub.logDegrees Sn P fuel nF = true)
    (hkOpen : tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (shapeOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk)
        (keyPre pk fv))) = kOpen)
    (hwidth : 2 ≤ c1Of (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk)
        (keyPre pk fv) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := fun c => Sn c.val) (P := P) (WR := WR) (keyClPer pk)
          (keyPre pk fv)))).toList ≠ [])
    (hmemo : memoQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length
        (tsOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv)) ≤ B)
    (hprover : proverQ pk.pub.sys.fri.numQueries fuel (pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length
        (tsOf (S := fun c => Sn c.val) (P := P) (WR := WR) pk (keyClPer pk) (keyPre pk fv)) ≤ B)
    (hfixedH : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    KeyOkPer (S := fun c => Sn c.val) (WR := WR) (kOpen := kOpen) pk (keyDataPer pk fv)
      (keyPre pk fv) L fuel nF B := by
  simp only [keyOkBTight, Bool.and_eq_true] at h
  obtain ⟨hsh, hlv, hlay, hP, hlm, hsum, har, hr1, hrF, hd0, hd1, hd2, hfu, hcs⟩ := h
  have hne : ∀ i, (!((logDegs pk.pub.sys pk.pub.active pk.pub.logDegrees).getD i []).isEmpty) =
      true → (pubLogDegrees pk.pub).getD i [] ≠ [] := fun i hi he => by
    rw [KeyOkB.logDegs_eq, he] at hi
    simp at hi
  have hc : ∀ c : Fin (nOf pk),
      circBTight pk.pub.sys pk.pub.active pk.pub.logDegrees Sn c.val = true :=
    fun c => List.all_eq_true.mp hcs c.val (List.mem_range.mpr c.isLt)
  have hc' : ∀ c : Fin (nOf pk), Admissible.circuitZerosPlainOk (keyCirc pk c) = true ∧
      Admissible.circuitLookupsPlainOk (keyCirc pk c) = true ∧
      lookupGroups (keyCirc pk c).graph.lookups.size (keyCirc pk c).lookupGroupSize * 3 ≤
        (keyCirc pk c).stage2Width ∧
      1 ≤ Sn c.val ∧
      numBoundDeg (2 * 2 ^ keyK pk c - 1) (2 ^ keyK pk c - 1)
        (2 * 2 ^ (keyShape pk.pub).logN (keyShape pk.pub).lm - 1) (keyCirc pk c) <
        (Sn c.val + 1) * 2 ^ keyK pk c := fun c => by
    have := hc c
    simp only [circBTight, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hok := keyShape_ok (pub := pk.pub) hsh
  have hk32 : ∀ c, keyK pk c ≤ 32 := fun c => by rw [keyK_eq]; exact (hok _).2
  exact
    { shape := hsh
      levels := by rw [hL]; exact hlv
      layers := of_decide_eq_true hlay
      slices := fun c => (hc' c).2.2.2.1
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
      numDeg := fun c => (hc' c).2.2.2.2
      wid := fun c => by
        show _ ≤ (keyClPer pk c).stage2.length
        rw [length_keyClPer_stage2]
        exact (hc' c).2.2.1
      nodup := keyClPer_nodup pk
      disj := keyClPer_disj pk }

end Cryptix.CertiFRI.Zk.WholeProofPer
