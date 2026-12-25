import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFriVals2
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFriValsPer

/-!
# The folding rounds of the shifted honest prover, per-circuit widths

`HidingAlgOfFriVals2.lean` for the model `HCircuitPer`: the layers of the shifted model
(`layerOf2`) fold the top polynomial `topOf` with the challenges `β_i · t_i`; the honest codeword
of round `i` (`honestFri2`) holds the values of layer `i` at the shifted points, and the honest
final polynomial (`honestFin2`) is the last layer composed with `t_R · X`. The FRI read-out
`erRec2` and the laid-out final polynomial `layFin2` do not read the circuit and are shared.

* `layerOf_betasBefore2`: layer `i` at the folding challenges before round `i` is layer `i` at
  the run challenges.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR q : ℕ}

section Defs

variable (pub : SinglePublic) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cls : ByteZk.Claims) (L : DecodeZkPer.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)


/-- Layer `i` of the shifted model at the record `x`. -/
noncomputable def layerOf2 (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) (i : ℕ) : Fp3Model[X] :=
  Zk.mrLayer (recRs2 pub x) (recCw pub x) (Zk.mrRescale sc (topOf pub C₀ numAt L wt r x).2)
    (topOf pub C₀ numAt L wt r x).1 i

/-- **The honest codeword of round `i`** of the shifted model, row `rr`. -/
noncomputable def honestFri2 (wt : WitBG n w P) (r : Rand C₀ WR) :
    StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext :=
  fun ch sched betas i rr => ((List.range (2 ^ arityAt pub i)).map fun s =>
    eOf ((layerOf2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L sc
        wt r (recAt pub cls ch sched betas) i).eval
      (algebraMap GoldilocksField Fp3Model (friPt pub i (rr * 2 ^ arityAt pub i + s))))).toArray

/-- **The honest final polynomial** of the shifted model: the last layer composed with
`t_R · X`, by its first `D` coefficients. -/
noncomputable def honestFin2 (wt : WitBG n w P) (r : Rand C₀ WR) :
    StarkChal → TensorSchedule Ext → Array Ext → Array Ext :=
  fun ch sched betas => ((List.range D).map fun k =>
    eOf (((layerOf2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L
      sc wt r (recAt pub cls ch sched betas) (pubSchedule pub).length).comp
        (C (finT pub) * X)).coeff k)).toArray

end Defs

/-! ## The layers of the run and of the view -/

section Layers

variable (pub : SinglePublic) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cls : ByteZk.Claims) (L : DecodeZkPer.Layout n w S P R) (sc : Fin R → Fp3Model)

/-- **Layer `i` at the folding challenges before round `i` is layer `i` at the run.** -/
theorem layerOf_betasBefore2 (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal) (i : ℕ) :
    layerOf2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L sc wt r
        (recAt pub cls c.stark c.sched (betasBefore c.betas i)) i =
      layerOf2 pub C₀ numAt L sc wt r (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c) i := by
  unfold layerOf2
  rw [topOf_recAt]
  refine mrLayer_congr_prefix _ _ _ _ _ _ i fun j hj => ?_
  have hb : recBeta (recAt (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub cls
      c.stark c.sched (betasBefore c.betas i)) j =
      recBeta (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c) j := by
    unfold recBeta
    split
    · show GoldilocksExt3.toModel ((betasBefore c.betas i).getD j 0) =
        GoldilocksExt3.toModel (c.betas.getD j 0)
      rw [getD_betasBefore _ hj]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Zk.mrArity, recRs2_getD, hb]
  · simp only [Zk.mrChal, recRs2_getD, hb]
  · simp only [recCw, hb]

theorem layerOf2_recAt_betas (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal) (j : ℕ) :
    layerOf2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L sc wt r
        (recAt pub cls c.stark c.sched c.betas) j =
      layerOf2 pub C₀ numAt L sc wt r (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c) j := by
  unfold layerOf2
  rw [topOf_recAt]
  rfl

end Layers

end Cryptix.CertiFRI.Zk.WholeProofPer
