import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFri2

/-!
# The folding rounds of the shifted honest prover and of a laid-out view

The layers of the shifted model (`layerOf2`) fold with the challenges `β_i · t_i` (`recRs2`). The
honest codeword of round `i` (`honestFri2`) holds in row `rr` the values of layer `i` at the
shifted points `friPt i (rr · 2 ^ a + s) = t_i · u`. The verifier evaluates the final polynomial
at the unshifted points `u` of the last level, so the honest final polynomial (`honestFin2`) is
the last layer composed with `t_R · X`, `t_R = s ^ (2 ^ Σ a)` (`finT`), by its first `D`
coefficients, and the laid-out one (`layFin2`) is the view's last layer composed the same way.

* `layerOf_betasBefore2`: layer `i` of the honest prover at the folding challenges before round
  `i` is layer `i` of the view at the run challenges.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR q : ℕ}

section Defs

variable (pub : SinglePublic) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cls : ByteZk.Claims) (L : DecodeZk.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)

/-- The shift `t_R = s ^ (2 ^ Σ a)` of the level of the final polynomial. -/
noncomputable def finT : Fp3Model := recT pub (pubSchedule pub).length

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

/-- The FRI part of a record of the shifted model, read as `FriRead`. -/
noncomputable def erRec2 (Pq : Rec kOpen mw mo nR q (pubLogMaxHeight pub) → ℕ → Finset Fp3Model)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) :
    FriPart (recRs2 pub x) (recQ pub x) (Pq x) → FriRead :=
  fun F => (fun i p => if h : i < (recRs2 pub x).length then readQ (F.1 ⟨i, h⟩) p else 0, F.2.2)

/-- The laid-out final polynomial of the shifted model: the view's last layer composed with
`t_R · X`. -/
noncomputable def layFin2 (b : FriRead) :
    StarkChal → TensorSchedule Ext → Array Ext → Array Ext :=
  fun _ _ _ => ((List.range D).map fun k => eOf ((b.2.comp (C (finT pub) * X)).coeff k)).toArray

end Defs

/-! ## The layers of the run and of the view -/

section Layers

variable (pub : SinglePublic) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cls : ByteZk.Claims) (L : DecodeZk.Layout n w S P R) (sc : Fin R → Fp3Model)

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

end Cryptix.CertiFRI.Zk.WholeProof
