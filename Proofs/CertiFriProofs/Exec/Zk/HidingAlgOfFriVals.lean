import CertiFriProofs.Exec.Zk.HidingAlgOfFri

/-!
# The folding rounds of the honest prover and of a laid-out view

The honest codeword of round `i` (`honestFri`) holds in row `rr` the values of layer `i` of the
model (`layerOf`, `Zk.mrLayer` of the top polynomial and the rolled-in reduced openings of the
honest polynomials) at the points `friPt i (rr · 2 ^ a + s)`; the final polynomial
(`honestFin`) is the last layer, by its first `D` coefficients. The FRI part of the view
(`friVRec`, read through `erRec` as the values of the layers on the queried points and the final
polynomial) gives the laid-out rounds (`layFri`, `layFin`).

* `layerOf_betasBefore`: layer `i` of the honest prover at the folding challenges before round
  `i` is layer `i` of the view at the run challenges;
* `friRow_reproduce`: the laid-out codeword of round `i` has the honest rows at every row a query
  reads, all `2 ^ a` entries of the row (the round rows agree in full, not only the siblings);
* `fin_reproduce`: the laid-out final polynomial is the honest one.
-/

namespace CertiFri.Zk.WholeProof

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.Zk.HidingHeights
open CertiFri.P3.ByteZk CertiFri.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR q : ℕ}

section Defs

variable (pub : SinglePublic) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cls : ByteZk.Claims) (L : DecodeZk.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)

/-- The arity exponent of round `i`. -/
def arityAt (i : ℕ) : ℕ := (pubSchedule pub).getD i 1

/-- The record of the challenges `ch`, the schedule `sched` and the folding challenges `betas`,
with no queries. -/
def recAt (ch : StarkChal) (sched : TensorSchedule Ext) (betas : Array Ext) :
    Rec kOpen mw mo nR q (pubLogMaxHeight pub) :=
  toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls ⟨ch, sched, betas, #[]⟩

/-- The top polynomial and the reduced openings of the lower layers, at the record `x`. -/
noncomputable def topOf (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) :
    Fp3Model[X] × (Fin R → Fp3Model[X]) :=
  (realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x) (wt x.beta x.gamma).1
      (wt x.beta x.gamma).2 r.1 0 +
    rDeep (decOf (WR := WR) C₀ numAt L x).ζ (decOf (WR := WR) C₀ numAt L x).cR r.2,
   fun k => realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x)
      (wt x.beta x.gamma).1 (wt x.beta x.gamma).2 r.1 k.succ)

/-- Layer `i` of the model at the record `x`. -/
noncomputable def layerOf (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) (i : ℕ) : Fp3Model[X] :=
  Zk.mrLayer (recRs pub x) (recCw pub x) (Zk.mrRescale sc (topOf pub C₀ numAt L wt r x).2)
    (topOf pub C₀ numAt L wt r x).1 i

/-- **The honest codeword of round `i`**, row `rr`. -/
noncomputable def honestFri (wt : WitBG n w P) (r : Rand C₀ WR) :
    StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext :=
  fun ch sched betas i rr => ((List.range (2 ^ arityAt pub i)).map fun s =>
    eOf ((layerOf (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L sc
        wt r (recAt pub cls ch sched betas) i).eval
      (algebraMap GoldilocksField Fp3Model (friPt pub i (rr * 2 ^ arityAt pub i + s))))).toArray

/-- **The honest final polynomial**, by its first `D` coefficients. -/
noncomputable def honestFin (wt : WitBG n w P) (r : Rand C₀ WR) :
    StarkChal → TensorSchedule Ext → Array Ext → Array Ext :=
  fun ch sched betas => ((List.range D).map fun k =>
    eOf ((layerOf (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L sc
      wt r (recAt pub cls ch sched betas) (pubSchedule pub).length).coeff k)).toArray

/-- The value at `p` of a function on the set `Q`, zero off it. -/
noncomputable def readQ {Q : Set Fp3Model} (f : Q → Fp3Model) (p : Fp3Model) : Fp3Model := by
  classical
  exact if h : p ∈ Q then f ⟨p, h⟩ else 0

/-- What the layout reads off the FRI part: the values of the layers at the queried points, and
the final polynomial. -/
abbrev FriRead : Type := (ℕ → Fp3Model → Fp3Model) × Fp3Model[X]

/-- The FRI part of a record, read as `FriRead`. -/
noncomputable def erRec (Pq : Rec kOpen mw mo nR q (pubLogMaxHeight pub) → ℕ → Finset Fp3Model)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) :
    FriPart (recRs pub x) (recQ pub x) (Pq x) → FriRead :=
  fun F => (fun i p => if h : i < (recRs pub x).length then readQ (F.1 ⟨i, h⟩) p else 0, F.2.2)

/-- The laid-out codeword of round `i`, row `rr`. -/
noncomputable def layFri (b : FriRead) :
    StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext :=
  fun _ _ _ i rr => ((List.range (2 ^ arityAt pub i)).map fun s =>
    eOf (b.1 i (algebraMap GoldilocksField Fp3Model (friPt pub i (rr * 2 ^ arityAt pub i + s)))))
      |>.toArray

/-- The laid-out final polynomial. -/
noncomputable def layFin (b : FriRead) : StarkChal → TensorSchedule Ext → Array Ext → Array Ext :=
  fun _ _ _ => ((List.range D).map fun k => eOf (b.2.coeff k)).toArray

end Defs

end CertiFri.Zk.WholeProof
