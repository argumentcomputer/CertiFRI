import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRecordPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfNumPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfAccs

/-!
# The algebraic content of the honest prover and of a laid-out view, per-circuit widths

`HidingAlgOfValues.lean` for the model `HCircuitPer`. Circuit `c` has its own `w c` columns, laid
out by `cl c : ColLayout (w c)`: its main columns `(cl c).main` in the stage-1 batch, its lookup
columns `(cl c).stage2` in the stage-2 batch, followed there by the mask columns (mask `p`,
coordinate `j` at `3 p + j`) when there is more than one circuit; and its own `S c` quotient
slices (slice `s`, coordinate `j` at `3 s + j`) in the quotient batch, followed by the randomizer
columns. So the opened quotient row of circuit `c` has `3 · S c` entries, and its opened main and
lookup rows are those of its own columns.

* `honestVals`, `honestOpened`: the honest content and its opened values;
* `viewVals`: the content of a laid-out view;
* `honestValsN`, `viewValsN`: the same with the public last sum `0` appended to the published
  sums (`HidingAlgOfAccs.lean`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-! ## The honest content -/

section Honest

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)

/-- The circuit whose numerators carry the challenges `β`, `γ`, `α` and the entering sum. -/
def circAt (β γ α acc0 : Fp3Model) : HCircuitPer GoldilocksField Fp3Model 3 n w S P R :=
  { C₀ with Num := numAt β γ α acc0 }

variable (cl : (c : Fin n) → ColLayout (w c))

/-- The main columns of circuit `c`. -/
noncomputable def mainPolys (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (x : XRand C₀)
    (c : Fin n) : List GoldilocksField[X] :=
  (cl c).main.map (xCols C₀ t x c)

/-- The lookup columns of circuit `c`. -/
noncomputable def lookPolys (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (x : XRand C₀)
    (c : Fin n) : List GoldilocksField[X] :=
  (cl c).stage2.map (xCols C₀ t x c)

/-- The mask columns. -/
noncomputable def maskPolys (x : XRand C₀) : List GoldilocksField[X] :=
  flat3 fun p j => xMasks (C := C₀) x p j

/-- The `S c` quotient slices of circuit `c`, for the numerators `Cn`, coordinate-wise. -/
noncomputable def slicePolys (Cn : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (A₀ : Fin P → Fp3Model) (x : XRand Cn)
    (c : Fin n) : List GoldilocksField[X] :=
  flat3 fun s j => xSlices Cn t A₀ x c (s, j)

/-- The randomizer columns. -/
noncomputable def randPolys (r : Fin WR → Fin (2 * C₀.N 0) → GoldilocksField) :
    List GoldilocksField[X] :=
  (List.finRange WR).map fun i => polyOfFin (r i)

end Honest

/-! ## The honest algebraic content -/

section HonestVals

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (logMax : ℕ) (hgt : ℕ → ℕ → ℕ)
  (pre : StarkChal → Array (Array (Array Ext))) (cls : ByteZk.Claims)

/-- The circuit of the challenges `ch` under the claims `cls`. -/
def circCh (ch : StarkChal) : HCircuitPer GoldilocksField Fp3Model 3 n w S P R :=
  circAt C₀ numAt (GoldilocksExt3.toModel ch.beta) (GoldilocksExt3.toModel ch.gamma)
    (GoldilocksExt3.toModel ch.alpha) (accOf cls ch.beta ch.gamma)

/-- The traces and initial sums of the witness at `β`, `γ`. -/
def witAtE (wt : WitBG n w P) (β γ : Ext) : Wit n w P :=
  wt (GoldilocksExt3.toModel β) (GoldilocksExt3.toModel γ)

/-- **The opened values of the honest prover** at the challenges `ch`: the main columns, the
lookup columns, the mask columns, the `S c` quotient slices of each circuit and the randomizer
columns at `ζ`, the columns also at `g ζ`. -/
noncomputable def honestOpened (wt : WitBG n w P) (r : Rand C₀ WR) (ch : StarkChal) : Opened :=
  let ζ := GoldilocksExt3.toModel ch.zeta
  let wb := witAtE wt ch.beta ch.gamma
  let zgc : Fin n → Fp3Model := fun c =>
    algebraMap GoldilocksField Fp3Model (C₀.g (C₀.lay c)) * ζ
  { stage1 := Array.ofFn fun c =>
      #[evalsAt ζ (mainPolys C₀ cl (wt 0 0).1 r.1 c),
        evalsAt (zgc c) (mainPolys C₀ cl (wt 0 0).1 r.1 c)]
    stage2 := (Array.ofFn fun c =>
      #[evalsAt ζ (lookPolys C₀ cl wb.1 r.1 c), evalsAt (zgc c) (lookPolys C₀ cl wb.1 r.1 c)]) ++
        (if 1 < n then #[#[evalsAt ζ (maskPolys C₀ r.1)]] else #[])
    quotient := (Array.ofFn fun c =>
      #[evalsAt ζ (slicePolys (circCh C₀ numAt cls ch) wb.1 wb.2 r.1 c)]) ++
        #[#[evalsAt ζ (randPolys C₀ r.2)]]
    preprocessed := pre ch }

/-- **The honest algebraic content.** -/
noncomputable def honestVals (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : AlgValues where
  stage1 j := ldeRow logMax (hgt 0 j)
    (if h : j < n then mainPolys C₀ cl (wt 0 0).1 r.1 ⟨j, h⟩ else [])
  stage2 β γ j := ldeRow logMax (hgt 1 j)
    (if h : j < n then lookPolys C₀ cl (witAtE wt β γ).1 r.1 ⟨j, h⟩
      else if j = n then maskPolys C₀ r.1 else [])
  accs β γ := (List.ofFn fun p => eOf (xAcc C₀ (witAtE wt β γ).2 r.1 p)).toArray
  quotient β γ α j := ldeRow logMax (hgt 2 j)
    (if h : j < n then
        slicePolys (circCh C₀ numAt cls ⟨β, γ, α, 0⟩) (witAtE wt β γ).1 (witAtE wt β γ).2 r.1
          ⟨j, h⟩
      else if j = n then randPolys C₀ r.2 else [])
  opened := honestOpened C₀ numAt cl pre cls wt r
  friRound := fri
  finalPoly := fin

/-- The honest content with the public last sum. -/
noncomputable def honestValsN (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : AlgValues :=
  (honestVals C₀ numAt cl logMax hgt pre cls wt r fri fin).pubLast

end HonestVals

/-! ## The content of a laid-out view -/

section ViewVals

variable {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} {β : Type}
  (cl : (c : Fin n) → ColLayout (w c)) (logMax : ℕ) (hgt : ℕ → ℕ → ℕ)
  (pre : StarkChal → Array (Array (Array Ext)))

/-- The values of the polynomials with values `vals` on the points of layer `h`, read at the
point of row `rr` of a matrix of log height `hg`. -/
noncomputable def readRow {ch : HChal C WR} (h : Fin (R + 1)) (hg rr : ℕ)
    (vals : List (Fin (ch.mq h) → GoldilocksField)) : Array Goldilocks :=
  (vals.map fun v => gOf (readAt (ch.xs h) v (rowPoint logMax (logMax - hg) rr))).toArray

/-- **The algebraic content of a view** `v` at the challenges `ch`. -/
noncomputable def viewVals {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : AlgValues where
  stage1 j rr := if h : j < n then
      readRow logMax (C.lay ⟨j, h⟩) (hgt 0 j) rr
        ((cl ⟨j, h⟩).main.map fun i => (v.1.1 ⟨j, h⟩ i).2.2)
    else #[]
  stage2 _ _ j rr := if h : j < n then
      readRow logMax (C.lay ⟨j, h⟩) (hgt 1 j) rr
        ((cl ⟨j, h⟩).stage2.map fun i => (v.1.1 ⟨j, h⟩ i).2.2)
    else if j = n then readRow logMax C.lm (hgt 1 j) rr (flat3 fun p k => (v.1.2.2.1 p k).2)
    else #[]
  accs _ _ := (List.ofFn fun p => eOf (v.1.2.2.2 p)).toArray
  quotient _ _ _ j rr := if h : j < n then
      readRow logMax (C.lay ⟨j, h⟩) (hgt 2 j) rr (flat3 fun s k => (v.1.2.1 ⟨j, h⟩ (s, k)).2)
    else if j = n then readRow logMax 0 (hgt 2 j) rr ((List.finRange WR).map fun i => v.2.1.2 i)
    else #[]
  opened chs :=
    { stage1 := Array.ofFn fun c =>
        #[((cl c).main.map fun i => eOf (v.1.1 c i).1).toArray,
          ((cl c).main.map fun i => eOf (v.1.1 c i).2.1).toArray]
      stage2 := (Array.ofFn fun c =>
        #[((cl c).stage2.map fun i => eOf (v.1.1 c i).1).toArray,
          ((cl c).stage2.map fun i => eOf (v.1.1 c i).2.1).toArray]) ++
          (if 1 < n then #[#[(flat3 fun p k => eOf (v.1.2.2.1 p k).1).toArray]] else #[])
      quotient := (Array.ofFn fun c =>
        #[(flat3 fun s k => eOf (v.1.2.1 c (s, k)).1).toArray]) ++
          #[#[((List.finRange WR).map fun i => eOf (v.2.1.1 i)).toArray]]
      preprocessed := pre chs }
  friRound := fri
  finalPoly := fin

/-- The content of a view with the public last sum. -/
noncomputable def viewValsN {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : AlgValues :=
  (viewVals cl logMax hgt pre v fri fin).pubLast

end ViewVals

end Cryptix.CertiFRI.Zk.WholeProofPer
