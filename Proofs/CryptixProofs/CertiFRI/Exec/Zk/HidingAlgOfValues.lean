import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRecord
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfNum

/-!
# The algebraic content of the honest prover and of a laid-out view

The honest algebraic content (`honestVals`) is read off the polynomials of the batch model at a
randomness `r`: the blinded columns (`xCols`), the mask columns (`xMasks`), the blinded quotient
slices (`xSlices`, for the circuit whose numerators carry the challenges), the published sums
(`xAcc`) and the randomizer columns. Matrix `j` of an input batch holds, in row `r`, the values of
its polynomials at the point of that row (`ldeRow`); the opened values are their values at `ζ` and
at `g ζ`. The content of a laid-out view (`viewVals`) reads the same values off the view: the
values at `ζ` and `g ζ` directly, and the rows at the query points through `readAt`; rows off the
query points are not read.

The positions in the matrices: circuit `c` has its main columns `(cl c).main` in the stage-1
batch and its lookup columns `(cl c).stage2` in the stage-2 batch, followed there by the mask
columns (mask `p`, coordinate `j` at `3 p + j`) when there is more than one circuit; its quotient
slices (slice `s`, coordinate `j` at `3 s + j`) in the quotient batch, followed by the randomizer
columns. The folding rounds and the final polynomial are parameters here.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR : ℕ}

/-! ## Lists of polynomials and of values -/

section Lists

variable {F : Type}

/-- Coordinates `j` of the items `p`, item-major. -/
def flat3 {m : ℕ} {α : Type} (f : Fin m → Fin 3 → α) : List α :=
  (List.finRange m).flatMap fun p => (List.finRange 3).map fun j => f p j

/-- The values of a list of polynomials at `z`. -/
noncomputable def evalsAt (z : Fp3Model) (fs : List GoldilocksField[X]) : Array GoldilocksExt3 :=
  (fs.map fun f => eOf (aeval z f)).toArray

end Lists

/-! ## The honest content -/

section Honest

variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)

/-- The circuit whose numerators carry the challenges `β`, `γ`, `α` and the entering sum. -/
def circAt (β γ α acc0 : Fp3Model) : HCircuit GoldilocksField Fp3Model 3 n w S P R :=
  { C₀ with Num := numAt β γ α acc0 }

variable (cl : Fin n → ColLayout w)

/-- The main columns of circuit `c`. -/
noncomputable def mainPolys (t : Fin n → Fin w → GoldilocksField[X]) (x : XRand C₀) (c : Fin n) :
    List GoldilocksField[X] :=
  (cl c).main.map (xCols C₀ t x c)

/-- The lookup columns of circuit `c`. -/
noncomputable def lookPolys (t : Fin n → Fin w → GoldilocksField[X]) (x : XRand C₀) (c : Fin n) :
    List GoldilocksField[X] :=
  (cl c).stage2.map (xCols C₀ t x c)

/-- The mask columns. -/
noncomputable def maskPolys (x : XRand C₀) : List GoldilocksField[X] :=
  flat3 fun p j => xMasks (C := C₀) x p j

/-- The quotient slices of circuit `c`, for the numerators `Cn`. -/
noncomputable def slicePolys (Cn : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (t : Fin n → Fin w → GoldilocksField[X]) (A₀ : Fin P → Fp3Model) (x : XRand Cn) (c : Fin n) :
    List GoldilocksField[X] :=
  flat3 fun s j => xSlices Cn t A₀ x c (s, j)

/-- The randomizer columns. -/
noncomputable def randPolys (r : Fin WR → Fin (2 * C₀.N 0) → GoldilocksField) :
    List GoldilocksField[X] :=
  (List.finRange WR).map fun i => polyOfFin (r i)

end Honest

/-! ## The honest algebraic content -/

section HonestVals

variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (logMax : ℕ) (hgt : ℕ → ℕ → ℕ)
  (pre : StarkChal → Array (Array (Array Ext))) (cls : ByteZk.Claims)

/-- The entering lookup sum of the claims at `β`, `γ`, in the model. -/
def accOf (cls : ByteZk.Claims) (β γ : Ext) : Fp3Model :=
  GoldilocksExt3.toModel (claimsAccumulator β γ cls).2

/-- The circuit of the challenges `ch` under the claims `cls`. -/
def circCh (ch : StarkChal) : HCircuit GoldilocksField Fp3Model 3 n w S P R :=
  circAt C₀ numAt (GoldilocksExt3.toModel ch.beta) (GoldilocksExt3.toModel ch.gamma)
    (GoldilocksExt3.toModel ch.alpha) (accOf cls ch.beta ch.gamma)

/-- The traces and initial sums of the witness at `β`, `γ`. -/
def witAtE (wt : WitBG n w P) (β γ : Ext) : Wit n w P :=
  wt (GoldilocksExt3.toModel β) (GoldilocksExt3.toModel γ)

/-- **The opened values of the honest prover** at the challenges `ch`: the main columns (from the
witness at `(0, 0)`, the main columns not depending on `(β, γ)`), the lookup columns, the mask
columns, the quotient slices and the randomizer columns at `ζ`, the columns also at `g ζ`. -/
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

end HonestVals

/-! ## The content of a laid-out view -/

section ViewVals

variable {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {β : Type}
  (cl : Fin n → ColLayout w) (logMax : ℕ) (hgt : ℕ → ℕ → ℕ)
  (pre : StarkChal → Array (Array (Array Ext)))

/-- The values of the polynomials with values `vals` on the points of layer `h`, read at the point
of row `rr` of a matrix of log height `hg`. -/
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

end ViewVals

end Cryptix.CertiFRI.Zk.WholeProof
