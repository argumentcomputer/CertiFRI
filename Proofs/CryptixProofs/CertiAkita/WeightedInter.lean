import CryptixProofs.CertiAkita.WeightedPeelRecover

/-!
# M22 intermediate and final fold predicates

Each round begins from a free `RoundEntryState`. In particular no
ordinary unweighted database initializer is assumed. The words and
candidate lists are always the ones extracted for the supplied root.
The three scalar tests include both the coset line event and the
sum-check step at that same answer.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Inter

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

/-- Only the schedule projections are used. Actual roots, weights and
claims are supplied as inputs rather than obtained from `ctx.evalPt`. -/
def ctx := context #[] #[]
def stage (k : ℕ) := ctx.rcAt k
def leaves (k : ℕ) := ctx.logLeavesAt k
def logSize (k : ℕ) := ctx.logDomAt k
def count (k : ℕ) := (stage k).numQueries
def maxList (k : ℕ) :=
  johnsonListBound (stage k).cert.n (stage k).cert.d (stage k).cert.thrLo

theorem checked : ctx.OK := context_ok #[] #[]
theorem rounds : ctx.numRounds = 5 := by decide +kernel

theorem widths :
    ([1,2,3,4].map fun k => (logSize k,leaves k,(stage k).cert.d,(stage k).cert.thrLo,
      count k,maxList k)) =
    [(26,23,1048576,8857228,80,64), (25,22,131072,2245488,60,110),
      (24,21,16384,579696,48,154), (23,20,2048,149428,40,239)] := by decide +kernel

theorem stage_ok {k : ℕ} (hk : k < 5) :
    (stage k).QromOK ∧ (stage k).subFoldOK259 1 ∧ (stage k).subFoldOK259 2 ∧
    (stage k).subFoldOK259 3 ∧ (stage k).oodShiftOK259 ∧ 3 ≤ (stage k).cert.κ := by
  have h : k < ctx.numRounds := hk.trans_eq rounds.symm
  exact ⟨checked.rcQromOk k h,checked.sub1Ok259 k h,checked.sub2Ok259 k h,
    checked.sub3Ok259 k h,checked.oodShiftOk259 k h,checked.κGe3 k h⟩

theorem shape {k : ℕ} (hk : k < 5) :
    logSize k = leaves k + 3 ∧ logSize k ≤ 32 ∧ (stage k).cert.n = 2 ^ logSize k := by
  have h : k < ctx.numRounds := hk.trans_eq rounds.symm
  exact ⟨checked.domEq k h,checked.domLe32 k h,checked.nEq k h⟩

abbrev Word := Fp5Model → Fp5Model
def word (k : ℕ) (D : Table) (root : Digest64) := dbExtractRoundWord D ctx.pAct k root
def candidates (k : ℕ) (D : Table) (root : Digest64) :=
  dbRoundJohnsonList D ctx.pAct k (stage k) root

attribute [local irreducible] ctx stage logSize leaves cosetDom0 dbExtractRoundWord singleJohnsonList

theorem list_eq (k : ℕ) (D : Table) (root : Digest64) :
    candidates k D root =
      singleJohnsonList (cosetDom0 (logSize k) (leaves k)) (stage k).cert.d
        (stage k).cert.thrLo (word k D root) := by
  rw [candidates, dbRoundJohnsonList,word,logSize,leaves]
  rfl

theorem list_size {k : ℕ} (hk : k < 5) (D : Table) (root : Digest64) :
    (candidates k D root).card ≤ maxList k := by
  have size : (cosetDom0 (logSize k) (leaves k)).card = (stage k).cert.n := by
    rw [logSize,leaves,stage]
    exact checked.domAt_card (hk.trans_eq rounds.symm)
  have h := (stage_ok hk).1.2.1
  rw [← size] at h
  rw [list_eq,maxList,← size]
  exact singleJohnsonList_card_le h _

theorem degree {k : ℕ} {D : Table} {root : Digest64} {P : Fp5Model[X]}
    (mem : P ∈ candidates k D root) : P.degree < (stage k).cert.d := by
  rw [list_eq] at mem
  exact (mem_singleJohnsonList.mp mem).1

variable {m : ℕ} (k : ℕ) (D : Table)

def fold₁ (f : Word) (a : Fp5Model) := foldWordStep a f (cosetRep1 (logSize k) (leaves k))
def fold₂ (f : Word) (a b : Fp5Model) :=
  foldWordStep b (fold₁ k f a) (cosetRep2 (logSize k) (leaves k))
def fold₃ (f : Word) (a b c : Fp5Model) :=
  foldWordStep c (fold₂ k f a b) (cosetRep3 (logSize k) (leaves k))

def thirdWord (u : InterSc3State m) :=
  fold₃ k (word k D u.s2.s1.entry.root) u.s2.s1.α0.toModel u.s2.α1.toModel u.α2.toModel

/-- `i` counts the number of halves traversed, starting with 1. -/
def line (i : ℕ) (E : Finset Fp5Model) (rep f : Word) :=
  lineFoldMcaBad E ((stage k).cert.d / 2^i) (((stage k).cert.thrLo + 2^i - 1) / 2^i)
    (evenWord f rep) (oddWord f rep)

def test₁ (e : RoundEntryState (m+3)) (a b : EF) (α : Fp5Model) :=
  line k 1 (cosetDom1 (logSize k) (leaves k)) (cosetRep1 (logSize k) (leaves k))
    (word k D e.root) α ∨
  scStepBad (candidates k D e.root) (polyTable (m+3)) e.wt e.claim a.toModel b.toModel α

def test₂ (s : InterSc1State m) (a b : EF) (α : Fp5Model) :=
  let x := s.α0.toModel
  line k 2 (cosetDom2 (logSize k) (leaves k)) (cosetRep2 (logSize k) (leaves k))
    (fold₁ k (word k D s.entry.root) x) α ∨
  scStepBad (candidates k D s.entry.root) (fun P => foldFirst x (polyTable (m+3) P))
    s.wt1 s.claim1 a.toModel b.toModel α

def test₃ (s : InterSc2State m) (a b : EF) (α : Fp5Model) :=
  let x := s.s1.α0.toModel
  let y := s.α1.toModel
  line k 3 (cosetDom3 (logSize k) (leaves k)) (cosetRep3 (logSize k) (leaves k))
    (fold₂ k (word k D s.s1.entry.root) x y) α ∨
  scStepBad (candidates k D s.s1.entry.root)
    (fun P => foldFirst y (foldFirst x (polyTable (m+3) P))) s.wt2 s.claim2 a.toModel b.toModel α

def Clean (u : InterSc3State m) : Prop :=
  let a := u.s2.s1
  let b := u.s2
  ¬test₁ k D a.entry a.c0_0 a.c2_0 a.α0.toModel ∧
  ¬test₂ k D a b.c0_1 b.c2_1 b.α1.toModel ∧
  ¬test₃ k D b u.c0_2 u.c2_2 u.α2.toModel

/-- The entry polynomial is a candidate in the same database that
authenticates the supplied root, with arbitrary weight and claim. -/
def Open (e : RoundEntryState m) :=
  ∃ P ∈ candidates k D e.root, e.claim = whirClaimSum e.wt (polyTable m P)

abbrev Leaf := Fin (2 ^ leaves k)
abbrev Queries := Fin (count k) → Leaf k
def point := cosetDom3Pt (logSize k) (leaves k)

/-- This form also applies to k=4, with an eight-variable terminal
polynomial, if a separate terminal argument supplies its truth. -/
def Folded (u : InterSc3State m) :=
  ∃ (P : Fp5Model[X]) (B : Finset (Leaf k)), P.degree < ((stage k).cert.d/8 : ℕ) ∧
    (stage k).cert.thrLo ≤ 8*B.card ∧
    (∀ j ∈ B, thirdWord k D u (point k j) = P.eval (point k j)) ∧
    u.claim3 = whirClaimSum u.wt3 (polyTable m P)

end Cryptix.CertiAkita.BlindedHop.Weighted.Inter
