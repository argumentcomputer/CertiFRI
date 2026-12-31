import CryptixProofs.CertiAkita.WeightedQueryRate
import CryptixProofs.CertiAkita.WeightedPeelShift
import CryptixProofs.CertiAkita.WeightedFoldMarkerBound

/-!
# Reading the first weighted WHIR transition from a compressed database

After three sum-check draws, the next root selects the list of candidate
polynomials for round one. The two outside-domain values are committed
before the work digest determines the 123 query indices and the shift.
Read each test from its key and the preceding recorded messages.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR.Multilinear
open scoped Classical
set_option exponentiation.threshold 512

structure Third where
  word : Fp5Model → Fp5Model
  weight : (Fin 20 → Bool) → Fp5Model
  claim : Fp5Model

def finish (s : Steps.Start) (t : StepTarget) (a b c : EF) : Third :=
  ⟨foldWordStep c.toModel
      (Peel.second s.active s.rho.toModel s.gamma.toModel a.toModel b.toModel) (cosetRep3 27 24),
   foldFirst c.toModel (foldFirst b.toModel (foldFirst a.toModel s.weight)),
   (Updates.advance t.v t.a t.b c).toModel⟩

def readThird (scope : Scope) (D : Table) (st : Digest64) : Option Third := do
  let (r,prev,bytes,_) ← dbAbsorbInfo D st
  if r != 5 then failure
  let (base,step) ← Steps.readAux scope D 2 prev bytes
  let [c,b,a] ← FoldMarker.history D 3 st | none
  return finish base step a b c

structure NextRoot where
  third : Third
  root : Digest64
  x : EF
  z : EF

def readRoot (scope : Scope) (D : Table) (st : Digest64) : Option NextRoot := do
  let (r,prev,bytes,y) ← dbAbsorbInfo D st
  if r != 6 then failure
  let root ← decodeDigest64 bytes
  let third ← readThird scope D prev
  let (_,x,z) ← xofScanTwoExt5 (wordsOf y) 0
  return ⟨third,root,x,z⟩

structure ShiftInput where
  next : NextRoot
  y : EF
  t : EF

def values (D : Table) (bytes : ByteArray) : Option (EF × EF) := do
  let (d,e) ← decodeDigest64Pair bytes
  let y ← dbPreimageExt5 D .whirOod d
  let t ← dbPreimageExt5 D .whirOod e
  return (y,t)

def attach (root : Option NextRoot) (pair : Option (EF × EF)) : Option ShiftInput := do
  let next ← root
  let (y,t) ← pair
  return ⟨next,y,t⟩

def readShift (scope : Scope) (D : Table) (st : Digest64) : Option ShiftInput :=
  (dbAbsorbInfo D st).bind fun ⟨r,prev,bytes,_⟩ =>
    if r = 7 then attach (readRoot scope D prev) (values D bytes) else none

def ShiftInput.exception (s : ShiftInput) (D : Table) :=
  Peel.badLeaves (Peel.nextList D s.next.root) s.next.third.word s.next.x.toModel s.y.toModel

def ShiftInput.test (s : ShiftInput) (D : Table) : Shift :=
  Peel.ShiftBad (Peel.nextList D s.next.root) s.next.third.word s.next.third.weight
    s.next.third.claim s.next.x.toModel s.y.toModel s.next.z.toModel s.t.toModel

def ShiftInput.mark (s : ShiftInput) (D : Table) :=
  bad (s.exception D) (s.test D)

theorem ShiftInput.rate (s : ShiftInput) (D : Table) :
    FractionLE (s.mark D) (((3:ℝ)/4)/2^259) :=
  Query.rate _ _ (Peel.leaves_lt ..)
    (Peel.shift_rate _ (Peel.next_size D s.next.root) _ _ _ _ _ _ _)

inductive Branch
  | prior
  | ood (root : Digest64)
  | work (state : Digest64)

/-- All successful earlier tests use absorption numbers one through
five. The next root is absorption six. The work query uses its own tag. -/
def branch (k : WhirQromX) : Branch :=
  match absorbKeyInfoOfOpt (some k) with
  | some (r,_,bs) =>
    if r = 6 then (decodeDigest64 bs).elim .prior .ood else .prior
  | none => (powKeyInfoOfOpt (some k)).elim .prior fun p => .work p.2

def joint (scope : Scope) : Test := fun D k y =>
  match branch k with
  | .prior => FoldMarker.joint scope D k y
  | .ood root => Peel.oodAnswer (Peel.nextList D root) y
  | .work st => ∃ i, readShift scope D st = some i ∧ i.mark D y

theorem joint_rate (scope : Scope) (D : Table) (k : WhirQromX) :
    FractionLE (joint scope D k) (((3:ℝ)/4)/2^259) := by
  unfold joint
  cases branch k with
  | prior => exact FoldMarker.joint_rate scope D k
  | ood root => exact (Peel.ood_rate D root).mono_right (by norm_num)
  | work st =>
    dsimp only
    cases eq : readShift scope D st with
    | none =>
      refine (FractionLE.false.mono_right (by positivity)).mono_left ?_
      rintro _ ⟨x,h,_⟩; cases h
    | some x =>
      refine (x.rate D).mono_left ?_
      rintro y ⟨z,h,hit⟩; cases h; exact hit

theorem fold_clean {scope : Scope} {D : Table} (clean : ¬Trouble (joint scope) D) :
    ¬Trouble (FoldMarker.joint scope) D := by
  rintro (col|⟨k,y,stored,bad⟩)
  · exact clean (.inl col)
  obtain ⟨r,st,bytes,eq,_,hr⟩ := FoldMarker.mark_round_le bad
  have ne : r ≠ 6 := by intro h; subst r; exact absurd hr (by decide)
  refine clean (.inr ⟨k,y,stored,?_⟩)
  simp only [joint,branch,eq,ite_eq_right ne]
  exact bad

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
