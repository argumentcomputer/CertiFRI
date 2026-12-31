import CryptixProofs.CertiAkita.V7MainRateSampled

/-!
# Local row equations for the variable-arity PCS

The verifier has sampled indices and reconstructed complete sibling
rows. Its input and FRI row obligations are stated directly against
the proposed committed rows, at the queried indices only. No global
log, collision-free oracle or correctness of unopened rows is assumed.

The arithmetic follows `Compiled.MultiParams.queryAcceptsMulti_of_outcome_tensor`,
replacing its Merkle log argument by these local equations.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsStep

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle Oracle.MerkleRO PcsRbr

open Compiled (MultiParams MultiProof placeRowMultiM_self shiftRight_lt_two_pow)

structure Run where
  P : MultiParams Fp5Model
  W : ℕ
  M : ℕ
  coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W
  pf : MultiProof Fp5Model Digest64 P.batches P.queries
  msg : ℕ → Compiled.Msg Fp5Model Digest64 P.batches
  r : TensorChal Fp5Model W M
  β : ℕ → Fp5Model
  idx : Fin P.queries → ℕ

namespace Run

variable (u : Run) (com : Rows)

/-- The statement and all round words are read against one table. -/
def input := pcsInputTensor u.P.shift u.coord (u.P.claims (u.msg 0) com) u.r

def word (j : ℕ) := (u.P.read (j + 1) (u.msg (j + 1)) com).word

def point (t : Fin u.P.queries) := pointOfIndex u.P.ω u.P.n u.P.n (u.idx t)

def row (i : ℕ) (t : Fin u.P.queries) :=
  u.P.commitRowTensor u.W u.M u.coord u.pf (u.msg 0) u.r u.β (u.idx t) t i

/-- Only a matrix and a row which actually feed a claimed opening can trigger this. -/
def InputFault : Prop :=
  ∃ (t : Fin u.P.queries) (j : ℕ) (_ : j ≤ u.P.rounds) (k : Fin (u.P.numClaims j)),
    let slot := u.P.slot j k
    com ((u.msg 0).inputRoots slot.batch) (u.P.dims slot.batch) slot.matrix
      (u.idx t >>> u.P.cum j) ≠ (u.pf.inputRows slot.batch t)[slot.matrix]?

/-- The FRI leaf encodes all siblings, including the reconstructed entry. -/
def FriFault : Prop :=
  ∃ (t : Fin u.P.queries) (i : ℕ) (_ : i < u.P.rounds),
    com (u.msg (i+1)).commitRoot (u.P.commitDims i) 0 (u.idx t >>> u.P.cum (i+1)) ≠
      some (u.P.encRow (u.row i t))

def Final : Prop :=
  u.P.FinalCheckTensor u.W u.M u.coord u.pf u.msg u.r u.β u.idx

theorem codeword :
    IsCodeword (u.P.ldt.domain u.P.rounds) (u.P.ldt.degree u.P.rounds) (u.word com u.P.rounds) := by
  rw [word,u.P.read_word_last]
  exact u.P.isCodeword_finalWord _

theorem reduced (ok : ¬u.InputFault com) {t : Fin u.P.queries}
    (range : u.idx t < 2 ^ u.P.n) {j : ℕ} (hj : j ≤ u.P.rounds) :
    u.input com j (pointOfIndex u.P.ω u.P.n (u.P.n - u.P.cum j) (u.idx t >>> u.P.cum j)) =
      u.P.reducedTensor u.W u.M u.coord (u.msg 0) (u.P.opened u.pf t) u.r (u.idx t) j := by
  unfold input pcsInputTensor PcsRbr.reducedOpeningTensor MultiParams.reducedTensor quotientAt
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [u.P.claims_f_apply _ _ k (shiftRight_lt_two_pow range (u.P.cum_le_n j))]
  have h : com ((u.msg 0).inputRoots (u.P.slot j k).batch) (u.P.dims (u.P.slot j k).batch)
      (u.P.slot j k).matrix (u.idx t >>> u.P.cum j) =
      (u.pf.inputRows (u.P.slot j k).batch t)[(u.P.slot j k).matrix]? := by
    by_contra neq
    exact ok ⟨t,j,hj,k,neq⟩
  rw [h]
  rfl

private theorem child_index {a c n idx r : ℕ} (size : c + a ≤ n) (range : idx < 2^n)
    (hr : r < 2^a) :
    (idx >>> (c + a)) * 2^a + r < 2^(n - c) := by
  have h := Nat.mul_le_mul_right (2^a) (shiftRight_lt_two_pow range size)
  rw [← pow_add,show n - (c + a) + a = n - c by omega,Nat.succ_mul] at h
  omega

theorem round (ok : ¬u.FriFault com) {t : Fin u.P.queries} (range : u.idx t < 2^u.P.n)
    {i : ℕ} (hi : i < u.P.rounds) :
    let x := pointOfIndex u.P.ω u.P.n (u.P.n - u.P.cum i) (u.idx t >>> u.P.cum i)
    u.word com i x = u.P.foldedTensor u.W u.M u.coord u.pf (u.msg 0) u.r u.β (u.idx t) t i ∧
      foldAtPow (u.P.ldt.zeta i) (2 ^ u.P.logArity i) (u.word com i) (u.β i) x =
        foldRowMultiM u.P.ω u.P.n (u.P.logArity i) (u.P.cum i)
          (u.idx t >>> (u.P.cum i + u.P.logArity i)) (u.β i) (u.row i t) := by
  intro x
  set a := u.P.logArity i
  set c := u.P.cum i
  set g := u.idx t >>> (c+a)
  have ha : 0 < a := u.P.logArity_pos hi
  have size : c + a ≤ u.P.n := (u.P.cum_succ hi) ▸ u.P.cum_le_n (i+1)
  have atRow : com (u.msg (i+1)).commitRoot (u.P.commitDims i) 0 g =
      some (u.P.encRow (u.row i t)) := by
    dsimp only [g,c,a]
    rw [← u.P.cum_succ hi]
    by_contra neq
    exact ok ⟨t,i,hi,neq⟩
  have div : (u.idx t >>> c) / 2^a = g := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add]
  have child : ∀ r < 2^a, (u.row i t).getD r 0 =
      u.word com i (pointOfIndex u.P.ω u.P.n (u.P.n - c) (g * 2^a + r)) := by
    intro r hr
    rw [word,u.P.read_word_of_lt hi,u.P.commitWord_apply i _ (child_index size range hr)]
    rw [Nat.mul_comm g, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero g,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr, atRow, u.P.entryDec_encRow_getD]
  constructor
  · dsimp only [x]
    rw [word,u.P.read_word_of_lt hi,u.P.commitWord_apply i _ (shiftRight_lt_two_pow range
      (u.P.cum_le_n i)),div,atRow,u.P.entryDec_encRow_getD]
    exact placeRowMultiM_self (Nat.mod_lt _ (Nat.two_pow_pos _)) _ _
  · rw [foldRowMultiM_eq_foldAtPow u.P.prim ha size _ _ _ child]
    have primitive : IsPrimitiveRoot (u.P.ω ^ 2 ^ (u.P.n - a)) (2 ^ a) :=
      Domain.isPrimitiveRoot_generator u.P.prim (by omega)
    have ne : x ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (u.P.prim.ne_zero (by positivity)))
    refine foldAtPow_eq_of_pow_eq primitive (Nat.two_pow_pos a) _ _ ne ?_
    dsimp only [x]
    rw [pointOfIndex_pow_two_pow u.P.prim (by omega) (by omega),
        pointOfIndex_pow_two_pow u.P.prim (by omega) (by omega),
        ← Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (g * 2^a),Nat.mul_div_cancel _ (Nat.two_pow_pos a)]

end Run

end Cryptix.CertiAkita.V7.PcsStep
