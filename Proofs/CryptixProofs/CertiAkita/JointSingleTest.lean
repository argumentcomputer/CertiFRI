import CryptixProofs.CertiAkita.JointSingle

/-!
# Controlled-swap regression checks

Use both tags with amplitudes 3/5 and 4/5. One query followed by a
swap into the measured workspace distinguishes the two branches.
The operation has a three-cycle and admits no universal blank.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.JointSingle

open Cryptix.CertiFRI.Qrom
open scoped Classical

namespace Regression

def op (y : Fin 3) : Equiv.Perm (Fin 3) :=
  if y = 0 then Equiv.refl _ else Equiv.addRight 1

example : ¬ Function.Involutive (op 1) := by
  intro h
  have ne : op 1 (op 1 0) ≠ 0 := by decide
  exact ne (h 0)

example : ¬ ∃ y, ∀ u, op u y = u := by
  rintro ⟨y,blank⟩
  exact (by decide : (1 : Fin 3) ≠ 2) ((blank 1).symm.trans (blank 2))

abbrev Small := Work Unit Unit (Fin 3) (Fin 3)

def start : QState Small := fun t =>
  if t.2.1 = 0 ∧ t.2.2 = 0 then
    Sum.elim (fun _ => 3/5) (fun _ => 4/5) t.1
  else 0

private theorem unit : IsUnitState start := by
  unfold IsUnitState sqNorm
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  norm_num [Fintype.sum_prod_type,start,Fin.sum_univ_three,norm_div]

def reveal : Equiv.Perm Small :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

def test : Prover (Unit ⊕ Unit) (Fin 3) (Fin 3) where
  init := start
  norm := unit
  step i := if i = 0 then id else permUnitary reveal
  unitary i := by
    split
    · exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
    · exact isUnitary_permUnitary _

def leftAt : Unit → Fin 3 := fun _ => 0
def rightAt : Unit → Fin 3 := fun _ => 2

private theorem measured :
    measProb (fun a => a.2.2 = 1)
      (test.step 1 (runWithOracle (Sum.elim leftAt rightAt)
        test.step (permOracleV op) test.init 1)) = 16/25 := by
  change measProb (fun a : Small => a.2.2 = 1)
    (permUnitary reveal (permUnitary (stdOraclePerm op (Sum.elim leftAt rightAt)) start)) = _
  rw [measProb,sqNorm,Fintype.sum_prod_type,Fintype.sum_sum_type]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,proj,permUnitary,reveal,stdOraclePerm,
    op,leftAt,rightAt,start,norm_div]

end Regression

open Regression

attribute [local irreducible] measProb

/-- The same nontrivial measurement after a single call to each
domain, with the actual joint prover and all registers present. -/
theorem query_test :
    let M := (simulator test () ()).left op rightAt
    measProb (fun s => s.2.2.2.2.2.2 = 1)
      (M.step 1 (runWithOracle leftAt M.step (permOracleV op) M.init 1)) = 16/25 := by
  have eq := pointwise test op () () 1 leftAt rightAt (fun w => w = 1)
  let M := (simulator test () ()).left op rightAt
  let v := M.step 1 (runWithOracle leftAt M.step (permOracleV op) M.init 1)
  let u := test.step 1 (runWithOracle (Sum.elim leftAt rightAt) test.step (permOracleV op) test.init 1)
  have congr {S : Type} [Fintype S] (p : S → Prop) (state : QState S)
      {i j : DecidablePred p} :
      @measProb S _ p i state = @measProb S _ p j state := by
    rw [Subsingleton.elim i j]
  exact (congr _ v).trans (eq.symm.trans ((congr _ u).trans measured))

example (A : Prover (Bool ⊕ Fin 2) (Fin 3) Bool)
    (P : Bool → (Bool ⊕ Fin 2 → Fin 3) → Prop) :
    probability A op 0 P =
      (simulator A false 1).probability₂ op 0
        (fun w H G => P w.2.2 (Sum.elim H G)) :=
  probability_eq A op false 1 0 P

example (A : Prover (Bool ⊕ Fin 2) (Fin 3) Bool) :
    probability A op 3 (fun w H => H (.inl w) = H (.inr 0)) =
      (simulator A false 1).probability₂ op 3 (fun w H G => H w.2.2 = G 0) :=
  probability_eq A op false 1 3 (fun w H => H (.inl w) = H (.inr 0))

end Cryptix.CertiAkita.Qrom.JointSingle
