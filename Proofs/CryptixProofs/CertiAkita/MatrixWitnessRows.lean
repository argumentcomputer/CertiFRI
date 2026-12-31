import CryptixProofs.CertiAkita.MatrixWitnessInputs
import CryptixProofs.CertiAkita.PairedEvents

/-!
# Postprocessing the two accepted rows

The deterministic function takes a parsed packet, the public reference
and the actual challenge answers. Disagreement of the eight B inputs
has priority. Otherwise it compares the first response, then the
second response. No witness is returned on exact row agreement.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128
open Fp128.QuadraticResponse (response)
open FirstFold (Setup BindingResidual checkRows rows_binding zCols)

def post (s : Setup) (g : Grid) (o : Proof) (h : Answers) : Option Witness :=
  let ref := CommitBinding.blocks s g
  if o.first.inputs = ref then
    let a := response g (left h)
    if o.first.z = a then
      let b := response g (right h)
      if o.second = b then none
      else some (difference .a (zCols o.second) (zCols b))
    else some (difference .a (zCols o.first.z) (zCols a))
  else some (input s o.first.inputs ref)

def Residual (s : Setup) (g : Grid) (o : Proof) (h : Answers) :=
  BindingResidual s g o.first (left h) ∨
  BindingResidual s g (again o.first o.second) (right h)

variable {s : Setup} {g : Grid} {o : Proof} {h : Answers} {r : Request}
  {p : QuadraticRoot.Point}
  (l : checkRows s (commit s g) r p o.first (left h) = true)
  (u : checkRows s (commit s g) r p (again o.first o.second) (right h) = true)

include l u

theorem post_spec :
    match post s g o h with
    | none => ¬ Residual s g o h
    | some w => Relation s w ∧ Residual s g o h := by
  have a := rows_binding s g r p o.first (left h) (valid _) l
  have b := rows_binding s g r p (again o.first o.second) (right h) (valid _) u
  unfold post
  dsimp only
  by_cases inputs : o.first.inputs = CommitBinding.blocks s g
  · rw [ite_eq_left inputs]
    by_cases z : o.first.z = response g (left h)
    · rw [ite_eq_left z]
      by_cases z' : o.second = response g (right h)
      · rw [ite_eq_left z']
        rintro ((⟨ne,_⟩|⟨_,ne,_⟩)|(⟨ne,_⟩|⟨_,ne,_⟩))
        · exact ne inputs
        · exact ne z
        · exact ne inputs
        · exact ne z'
      · rw [ite_eq_right z']
        rcases b with bad|⟨_,same⟩
        · refine ⟨?_,Or.inr bad⟩
          rcases bad with ⟨ne,_⟩|⟨_,_,mis⟩
          · exact False.elim (ne inputs)
          · exact of_response mis
        · exact False.elim (z' same)
    · rw [ite_eq_right z]
      rcases a with bad|⟨_,same⟩
      · refine ⟨?_,Or.inl bad⟩
        rcases bad with ⟨ne,_⟩|⟨_,_,mis⟩
        · exact False.elim (ne inputs)
        · exact of_response mis
      · exact False.elim (z same)
  · rw [ite_eq_right inputs]
    rcases a with bad|⟨same,_⟩
    · refine ⟨input_relation inputs ?_,Or.inl bad⟩
      obtain ⟨_,_,payload,_,_,_,_⟩ := (FirstFold.rows_iff ..).mp l
      rw [FirstFold.input_correct, ← payload, FirstFold.input_eq, CommitBinding.commit_eq]
    · exact False.elim (inputs same)

theorem post_success (bad : Residual s g o h) : Success s (post s g o h) := by
  have spec := post_spec l u
  cases e : post s g o h with
  | none => rw [e] at spec; exact False.elim (spec bad)
  | some w => rw [e] at spec; exact ⟨w,rfl,spec.1⟩

theorem post_some {w : Witness} (emit : post s g o h = some w) :
    Relation s w ∧ Residual s g o h := by
  have spec := post_spec l u
  rw [emit] at spec
  exact spec

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
