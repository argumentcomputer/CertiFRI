import CryptixProofs.CertiAkita.V7PcsStepEvents
import CryptixProofs.CertiAkita.V7MainScore
import CryptixProofs.CertiAkita.V7PcsPartLaw
import Mathlib.Tactic.DeriveFintype

/-!
# A unique charge for each failed opening

When several conditions hold at once, use the first in the displayed
order. A fold or final query is charged only if the sampled input rows
and FRI sibling rows both agree with the proposed committed rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsPart

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open WireHash (Reply Right Table)
open PcsStep (Run)
open DrawPins (Rows)
open PrefixPrice (physical rows Interpret)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

inductive Site where
  | input | fri | tensor | fold | queries
  deriving DecidableEq, Fintype

variable (u : Run) (com : Rows) (θ : ℝ)

def cause : Site :=
  if u.InputFault com then .input
  else if u.FriFault com then .fri
  else if u.TensorMiss com θ then .tensor
  else if u.FoldMiss com θ then .fold
  else .queries

def evidence : Site → Prop
  | .input => u.InputFault com
  | .fri => ¬u.InputFault com ∧ u.FriFault com
  | .tensor => ¬u.InputFault com ∧ ¬u.FriFault com ∧ u.TensorMiss com θ
  | .fold => ¬u.InputFault com ∧ ¬u.FriFault com ∧ ¬u.TensorMiss com θ ∧ u.FoldMiss com θ
  | .queries => ¬u.InputFault com ∧ ¬u.FriFault com ∧ ¬u.TensorMiss com θ ∧
      ¬u.FoldMiss com θ ∧ u.QueryMiss com θ

theorem classify (h : u.Residual com θ) : evidence u com θ (cause u com θ) := by
  unfold cause
  split
  · exact ‹u.InputFault com›
  rename_i hi
  split
  · exact ⟨hi,‹u.FriFault com›⟩
  rename_i hf
  split
  · exact ⟨hi,hf,‹u.TensorMiss com θ›⟩
  rename_i ht
  split
  · exact ⟨hi,hf,ht,‹u.FoldMiss com θ›⟩
  rename_i hd
  exact ⟨hi,hf,ht,hd,((((h.2.resolve_left hi).resolve_left hf).resolve_left ht).resolve_left hd)⟩

end Cryptix.CertiAkita.V7.PcsPart
