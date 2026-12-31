import CryptixProofs.CertiAkita.V7RecordSuffix

/-!
# One query predicate for each recorded path

Measured paths and indices can vary. The terminal test still sees
identical committed input, tensor schedule, folding challenges, row
interpretation and final coefficients on the two executions.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

variable (v : Witness sys extra b vk outside k G)

variable {u v} (eq : Same u v) (eu : u.AtEnd) (ev : v.AtEnd)
include eq eu ev

theorem Same.raw :
    (view u.f).raw = (view v.f).raw := by
  obtain ⟨_,ar,pt,rt⟩ := u.layout_eq v eq.common
  have p : u.f.params = v.f.params := rfl
  have cm : u.f.π.openingProof.commitPhaseCommits = v.f.π.openingProof.commitPhaseCommits :=
    eq.commits eu ev
  have poly : u.f.π.openingProof.finalPoly = v.f.π.openingProof.finalPoly := eq.ending.1
  have grind : u.f.π.openingProof.queryPowWitness = v.f.π.openingProof.queryPowWitness :=
    eq.ending.2
  have zero := v.admits.2.2.1
  funext i
  simp only [view,messagesMulti,p,ar,pt,rt,eq.common.values,cm,poly,grind,zero,ite_true]

theorem Same.view_eq : view u.f = view v.f := by
  have geom := u.layout_eq v eq.common
  have same := eq.raw eu ev
  dsimp only [view] at same ⊢
  rw [same,geom.1,eq.tensor,eq.folds eu ev]
  rfl

theorem Same.test (policy : Interpret) (θ : ℝ) :
    (view u.f).test (rows sys extra outside policy u.a u.full) θ =
      (view v.f).test (rows sys extra outside policy v.a v.full) θ := by
  rw [eq.view_eq eu ev,u.rows_eq v policy eq.common.pre]

end Witness
end Cryptix.CertiAkita.V7.Recovery
