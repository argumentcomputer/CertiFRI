import CryptixProofs.CertiAkita.V7RecordBook

/-!
# The physical input at a selected FRI fold

The measured proof specifies six common absorptions and the
commitments through the selected fold. The final digest locates
the 41 counter responses from which the verifier reads β at that
fold. The number of subsequent commitments is unrestricted.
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

variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)
    (k : Fin 33) (G : Side sys extra (target k)) (a : Sponge.Attempt) (π : Shard)

def foldSteps : Chain.Steps (Parent sys extra) :=
  initial sys extra vk outside k G a π ++ (List.range k.val).map (commit sys extra π) ++
    [commit sys extra π k.val]

theorem foldSteps_length :
    (foldSteps sys extra vk outside k G a π).length = 7+k.val := by
  simp only [foldSteps,List.length_append,List.length_map,List.length_range,initial,List.length_cons,
    List.length_nil]
  omega

theorem foldCopies :
    Chain.copied (prev sys extra) (foldSteps sys extra vk outside k G a π) := by
  intro g mem d
  simp only [foldSteps,List.mem_append,List.mem_map,initial,List.mem_cons,List.not_mem_nil,
    or_false] at mem
  rcases mem with ((rfl|rfl|rfl|rfl|rfl|rfl)|⟨i,_,rfl⟩)|rfl <;> exact put_prev ..

namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

def foldLog := u.entry k.val :: (u.entries k.val ++ u.head)

theorem fold_recorded :
    Chain.book u.F (foldSteps sys extra vk outside k G u.a u.π)
      [] (G (seed sys extra (target k))) = (u.foldLog,u.F (.inl (u.entry k.val))) := by
  rw [foldSteps,book_append,book_append,u.start]
  dsimp only
  rw [u.middle le_rfl]
  rfl

theorem fold_digest :
    u.digest (k.val+1) = toP3Digest (u.F (.inl (u.entry k.val))) := by
  have h := PrefixChain.on_image sys extra (target k) outside G u.F (.inl (u.entry k.val))
  change u.T (parent sys extra (u.entry k.val)) = _ at h
  rw [u.at_index (by omega)] at h
  rw [digest,RecoverLoop.state_next,h]

attribute [local irreducible] Physical.challenger RecoverTensor.sched

theorem full_betas :
    u.f.draws.betas =
    (commitPhase (Physical.challenger u.T) 0 u.π.openingProof.commitPhaseCommits
      u.π.openingProof.commitPowWitnesses u.f.arities.length (RecoverTensor.sched u.f).2).1 := by
  change (Tail.last u.f).1 = _
  rw [RecoverTensor.last_eq,u.equalT,u.admits.2.2.1]
  rfl

theorem fold_field (hi : k.val < u.f.arities.length) :
    PrefixChain.field (fun i => u.F (.inr (((),u.F (.inl (u.entry k.val))),i))) =
      some ((u.f.actual u.shape).β k.val) := by
  have raw := RecoverLoop.read u.safe u.at_six u.π.openingProof.commitPhaseCommits
    u.π.openingProof.commitPowWitnesses u.f.arities.length hi
  rw [←u.full_betas] at raw
  change OpeningDraw.read (LookupDraw.streamAt u.T (target k) (u.digest (k.val+1))) =
    some (u.f.draws.betas.getD k.val 0).toModel at raw
  rw [u.fold_digest,OpeningDraw.read,T,PrefixChain.short] at raw
  exact raw

end Witness
end Cryptix.CertiAkita.V7.Recovery
