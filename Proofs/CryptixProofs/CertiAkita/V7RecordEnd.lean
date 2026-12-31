import CryptixProofs.CertiAkita.V7RecordPath

/-!
# The final address reached after any number of physical folds

After each zero-difficulty commitment the sampled state has an empty
observation buffer. The last key therefore consists of the last digest,
the fixed-length polynomial, the log arities and the query witness.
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

open LookupDraw (Phase)
open RecoverTensor (sched)
attribute [local irreducible] Physical.challenger sched

def loop := commitPhase (Physical.challenger u.T) 0
  u.π.openingProof.commitPhaseCommits u.π.openingProof.commitPowWitnesses
  k.val (sched u.f).2

variable (e : u.AtEnd)
include e

theorem loop_eq : Tail.last u.f = u.loop := by
  rw [RecoverTensor.last_eq,u.equalT,u.admits.2.2.1,u.length e]
  rfl

theorem betas : u.f.draws.betas = u.loop.1 := by rw [←u.loop_eq e]; rfl

theorem final_phase :
    Phase u.T (Tail.last u.f).2.2 (6+k.val:ℕ).toUInt64 (u.digest k.val) ByteArray.empty := by
  rw [u.loop_eq e]
  exact RecoverLoop.phase u.safe u.at_six _ _ _

theorem final_key :
    Tail.Words.key (Tail.last u.f).2.2 u.f.arities u.f.π.openingProof.finalPoly
      u.f.π.openingProof.queryPowWitness = parent sys extra u.endKey := by
  have m := u.final_phase e
  rw [u.end_parent,Tail.Words.key,Tail.Words.pending,m.current,m.state,m.message,
    ByteArray.empty_append,u.schedule,RecoverLoop.advance]
  rfl

theorem address :
    Tail.address u.f = (target k,toP3Digest (u.F (.inl u.endKey))) := by
  rw [Tail.address]
  dsimp only
  rw [u.final_key e,(u.final_phase e).current,RecoverLoop.advance]
  have label := PrefixChain.on_image sys extra (target k) outside G u.F (.inl u.endKey)
  change u.T (parent sys extra u.endKey) = _ at label
  change (target k, RecoverTensor.T u.f (parent sys extra u.endKey)) = _
  rw [u.equalT,label]

theorem blocks :
    Tail.blocks u.f = Tail.take (fun i => u.F (.inr (((),u.F (.inl u.endKey)),i))) := by
  change Tail.Words.row u.T (Tail.address u.f).1 (Tail.address u.f).2 = _
  rw [u.address e]
  exact Tail.counter outside G u.F _

end Witness
end Cryptix.CertiAkita.V7.Recovery
