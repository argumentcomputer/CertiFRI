import CryptixProofs.CertiAkita.V7TensorHistoryWitness

/-!
# Reading the tensor stream selected by the actual frame

The first six parents are chosen using the proof output and the
fixed complement. The final response matches all 1,280 counter
addresses on the physical tensor stream.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery.Wide

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent prev Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)

variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)
    (G : Side sys extra) (a : Sponge.Attempt) (π : Shard)

def steps : Chain.Steps (Parent sys extra) :=
  [PrefixChain.first sys extra vk a,PrefixChain.second sys extra a,
    PrefixChain.third sys extra outside 6 (priorSide sys extra G),
    PrefixChain.fourth sys extra outside a 6 (priorSide sys extra G),
    PrefixChain.fifth sys extra a,sixth sys extra a π]

theorem steps_length : (steps sys extra vk outside G a π).length = 6 := rfl

theorem copies : Chain.copied (prev sys extra) (steps sys extra vk outside G a π) := by
  intro g mem d
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact put_prev ..

namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {G : Side sys extra}

variable (u : Witness sys extra b vk outside G)

attribute [local irreducible] Physical.challenger

theorem recorded :
    Chain.book u.F (steps sys extra vk outside G u.a u.π)
      [] (G (seed sys extra)) = (u.log,u.F (.inl u.x6)) := by
  rw [steps,←third_eq sys extra G u.F outside,←fourth_eq sys extra G u.F outside,
    ←side_seed sys extra G u.F]
  rfl

theorem fifth :
    parent sys extra u.x5 = MainDraw.zetaKey u.T (Profile.capped sys) vk u.a 0 u.π := by
  have h := u.loaded.fourth_digest (by decide) (by decide)
  rw [side,short,transcript_eq] at h
  rw [x5,PrefixChain.fifth,u.hp,Option.map_some,Option.getD_some,
    put_parent _ _ _ (PrefixChain.fifth_fits ..),MainDraw.zetaKey,T,h]
  rfl

theorem fifth_digest :
    u.T (MainDraw.zetaKey u.T (Profile.capped sys) vk u.a 0 u.π) = u.d5 := by
  rw [←u.fifth]
  exact on_image sys extra outside G u.F (.inl u.x5)

theorem at_five : LookupDraw.Phase u.T u.f.state 5 u.d5 ByteArray.empty := by
  have h := MainDraw.after_zeta u.T (Profile.capped sys) vk u.a 0 u.π u.safe u.loaded.nonempty
  rw [u.fifth_digest] at h
  exact h

theorem sixth_key :
    parent sys extra u.x6 = RecoverTensor.key u.f u.d5 := by
  rw [x6,sixth,put_parent _ _ _ u.value_fits,u.value_bytes]
  rfl

theorem sixth_digest : u.T (RecoverTensor.key u.f u.d5) = u.d6 := by
  rw [←u.sixth_key]
  exact on_image sys extra outside G u.F (.inl u.x6)

theorem equalT : RecoverTensor.T u.f = u.T := rfl

theorem row_eq :
    RecoverTensor.first1280 (RecoverTensor.stream u.f u.d5) =
      fun i => u.F (.inr (((),u.F (.inl u.x6)),i)) := by
  funext i
  rw [RecoverTensor.first1280,RecoverTensor.stream,u.equalT,u.sixth_digest]
  have h := on_image sys extra outside G u.F (.inr (((),u.F (.inl u.x6)),i))
  exact (congrArg ofP3Digest h).trans (ofP3Digest_toP3Digest _)

end Witness
end Cryptix.CertiAkita.V7.Recovery.Wide
