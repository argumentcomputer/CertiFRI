import CryptixProofs.CertiAkita.V7RecordHead

/-!
# β, γ, α, ζ and the tensor input in a terminal history

For every fold count the terminal counter round is at least seven.
In particular no earlier squeeze value has to be guessed or supplied
by the measured output. The fifth digest is visible in the sixth key.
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

open PrefixChain (prior)
open LookupDraw (Phase)
attribute [local irreducible] Physical.challenger

theorem ne2 : 2 ≠ target k := target_ne k (i := 2) (by omega)
theorem ne3 : 3 ≠ target k := target_ne k (i := 3) (by omega)
theorem ne5 : 5 ≠ target k := target_ne k (i := 5) (by omega)
theorem ne6 : 6 ≠ target k := target_ne k (i := 6) (by omega)

theorem fifth :
    parent sys extra u.x5 = MainDraw.zetaKey u.T (Profile.capped sys) vk u.a 0 u.π := by
  rw [x5,PrefixChain.fifth,u.load.proof,Option.map_some,Option.getD_some,
    put_parent _ _ _ (PrefixChain.fifth_fits ..),MainDraw.zetaKey,T,
    u.load.fourth_digest ne2 ne3]
  rfl

theorem fifth_digest :
    u.T (MainDraw.zetaKey u.T (Profile.capped sys) vk u.a 0 u.π) = u.d5 := by
  rw [← u.fifth]
  exact PrefixChain.on_image sys extra _ outside G u.F (.inl _)

theorem at_five : Phase u.T u.f.state 5 u.d5 ByteArray.empty := by
  have h := MainDraw.after_zeta u.T (Profile.capped sys) vk u.a 0 u.π u.safe u.load.nonempty
  rw [u.fifth_digest] at h
  exact h

theorem sixth_key :
    parent sys extra u.x6 = RecoverTensor.key u.f u.d5 := by
  rw [x6,sixth,put_parent _ _ _ u.value_fits,u.value_bytes]
  rfl

theorem sixth_digest : u.T (RecoverTensor.key u.f u.d5) = u.d6 := by
  rw [←u.sixth_key]
  exact PrefixChain.on_image sys extra _ outside G u.F (.inl _)

theorem equalT : RecoverTensor.T u.f = u.T := rfl

theorem at_six :
    Phase u.T (RecoverTensor.sched u.f).2 6 u.d6 ByteArray.empty := by
  have h := u.at_five
  have safe := u.safe
  rw [←u.equalT] at h safe
  have go := RecoverTensor.after_tensor (f := u.f) (d := u.d5) h safe u.layout.positive
    u.layout.tensor
  rw [u.equalT,u.sixth_digest] at go
  exact go

theorem zeta :
    prior sys extra outside (target k) G 5 (prev sys extra u.x6) =
      some (DrawPins.main (Profile.capped sys) vk u.a u.H 0 u.π).zeta.toModel := by
  have h := MainDraw.zeta u.T (Profile.capped sys) vk u.a 0 u.π u.safe u.load.nonempty
  rw [u.fifth_digest] at h
  rw [PrefixChain.prior_eq _ _ _ _ _ u.F ne5,x6,sixth,put_prev]
  exact h

theorem info :
    PrefixChain.decode sys extra vk outside (target k) G
      (x₁ sys extra vk u.a _ G) (x₂ sys extra vk u.a _ G u.F)
      (x₃ sys extra vk outside u.a _ G u.F) (x₄ sys extra vk outside u.a _ G u.F) =
    some (PrefixChain.info sys extra vk outside u.a u.full u.hdr u.π) :=
  u.load.decode u.fixed (target_ne k (i := 1) (by omega)) ne2 ne3

end Witness
end Cryptix.CertiAkita.V7.Recovery
