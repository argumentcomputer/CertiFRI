import CryptixProofs.CertiAkita.V7TensorHistoryRead

/-!
# Equal tensor histories determine the same opening test inputs

The first four parents recover the shard header, preamble, pin
point and stage-two root. The fifth carries the quotient root.
The sixth fixes both the values and the digest used to recover ζ.
Merkle responses always come from the common complement.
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
namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {G : Side sys extra}

variable (u : Witness sys extra b vk outside G)

attribute [local irreducible] Physical.challenger

theorem zeta :
    PrefixChain.prior sys extra outside 6 (priorSide sys extra G) 5 (prev sys extra u.x6) =
      some (DrawPins.main (Profile.capped sys) vk u.a u.H 0 u.π).zeta.toModel := by
  have h := MainDraw.zeta u.T (Profile.capped sys) vk u.a 0 u.π u.safe u.loaded.nonempty
  rw [u.fifth_digest] at h
  rw [←Wide.prior_eq sys extra G u.F outside (by decide : 5 ≠ (6:UInt64)),
    PrefixChain.prior_eq _ _ _ _ _ (lanes sys extra u.F) (by decide),transcript_eq,
    x6,sixth,put_prev]
  exact h

theorem info :
    PrefixChain.decode sys extra vk outside 6 (priorSide sys extra G)
      (x₁ sys extra vk u.a 6 u.side) (x₂ sys extra vk u.a 6 u.side u.short)
      (x₃ sys extra vk outside u.a 6 u.side u.short)
      (x₄ sys extra vk outside u.a 6 u.side u.short) =
    some (PrefixChain.info sys extra vk outside u.a u.full u.hdr u.π) := by
  have h := u.loaded.decode u.conditions.fixed (by decide) (by decide) (by decide)
  rw [side,short,decode_eq,Wide.split] at h
  exact h

variable (v : Witness sys extra b vk outside G) (policy : Interpret)

theorem rows_eq (pre : u.a.batch.preamble = v.a.batch.preamble) : u.com policy = v.com policy := by
  rw [com,com,rows,rows,pre,←tree_eq sys extra outside u.full,←tree_eq sys extra outside v.full]
  simp only [full,world,Restriction.outside_merge]

attribute [local irreducible] DrawPins.main DrawPins.first

theorem unique (h : u.log = v.log) :
    u.f.shape = v.f.shape ∧ (view u.f).raw 0 = (view v.f).raw 0 ∧
      u.com policy = v.com policy := by
  simp only [log,List.cons.injEq,and_true] at h
  obtain ⟨h6,h5,h4,h3,h2,h1⟩ := h
  have a := u.info
  rw [h1,h2,h3,h4,v.info,Option.some.injEq] at a
  have a := a.symm
  have hdr : u.hdr = v.hdr := congrArg (fun x => x.2.hdr) a
  have stage : u.π.stage2Commit = v.π.stage2Commit := congrArg (fun x => x.2.stage2) a
  have z : DrawPins.first (Profile.capped sys) vk u.a u.H =
      DrawPins.first (Profile.capped sys) vk v.a v.H := congrArg (fun x => x.2.z) a
  have value := u.zeta
  rw [h6,v.zeta,Option.some.injEq] at value
  have ζ := V7Sample.model.injective value.symm
  have fifthEq := congrArg (parent sys extra) h5
  rw [u.fifth,v.fifth] at fifthEq
  have q := MainDraw.zeta_inj (Physical.Key.absorb.inj fifthEq).2.2
  have sixthEq := congrArg (parent sys extra) h6
  rw [u.sixth_key,v.sixth_key] at sixthEq
  have vals := RecoverTensor.valuesBytes_injective (Physical.Key.absorb.inj sixthEq).2.2
  have right := v.hh
  rw [←hdr] at right
  obtain ⟨sh,_,pts,rts,_⟩ :=
    RecoverLayout.layout u.conditions.fixed u.yes u.hh u.hp v.yes right v.hp stage q z ζ
  refine ⟨sh,?_,u.rows_eq v policy (congrArg Prod.fst a)⟩
  change u.f.points = v.f.points at pts
  change u.f.roots = v.f.roots at rts
  simp only [view,messagesMulti,ite_true,pts,rts,vals]

end Witness
end Cryptix.CertiAkita.V7.Recovery.Wide
