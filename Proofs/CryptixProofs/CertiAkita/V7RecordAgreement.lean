import CryptixProofs.CertiAkita.V7RecordPath

/-!
# The recorded head uniquely fixes the query geometry

Both executions have the same frozen complement but may differ on
all the selected parent and terminal keys. Reading actual labels
recovers every input needed by the pinned layout theorem.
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

theorem earlier {r : UInt64} (ne : r ≠ target k) (d : Digest64) (i : UInt64) :
    u.T (.squeeze r d i) = v.T (.squeeze r d i) :=
  (PrefixChain.other sys extra _ outside G u.F ne d i).symm.trans
    (PrefixChain.other sys extra _ outside G v.F ne d i)

theorem rows_eq (policy : Interpret) (same : u.a.batch.preamble = v.a.batch.preamble) :
    rows sys extra outside policy u.a u.full = rows sys extra outside policy v.a v.full := by
  rw [rows,rows,same,←PrefixPrice.other_tree _ _ _ (target k),
    ←PrefixPrice.other_tree _ _ _ (target k) v.full]
  simp only [full,world,Restriction.outside_merge]

attribute [local irreducible] DrawPins.main DrawPins.first

structure Common : Prop where
  pre : u.a.batch.preamble = v.a.batch.preamble
  hdr : u.hdr = v.hdr
  stage : u.π.stage2Commit = v.π.stage2Commit
  quotient : u.π.quotientCommit = v.π.quotientCommit
  z : DrawPins.first (Profile.capped sys) vk u.a u.H =
    DrawPins.first (Profile.capped sys) vk v.a v.H
  ζ : (DrawPins.main (Profile.capped sys) vk u.a u.H 0 u.π).zeta =
    (DrawPins.main (Profile.capped sys) vk v.a v.H 0 v.π).zeta
  values : u.f.values = v.f.values

theorem common (same : u.head = v.head) : Common u v := by
  simp only [head,List.cons.injEq,and_true] at same
  obtain ⟨h6,h5,h4,h3,h2,h1⟩ := same
  have a := u.info
  rw [h1,h2,h3,h4,v.info,Option.some.injEq] at a
  have a := a.symm
  have value := u.zeta
  rw [h6,v.zeta,Option.some.injEq] at value
  have z := V7Sample.model.injective value.symm
  have fifthEq := congrArg (parent sys extra) h5
  rw [u.fifth,v.fifth] at fifthEq
  have q := MainDraw.zeta_inj (Physical.Key.absorb.inj fifthEq).2.2
  have sixthEq := congrArg (parent sys extra) h6
  rw [u.sixth_key,v.sixth_key] at sixthEq
  have vals := RecoverTensor.valuesBytes_injective (Physical.Key.absorb.inj sixthEq).2.2
  exact ⟨congrArg Prod.fst a,congrArg (fun x => x.2.hdr) a,
    congrArg (fun x => x.2.stage2) a,q,congrArg (fun x => x.2.z) a,z,vals⟩

theorem layout_eq (h : Common u v) :
    u.f.shape = v.f.shape ∧ u.f.arities = v.f.arities ∧
      u.f.points = v.f.points ∧ u.f.roots = v.f.roots := by
  have right := v.load.head
  rw [←h.hdr] at right
  obtain ⟨ha,hb,hc,hd,_⟩ := RecoverLayout.layout u.fixed u.yes u.load.head u.load.proof
    v.yes right v.load.proof h.stage h.quotient h.z h.ζ
  exact ⟨ha,hb,hc,hd⟩

end Witness
end Cryptix.CertiAkita.V7.Recovery
