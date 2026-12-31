import CryptixProofs.CertiAkita.V7FoldHistoryRead
import CryptixProofs.CertiAkita.V7RecordAgreement

/-!
# The information available before a selected fold challenge

Equal logs imply equality of the opening message, the selected
commitment and the tensor challenge. For fold zero the current
commitment itself carries the digest of the preceding tensor input.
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

structure FoldSame : Prop where
  entry : ∀ i ≤ k.val, u.entry i = v.entry i
  common : Common u v

theorem fold_same (h : u.foldLog = v.foldLog) : FoldSame u v := by
  obtain ⟨now,rest⟩ := List.cons.inj h
  have len : (u.entries k.val).length = (v.entries k.val).length := by simp [entries]
  have before := List.append_inj_left rest len
  rw [entries,entries,List.reverse_inj,List.map_inj_left] at before
  refine ⟨?_,u.common v (List.append_inj_right rest len)⟩
  intro i hi
  rcases lt_or_eq_of_le hi with lt|rfl
  · exact before _ (List.mem_range.mpr lt)
  · exact now

variable {u v} (same : FoldSame u v)
include same

theorem FoldSame.sixth : u.d6 = v.d6 := by
  have h := congrArg (prev sys extra) (same.entry 0 (Nat.zero_le _))
  rw [u.pred,v.pred] at h
  exact ofP3Digest_injective h

theorem FoldSame.root :
    u.f.π.openingProof.commitPhaseCommits.getD k.val default =
      v.f.π.openingProof.commitPhaseCommits.getD k.val default := by
  have h := congrArg (parent sys extra) (same.entry k.val le_rfl)
  rw [u.at_index (by omega),v.at_index (by omega)] at h
  exact RecoverLoop.msg_inj (Physical.Key.absorb.inj h).2.2

theorem FoldSame.opening : (view u.f).raw 0 = (view v.f).raw 0 := by
  obtain ⟨_,_,pt,rt⟩ := u.layout_eq v same.common
  simp only [view,messagesMulti,ite_true,pt,rt,same.common.values]

theorem FoldSame.commit (hi : k.val < u.f.arities.length) :
    (view u.f).raw (k.val+1) = (view v.f).raw (k.val+1) := by
  have hv : k.val < v.f.arities.length := hi.trans_eq
    (congrArg List.length (u.layout_eq v same.common).2.1)
  simp only [view,messagesMulti,Nat.succ_ne_zero,ite_false,Nat.succ_le_iff,hi,hv,
    ite_true,Nat.add_sub_cancel,u.admits.2.2.1,v.admits.2.2.1,same.root]

attribute [local irreducible] Physical.challenger RecoverTensor.sched

theorem FoldSame.tensor : u.f.draws.schedule = v.f.draws.schedule := by
  have left := u.at_five
  have right := v.at_five
  have safe := u.safe
  have safe' := v.safe
  rw [←u.equalT] at left safe
  rw [←v.equalT] at right safe'
  refine RecoverTensor.schedule_congr (f := u.f) (g := v.f) left right safe safe'
    u.layout.positive v.layout.positive (u.layout_eq v same.common).1 rfl ?_ ?_
  · rw [u.equalT,v.equalT,u.sixth_digest,v.sixth_digest]
    exact same.sixth
  · intro j
    rw [u.equalT,v.equalT]
    exact u.earlier v ne6 _ _

end Witness
end Cryptix.CertiAkita.V7.Recovery
