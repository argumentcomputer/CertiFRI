import CryptixProofs.CertiAkita.V7RecordAgreement
import CryptixProofs.CertiAkita.V7RecordEnd

/-!
# Recover all intermediate digests from the next recorded keys

In the zero-fold case the terminal key itself holds the tensor
digest. In every other case the next commitment stores it. The
same argument recovers each fold digest, including the last one.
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

structure Same : Prop where
  endEq : u.endKey = v.endKey
  entry : ∀ i < k.val, u.entry i = v.entry i
  common : Common u v

theorem same (h : u.log = v.log) : Same u v := by
  obtain ⟨he,h⟩ := List.cons.inj h
  have len : (u.entries k.val).length = (v.entries k.val).length := by simp [entries]
  have bodies := List.append_inj_left h len
  refine ⟨he,?_,u.common v (List.append_inj_right h len)⟩
  rw [entries,entries,List.reverse_inj,List.map_inj_left] at bodies
  exact fun _ hi => bodies _ (List.mem_range.mpr hi)

variable {u v} (eq : Same u v)
include eq

theorem Same.digests {i : ℕ} (hi : i ≤ k.val) : u.digest i = v.digest i := by
  apply ofP3Digest_injective
  rcases lt_or_eq_of_le hi with lt|rfl
  · rw [←u.pred,←v.pred,eq.entry i lt]
  · rw [←u.endPred,←v.endPred,eq.endEq]

theorem Same.commits (endU : u.AtEnd) (endV : v.AtEnd) :
    u.π.openingProof.commitPhaseCommits = v.π.openingProof.commitPhaseCommits := by
  have left := (shape_last _ u.shape).2.trans (u.length endU)
  have right := (shape_last _ v.shape).2.trans (v.length endV)
  refine RecoverLoop.commitments_eq
    (ws := u.π.openingProof.commitPowWitnesses) (ws' := v.π.openingProof.commitPowWitnesses)
    left right ?_
  intro i hi
  have h := congrArg (parent sys extra) (eq.entry i hi)
  rw [u.at_entry hi,v.at_entry hi] at h
  exact (Physical.Key.absorb.inj h).2.2

theorem Same.ending :
    u.π.openingProof.finalPoly = v.π.openingProof.finalPoly ∧
    u.π.openingProof.queryPowWitness = v.π.openingProof.queryPowWitness := by
  have h := congrArg (parent sys extra) eq.endEq
  rw [u.end_parent,v.end_parent,eq.common.hdr] at h
  have len : u.π.openingProof.finalPoly.size = v.π.openingProof.finalPoly.size :=
    (shape_last _ u.shape).1.trans (shape_last _ v.shape).1.symm
  exact ending_inj len (Physical.Key.absorb.inj h).2.2

attribute [local irreducible] Physical.challenger RecoverTensor.sched

theorem Same.folds (endU : u.AtEnd) (endV : v.AtEnd) : u.f.draws.betas = v.f.draws.betas := by
  rw [u.betas endU,v.betas endV,loop,loop]
  refine RecoverLoop.betas_eq u.safe u.at_six v.safe v.at_six ?_
  intro i hi
  change LookupDraw.streamAt u.T _ (u.digest (i+1)) =
    LookupDraw.streamAt v.T _ (v.digest (i+1))
  rw [eq.digests hi]
  funext j
  exact congrArg ofP3Digest (u.earlier v (target_ne k (i := 7+i) (by omega)) _ _)

theorem Same.tensor : u.f.draws.schedule = v.f.draws.schedule := by
  have left := u.at_five
  have right := v.at_five
  have safe := u.safe
  have safe' := v.safe
  rw [←u.equalT] at left safe
  rw [←v.equalT] at right safe'
  refine RecoverTensor.schedule_congr (f := u.f) (g := v.f) left right safe safe'
    u.layout.positive v.layout.positive (u.layout_eq v eq.common).1 rfl ?_ ?_
  · rw [u.equalT,v.equalT,u.sixth_digest,v.sixth_digest]
    exact eq.digests (Nat.zero_le _)
  · intro j
    rw [u.equalT,v.equalT]
    exact u.earlier v ne6 _ _

end Witness
end Cryptix.CertiAkita.V7.Recovery
