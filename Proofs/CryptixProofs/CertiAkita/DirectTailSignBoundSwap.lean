import CryptixProofs.CertiAkita.DirectTailSignStable
import CryptixProofs.CertiAkita.DirectTailLanes
import CryptixProofs.CertiAkita.DirectSignedMaskProblem

/-!
# Relabeling the signed lane region for the packed tail

Exchange the two personalizations PLane01 and PLane03 on the
entire finite address space, preserving every message. The same
permutation also transports the complementary oracle view and
the complete 64-byte seed used in a selected lane address.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open QuadShell (Challenge)
open SignedMask (Problem Register)
open scoped Classical

private def tags : Equiv.Perm ByteArray := Equiv.swap (Extract.label .first) tag

private theorem tags_size (z : Space) : (tags z.personal).size = 16 := by
  rw [tags,Equiv.swap_apply_def]
  split
  · rfl
  · split
    · rfl
    · exact z.personalSize

private def exchange (z : Space) : Space :=
  ⟨tags z.personal,z.message,tags_size z,z.messageBound⟩

private theorem exchange_twice : Function.Involutive exchange := by
  intro z
  apply Space.label_injective
  change (tags (tags z.personal),z.message) = (z.personal,z.message)
  simp only [tags,Equiv.swap_apply_self]

def swap : Equiv.Perm Space := exchange_twice.toPerm

theorem swap_off (z : Space) (first : z.personal ≠ Extract.label .first)
    (third : z.personal ≠ tag) : swap z = z := by
  apply Space.label_injective
  change (tags z.personal,z.message) = (z.personal,z.message)
  rw [tags,Equiv.swap_apply_def,ite_eq_right first,ite_eq_right third]

theorem swap_region (z : Space) : SignedMask.lanes .first (swap z) ↔ region z := by
  have hit : tags tag = Extract.label .first := Equiv.swap_apply_right ..
  change tags z.personal = Extract.label .first ↔ z.personal = tag
  exact ⟨fun eq => tags.injective (eq.trans hit.symm),fun eq => (congrArg tags eq).trans hit⟩

theorem swap_lane (d : Digest64) (i : Fin 1024) :
    swap (laneAddress d i.val) = SignedMask.addr .first d i := by
  apply Space.label_injective
  change (tags tag,(laneAddress d i.val).message) =
    (Extract.label .first,(laneAddress d i.val).message)
  rw [tags,Equiv.swap_apply_right]

theorem swap_first (d : Digest64) (i : Fin 1024) :
    swap (SignedMask.addr .first d i) = laneAddress d i.val := by
  rw [← swap_lane]
  exact exchange_twice _

theorem rest_eq (G : Hash) :
    rest (G ∘ swap) = (SignedMask.rest .first G) ∘ swap := by
  funext z
  simp only [rest,SignedMask.rest,OracleSplit.hide,Function.comp_apply,swap_region]

end Cryptix.CertiAkita.Direct.Tail.Sign
