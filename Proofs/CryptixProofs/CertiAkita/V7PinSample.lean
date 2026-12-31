import CryptixProofs.CertiAkita.V7PinAccess
import CryptixProofs.CertiAkita.V7DrawLabelBounds

/-!
# Recovering the preamble from an accepted sampled execution

Only the sampled physical verifier is assumed to accept. The executable
shape checks identify its headers and give the height facts needed for
the stage-one list bound. The same public cap then suffices to inject
the parent label even at adaptively selected preambles.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PinDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Exec

abbrev Pre := BatchPreamble Goldilocks Digest64

variable (sys : System5) (b : BatchBounds) (vk : Digest64) (a : Sponge.Attempt)

structure Valid (pre : Pre) : Prop where
  one : pre.headers.size = 1
  sizes : PreOk (Profile.capped sys) b.toBounds pre
  rows : RowBudgetOk (Profile.capped sys) b.toBounds pre

attribute [local irreducible] Physical.challenger Physical.start WireHash.trees

theorem preamble (one : b.shards = 1) (covered : Profile.covered sys b a = true)
    {H : Table} (yes : WireHash.execute (Profile.capped sys) vk a H = true) :
    Valid sys b a.batch.preamble := by
  have fit := Checked.coverage sys b a covered
  unfold WireHash.execute at yes
  have counts := V7Degree.lengths yes
  have upper : a.batch.preamble.headers.size ≤ 1 := fit.covered.shards.trans_eq one
  refine ⟨Nat.le_antisymm upper counts.1,⟨fit.covered.shards,?_,fit.covered.messages,
    fit.covered.message_len⟩,fit.rows⟩
  intro hdr mem
  have bounds := fit.covered.claims hdr mem
  obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨shape,active,logs⟩ := V7Degree.matched yes h (h.trans_eq counts.2)
  exact headerOk_of_shardOkS _ _ shape active logs bounds.1 bounds.2

variable {sys b a} (extra : ℕ)

theorem Valid.fits (valid : Valid sys b a.batch.preamble)
    (capacity : Physical.firstCap (Profile.capped sys) b ≤ span sys extra) :
    (Physical.firstPending (Profile.capped sys) vk a).size ≤ span sys extra - 72 :=
  DrawLabel.first_pending_fits vk a valid.sizes capacity

theorem Valid.parse (valid : Valid sys b a.batch.preamble)
    (key : FixedKey.check (Profile.capped sys) b = true) (H : Physical.Hash) :
    DrawLabel.readKey? (Profile.capped sys) vk (Physical.nextKey H (Profile.capped sys) vk a) =
      some a.batch.preamble :=
  DrawLabel.from_pre_ok H vk a key valid.sizes valid.one

theorem Valid.heights {pre : Pre} (valid : Valid sys b pre) (ready : Profile.prepared sys b = true) :
    ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 +
        (Profile.capped sys).fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
  intro q mem
  have hdr := valid.sizes.header _ (header_mem_of_mem_shardPairs mem).1
  have dom := (Profile.prepared_iff ..).mp ready
  refine (Nat.add_le_add_right (hdr.logDegree_le _) _).trans ?_
  change (Profile.schedule sys).maximum + sys.fri.logBlowup ≤ 32
  rw [dom.1.1,Schedule.maximum_eq]
  exact Schedule.height_le _

theorem live_of_safe {T : World sys extra} {outside : Table}
    (safe : ¬Physical.Aborted (WireHash.feed sys extra outside T)) :
    live sys extra outside vk a T := by
  unfold live
  rw [Physical.program_eq]
  have run := Physical.reachable_z (WireHash.feed sys extra outside T) (Profile.capped sys) vk a
  exact Bool.eq_true_of_not_eq_false (fun failed => safe ⟨_,run,failed⟩)

end Cryptix.CertiAkita.V7.PinDraw
