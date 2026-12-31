import CryptixProofs.CertiAkita.V7DrawPinsRead
import CryptixProofs.CertiAkita.V7PinSample

/-!
# Size and parsing of the second draw in a sampled v7 execution

The oracle table can be arbitrary. Use the actual pin layout and
the check that the first accepted shard has a nonempty activation
set. Positive main widths then force a nonempty second absorption.
-/

namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)
open DrawLabel (Pre)

open Cryptix.CertiFRI.Qrom (pinnedMsgMax length_pinnedMessage_le)

variable {sys : Sys} {b : BatchBounds} {vk : Digest64}
    {a : Sponge.Attempt} {H : WireHash.Table} {pre : Pre} {p : Pins}

theorem nonempty (ok : pinsOk sys pre p = true)
    {h : DrawLabel.Header} (mem : h ∈ pre.headers) (width : h.active.size = sys.circuits.size)
    (active : activeIndices h.active ≠ []) (key : FixedKey.check sys b = true) :
    (pending p).size ≠ 0 := by
  have ne := pinnedMessage_ne_nil ok mem width active (FixedKey.facts sys b key).main
  rw [exact_size]
  exact Nat.ne_of_gt (Nat.mul_pos (by decide) (List.length_pos_iff.mpr ne))

theorem bound (ok : pinsOk sys pre p = true) (valid : PreOk sys b.toBounds pre) :
    72 + (pending p).size ≤ 72 + 40 * pinnedMsgMax sys b.toBounds 5 := by
  have len := length_pinnedMessage_le sys b.toBounds 5 pre p valid.shards ok
    (fun h mem => (valid.header h mem).active)
  rw [exact_size]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 40 len) 72

attribute [local irreducible] Physical.challenger Physical.start WireHash.trees

theorem pinned (yes : WireHash.execute sys vk a H = true) :
    pinsOk sys a.batch.preamble a.pinned = true := by
  simp only [WireHash.execute,verifyBatchPinned,Bool.and_eq_true] at yes
  exact yes.1.2

theorem active_shard (yes : WireHash.execute sys vk a H = true) :
    ∃ h ∈ a.batch.preamble.headers, h.active.size = sys.circuits.size ∧ activeIndices h.active ≠ [] := by
  unfold WireHash.execute at yes
  obtain ⟨front,same⟩ := V7Degree.lengths yes
  have back := front.trans_eq same
  obtain ⟨shape,active,_⟩ := V7Degree.matched yes front back
  simp only [Stark.shapeOk,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at shape
  refine ⟨a.batch.preamble.headers[0],Array.getElem_mem _,?_⟩
  rw [active]
  exact ⟨shape.1.1.1.1.1.1.1.1.1.1.2,shape.1.1.1.1.1.1.1.1.1.2⟩

theorem sampled_nonempty (key : FixedKey.check sys b = true)
    (yes : WireHash.execute sys vk a H = true) :
    (pending a.pinned).size ≠ 0 := by
  obtain ⟨h,mem,width,active⟩ := active_shard yes
  exact nonempty (pinned yes) mem width active key

theorem sampled (one : b.shards = 1) (covered : Profile.covered sys b a = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true) :
    (pending a.pinned).size ≠ 0 ∧
    72 + (pending a.pinned).size ≤ 72 + 40 * pinnedMsgMax (Profile.capped sys) b.toBounds 5 ∧
    read? (Profile.capped sys) a.batch.preamble (pending a.pinned) = some a.pinned := by
  have valid := PinDraw.preamble sys b vk a one covered yes
  exact ⟨sampled_nonempty key yes,bound (pinned yes) valid.sizes,recover (pinned yes)⟩

end Cryptix.CertiAkita.V7.DrawPins
