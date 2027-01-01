import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Pinned
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlice

/-! # The second challenger payload

The pinned table is contiguous in the production VM. The bytes consumed
from its extension cells agree with the installed batch challenger's
observation of the same decoded rows. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.LittleEndian
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open private Messages.pending_all Messages.bytesFor
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Payload

namespace Pins

private theorem encoded (bs : ByteArray) (x : Goldilocks) :
    (x.pushBytes bs).data.toList = bs.data.toList ++ Wire.encFelt x :=
  pushWord64_eq_append_encU64 bs x.val

/-- All five limbs are serialized in the same order as the extension observer. -/
theorem ext_bytes (v : GoldilocksExt5) :
    (v.pushBytes ByteArray.empty).data.toList = ExtSlow.bytes v := by
  simp only [GoldilocksExt5.pushBytes, encoded, ExtSlow.bytes, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- The stack of shard rows read by the VM becomes exactly the challenger's pending bytes. -/
theorem pending_pinned (pins : Batch) (c : V7Challenger) (empty : c.pending = ByteArray.empty) :
    (v7BatchChallenger.observeAll ⟨c,true⟩
      (pinnedMessage (F := Goldilocks) (D := Digest64) pins)).inner.pending.data.toList =
        (flat pins).toList.flatMap ExtSlow.bytes := by
  rw [Messages.pending_all _ rfl,empty,flat_message]
  change ((flat pins).toList.map _).flatMap Messages.bytesFor = _
  generalize (flat pins).toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
    exact congrArg (· ++ xs.flatMap ExtSlow.bytes) (ext_bytes x)

/-- The observer's input cells have the order and extent certified by the pinned reader. -/
theorem input_cells {m : Mem} {pins : Batch} (stored : Stored m pins) :
    ExtSlice.Cells m Hop3ProdRam.pinnedVals (flat pins).toList := by
  intro i hi
  simpa only [Array.getElem_toList] using stored.cells i (by simpa using hi)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.ext_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ext_bytes
/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.pending_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pending_pinned
/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.input_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms input_cells

end Pins
end Cryptix.CertiWHIR.Exec.Hop3Rom
