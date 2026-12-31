import CryptixProofs.CertiAkita.MeterCompileBody
import CryptixProofs.CertiAkita.MeterCompileSlices

/-!
# APQ2 measured packet stage

There are 99,999 byte slots. The slot bits themselves are the measured
work register. The normalizer produces the canonical packet on the
same wires and covers every possible byte array below the verifier cap.
The parser characterization identifies the four slices of this packet.
It does not run a circuit to validate the commitment or classify an
arbitrary scope. That computation belongs to the subsequent body.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile.APQ2

open OuterAir.Paired Pinned.MatrixWitness
open Cryptix.CertiBlake2b (Digest64)

abbrev cap : ℕ := 99999
abbrev Register := Word (cap*9)
abbrev Ports := Matrix.publicPorts (cap*9)
abbrev Processor := Body cap Ports
abbrev Request := Script (Family.Domain Public.Statement) Digest64 (Option Witness)

theorem measured_iff (b : ByteArray) :
    (∃ w, packet cap w = b) ↔ b.size < 100000 := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [packet_size]
    exact Nat.lt_succ_of_le (extent_le ..)
  · exact fun h => ⟨Matrix.slots cap b,packet_slots cap (Nat.le_of_lt_succ h)⟩

def Fields {n : ℕ} (out : Packet.Wires n cap) (s : Word n) (st : Public.Statement)
    (b : ByteArray) : Prop :=
  let afterTag := right (l := 4) (r := 99995) out
  let afterClaim := right (l := 64) (r := 99931) afterTag
  Packet.Emits (left (l := 4) (r := 99995) out) s Public.header ∧
  Packet.Emits (left (l := 64) (r := 99931) afterTag) s st.claim.toBytes ∧
  Packet.Emits (left (l := 256) (r := 99675) afterClaim) s (Fp128.encode st.cm) ∧
  Packet.Emits (right (l := 256) (r := 99675) afterClaim) s b

theorem parse_iff {n : ℕ} {out : Packet.Wires n cap} {s : Word n} {bs : ByteArray}
    (read : Packet.Emits out s bs) (st : Public.Statement) (b : ByteArray) :
    Public.parse? bs = some (st,b) ↔ Fields out s st b := by
  have small : bs.size < 100000 := Nat.lt_succ_of_le read.1
  have eq : Public.encode st b = bs ↔ Packet.Emits out s (Public.encode st b) :=
    ⟨fun h => h.symm ▸ read,fun h => Packet.unique h read⟩
  rw [Public.parse_iff,and_iff_right small,eq,Public.encode,Public.scopeBytes,ByteArray.append_assoc]
  rw [split_iff (l := 4) (r := 99995) out s Public.header_size,
    split_iff (l := 64) (r := 99931) _ s st.claim.toBytes_size,
    split_iff (l := 256) (r := 99675) _ s (Fp128.encode_size _)]
  rfl

variable (B : Processor)

theorem emitted (w : Register) :
    Packet.Emits B.packet (B.plan.materialize w) (packet cap w) :=
  B.emits rfl w

theorem parsed (w : Register) (st : Public.Statement) (b : ByteArray) :
    Public.parse? (packet cap w) = some (st,b) ↔
      Fields B.packet (B.plan.materialize w) st b :=
  parse_iff (emitted B w) st b

theorem packet_resources :
    899991 ≤ B.width ∧ B.plan.prepare.length = 1799982 ∧
    B.plan.packetCost = ⟨B.width + 2699973,899991 + B.width,0⟩ := by
  refine ⟨B.width_min,?_,?_⟩
  · dsimp only [Body.plan]
    rw [normalize_length]
    decide +kernel
  rw [B.packet_cost,Nat.add_assoc]
  rfl

def realize {process : Request} (bound : ∀ b, (process b).QueryBound 100)
    (body : B.Realizes process) : Realization Ports (packet cap) process 100 :=
  B.realize rfl bound body

theorem bill {process : Request} (bound : ∀ b, (process b).QueryBound 100)
    (body : B.Realizes process) (A : Circuit (Family.Domain Public.Statement) Digest64 Register) :
    (realize B bound body).cost A =
      ⟨A.tape.length + B.code.length + 2*B.width + 54948974,
        2*B.width + 16979928,A.calls + 100⟩ := by
  rw [Matrix.public_budget]
  dsimp only [realize,Body.realize,Body.plan]
  rw [normalize_length]
  unfold cap
  apply congrArg₂ (fun t w => Cost.mk t w (A.calls+100)) <;> omega

end Cryptix.CertiAkita.Meter.Compile.APQ2
