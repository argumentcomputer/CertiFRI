import CryptixProofs.CertiAkita.MeterPost

/-!
# Metered measurement, packet formation and recorded execution

The format is fixed before instantiating a strategy. A realization
must supply actual bit instructions for both stages and prove their
behavior for each measured word and every oracle. A query bound alone
does not furnish those instructions or a bound on their number.

The packet stage reserves the measured word and a zeroed memory.
The recorded stage pays for another zeroed memory, copying the packet,
an initially clear log, active oracle traffic and reading the output.
Its width includes both memories during copying, oracle registers, the
complete log reservation and the result. Sequential reuse takes the
maximum of these widths and the initial quantum width.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter

open Cryptix.CertiFRI.Oracle

abbrev Script (X Y α : Type) := ByteArray → OracleComp (fun _ : X => Y) α

variable {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]

structure Plan (F : Format X Y W α) where
  width : ℕ
  capacity : ℕ
  input : Fin (bits W) ↪ Fin width
  packet : Packet.Wires width capacity
  output : Fin F.result.width ↪ Fin width
  bus : Bus F.keyWidth Y width
  prepare : List (BitOp width)
  code : List (Command width)

namespace Plan

variable {F : Format X Y W α} (p : Plan F)

def materialize (w : W) : Word p.width :=
  BitOp.run p.prepare (load p.input (F.work w) (fun _ => false))

def run (w : W) (H : X → Y) :=
  Command.run F p.bus H p.code (Packet.clean p.packet (p.materialize w))

def returns (t : Trail X Y p.width) (a : α) : Prop :=
  F.result.code a = some (t.memory ∘ p.output)

def success (event : α → Prop) (w : W) (H : X → Y) : Prop :=
  ∃ t a, p.run w H = some t ∧ p.returns t a ∧ event a

def packetCost : Cost :=
  ⟨p.width + bits W + p.prepare.length, bits W + p.width, 0⟩

def processCost (N ticks calls : ℕ) : Cost :=
  let log := N * logWidth F.keyWidth Y
  ⟨p.width + 9*p.capacity + log + ticks + F.result.width,
    2*p.width + F.keyWidth + bits Y + log + F.result.width, calls⟩

def actual (N : ℕ) (t : Trail X Y p.width) : Cost :=
  p.packetCost.seq (p.processCost N t.ticks t.log.length)

def reserve (N : ℕ) : Cost :=
  p.packetCost.seq (p.processCost N (p.code.length + N * ioTicks F.keyWidth Y) N)

theorem fits {N : ℕ} {w : W} {H : X → Y} {t : Trail X Y p.width}
    (run : p.run w H = some t) (short : t.log.length ≤ N) :
    (p.actual N t).Fits (p.reserve N) := by
  have ticks := (Command.timing F p.bus H run).1
  apply Cost.Fits.seq
  · exact ⟨le_rfl,le_rfl,le_rfl⟩
  refine ⟨?_,le_rfl,short⟩
  simp only [processCost,ticks]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ short) _) _) _

end Plan

structure Realization (F : Format X Y W α) (packet : W → ByteArray)
    (process : Script X Y α) (N : ℕ) where
  plan : Plan F
  bounded : ∀ b, (process b).QueryBound N
  emits : ∀ w, Packet.Emits plan.packet (plan.materialize w) (packet w)
  executes : ∀ w H, ∃ t, plan.run w H = some t ∧
    t.log = OracleReplay.trace H (process (packet w)) ∧
    plan.returns t ((process (packet w)).run H)

namespace Realization

variable {F : Format X Y W α} {packet : W → ByteArray} {process : Script X Y α}
  {N : ℕ} (M : Realization F packet process N) (A : Circuit X Y W)

def cost := (A.portCost F).seq (M.plan.reserve N)

theorem cost_calls : (M.cost A).calls = A.calls + N := by
  change A.calls + (0 + N) = _
  rw [Nat.zero_add]

/-- This bound covers both branches of every conditional call. The
actual number of oracle queries may be strictly below the reservation. -/
theorem charged (w : W) (H : X → Y) :
    ∃ t, M.plan.run w H = some t ∧
      t.log = OracleReplay.trace H (process (packet w)) ∧
      M.plan.returns t ((process (packet w)).run H) ∧
      t.ticks = M.plan.code.length + t.log.length * ioTicks F.keyWidth Y ∧
      ((A.portCost F).seq (M.plan.actual N t)).calls = A.calls + t.log.length ∧
      ((A.portCost F).seq (M.plan.actual N t)).Fits (M.cost A) := by
  obtain ⟨t,run,log,out⟩ := M.executes w H
  have short : t.log.length ≤ N := log ▸ OracleReplay.trace_length_le H _ (M.bounded _)
  exact ⟨t,run,log,out,(Command.timing F _ _ run).1,by
    change A.calls + (0 + t.log.length) = _
    rw [Nat.zero_add],
    Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (M.plan.fits run short)⟩

/-- The second stage starts with exactly the byte packet, with every
other bit reset. Its oracle calls are those of the same script. -/
theorem from_packet (w : W) (H : X → Y) :
    M.plan.run w H = Command.run F M.plan.bus H M.plan.code
      (load M.plan.packet (Packet.bit (packet w)) (fun _ => false)) := by
  rw [Plan.run,Packet.only_packet (M.emits w)]

theorem success_iff (event : α → Prop) (w : W) (H : X → Y) :
    M.plan.success event w H ↔ event ((process (packet w)).run H) := by
  obtain ⟨t,run,_,out⟩ := M.executes w H
  constructor
  · rintro ⟨t',a,run',out',hit⟩
    cases Option.some.inj (run'.symm.trans run)
    exact F.result.unique out' out ▸ hit
  · exact fun hit => ⟨t,_,run,out,hit⟩

variable [DecidableEq X] (op : Y → Equiv.Perm Y)

def probability (event : α → Prop) := A.probability op (M.plan.success event)

theorem probability_eq (event : α → Prop) :
    M.probability A op event =
      A.probability op (fun w H => event ((process (packet w)).run H)) := by
  have eq : M.plan.success event = (fun w H => event ((process (packet w)).run H)) :=
    funext fun w => funext fun H => propext (M.success_iff event w H)
  rw [probability,eq]

end Realization
end Cryptix.CertiAkita.Meter
