import CryptixProofs.CertiAkita.MeterCompileNormalize

/-!
# Compiling a byte-oriented processor after measurement

The input and the packet occupy exactly the same wires during the
first stage. No separate normalization register is required. Before
the body runs, the meter resets all other memory. It suffices to
implement the body on ordinary byte arrays within capacity.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile

variable {X Y α : Type} [Fintype X] [Fintype Y]

structure Body (cap : ℕ) (F : Format X Y (Word (cap*9)) α) where
  width : ℕ
  packet : Packet.Wires width cap
  output : Fin F.result.width ↪ Fin width
  bus : Bus F.keyWidth Y width
  code : List (Command width)

variable {cap : ℕ} {F : Format X Y (Word (cap*9)) α}

def direct (F : Format X Y (Word (cap*9)) α) :=
  F.work = (Matrix.portCast (Matrix.word_width (cap*9)).symm).toEmbedding

namespace Body

variable (B : Body cap F)

def input : Fin (bits (Word (cap*9))) ↪ Fin B.width :=
  ((finCongr (Matrix.word_width (cap*9))).trans finProdFinEquiv.symm).toEmbedding.trans
    B.packet

def plan : Plan F :=
  ⟨B.width,cap,B.input,B.packet,B.output,B.bus,normalize B.packet,B.code⟩

theorem width_min : cap*9 ≤ B.width := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective B.packet B.packet.injective

theorem loaded (bitsDirect : direct F) (w : Word (cap*9)) (i : Fin cap) (j : Fin 9) :
    load B.input (F.work w) (fun _ => false) (B.packet (i,j)) = row cap w i j := by
  let e := finCongr (Matrix.word_width (cap*9))
  let x := e.symm (finProdFinEquiv (i,j))
  have eq : B.input x = B.packet (i,j) := by
    change B.packet (finProdFinEquiv.symm (e (e.symm (finProdFinEquiv (i,j))))) = _
    rw [e.apply_symm_apply,Equiv.symm_apply_apply]
  rw [←eq,load_at]
  unfold direct at bitsDirect
  rw [bitsDirect,Equiv.toEmbedding_apply,Matrix.portCast_bit]
  exact congrArg w (e.apply_symm_apply _)

theorem emits (bitsDirect : direct F) (w : Word (cap*9)) :
    Packet.Emits B.plan.packet (B.plan.materialize w) (Compile.packet cap w) :=
  normalize_emits B.packet w _ (B.loaded bitsDirect w)

theorem packet_cost :
    B.plan.packetCost = ⟨B.width + cap*9 + 18*cap,cap*9 + B.width,0⟩ := by
  simp only [Plan.packetCost,plan,normalize_length,Matrix.word_width]

def exec (b : ByteArray) (H : X → Y) :=
  Command.run F B.bus H B.code (load B.packet (Packet.bit b) (fun _ => false))

theorem from_word (bitsDirect : direct F) (w : Word (cap*9)) (H : X → Y) :
    B.plan.run w H = B.exec (Compile.packet cap w) H := by
  rw [Plan.run,Packet.only_packet (B.emits bitsDirect w)]
  rfl

theorem from_bytes (bitsDirect : direct F) {b : ByteArray} (fit : b.size ≤ cap) (H : X → Y) :
    B.plan.run (Matrix.slots cap b) H = B.exec b H := by
  rw [from_word B bitsDirect,packet_slots cap fit]

def Realizes (process : Script X Y α) : Prop :=
  ∀ b : ByteArray, b.size ≤ cap → ∀ H, ∃ t, B.exec b H = some t ∧
    t.log = OracleReplay.trace H (process b) ∧ F.result.code ((process b).run H) =
      some (t.memory ∘ B.output)

theorem realizes_iff (bitsDirect : direct F) (process : Script X Y α) :
    B.Realizes process ↔ ∀ w H, ∃ t, B.plan.run w H = some t ∧
      t.log = OracleReplay.trace H (process (Compile.packet cap w)) ∧
      B.plan.returns t ((process (Compile.packet cap w)).run H) := by
  constructor
  · intro body w H
    rw [B.from_word bitsDirect]
    exact body _ ((packet_size ..).le.trans (extent_le ..)) H
  · intro words b fit H
    have h := words (Matrix.slots cap b) H
    rw [B.from_bytes bitsDirect fit,packet_slots cap fit] at h
    exact h

def realize (bitsDirect : direct F) {N : ℕ} {process : Script X Y α}
    (bound : ∀ b, (process b).QueryBound N) (body : B.Realizes process) :
    Realization F (Compile.packet cap) process N :=
  ⟨B.plan,bound,B.emits bitsDirect,(B.realizes_iff bitsDirect process).mp body⟩

end Body
end Cryptix.CertiAkita.Meter.Compile
