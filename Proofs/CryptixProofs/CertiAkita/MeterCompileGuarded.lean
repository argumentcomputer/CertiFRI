import CryptixProofs.CertiAkita.MeterCompileFrontGate

/-!
# Composing the pinned APQ2 guard with the remaining processor

The suffix must implement two behaviors. On a clear flag it must make
no calls and return the absence encoding. On a set flag it must execute
the inner family extractor on the actual fields carried on the input
wires. It has access to the entire supplied claim. Both branches use
the same finite instruction list.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile.APQ2.Front

open OuterAir OuterAir.Paired Pinned.MatrixWitness
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable (B : Processor) (t : Test B.width)

def prepend : Processor := { B with code := commands B.packet t ++ B.code }

def afterGuard (bs : ByteArray) : Word B.width :=
  run B.packet t (load B.packet (Packet.bit bs) (fun _ => false))

def Implements (m : Word B.width) (H : Public.Hash)
    (script : Sequence.Comp Public.Domain (Option Witness)) : Prop :=
  ∃ u, Command.run Ports B.bus H B.code m = some u ∧
    u.log = OracleReplay.trace H script ∧
    Ports.result.code (script.run H) = some (u.memory ∘ B.output)

def Continues (s : FirstFold.Setup) (ctx : Digest64 → OuterGkr.Context) : Prop :=
  ∀ bs : ByteArray, bs.size ≤ cap → ∀ H : Public.Hash,
    let m := afterGuard B t bs
    (m t.flag = false → Implements B m H (.pure none)) ∧
    (m t.flag = true → ∀ st b, Fields B.packet m st b → st.cm = Example.commitment →
      Implements B m H (Family.extract s (Public.contextOf ctx) PublicFixture.table st b))

def charge (A : Strategy) : Cost :=
  ⟨A.tape.length + B.code.length + 2*B.width + 54955217,
    2*B.width + 16979928,A.calls + 100⟩

theorem charge_eq (A : Strategy) : APQ2.cost (prepend B t) A = charge B A := by
  dsimp only [APQ2.cost,charge,prepend]
  rw [List.length_append,cost]
  exact congrArg (fun time => Cost.mk time _ _) (by omega)

variable {B t} {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context}

theorem dispatch (pin : Example.pin? = some s) (free : Disjoint B.packet t)
    (body : Continues B t s ctx) (bs : ByteArray) (fit : bs.size ≤ cap) (H : Public.Hash) :
    Implements B (afterGuard B t bs) H (Public.extract s ctx PublicFixture.table bs) := by
  have emits : Packet.Emits B.packet (load B.packet (Packet.bit bs) (fun _ => false)) bs :=
    ⟨fit,fun p => load_at _ _ _ p⟩
  obtain ⟨no,yes⟩ := body bs fit H
  cases flag : afterGuard B t bs t.flag with
  | false =>
    rw [rejected pin free emits flag ctx]
    exact no flag
  | true =>
    obtain ⟨st,b,fields,cm,eq⟩ := accepted pin free emits flag ctx
    rw [eq]
    exact yes flag st b fields cm

attribute [local irreducible] Command.run

theorem realizes (pin : Example.pin? = some s) (free : Disjoint B.packet t)
    (body : Continues B t s ctx) :
    (prepend B t).Realizes (Public.extract s ctx PublicFixture.table) := by
  intro bs fit H
  obtain ⟨u,step,log,out⟩ := dispatch pin free body bs fit H
  let first : Trail Public.Domain Digest64 B.width := ⟨afterGuard B t bs,[],6243⟩
  refine ⟨first.join u,?_,log,out⟩
  let initial := load B.packet (Packet.bit bs) (fun _ => false)
  have hit : Command.run Ports B.bus H (commands B.packet t) initial = some first :=
    executed B.packet t B.bus H initial
  exact Command.append Ports B.bus H (a := commands B.packet t) (b := B.code)
    (s := initial) (t := first) (u := u) hit (by simpa only [first] using step)

theorem guarded_at_64 (pin : Example.pin? = some s) (free : Disjoint B.packet t)
    (body : Continues B t s PublicFixture.context) (A : Strategy) {ceiling : Cost}
    (fits : (charge B A).Fits ceiling) (range : A.calls + 101 ≤ 2^64)
    (paid : Matrix.Limit Ports s ceiling (235/256 * Pinned.target A.calls)) :
    A.probability Qrom.xor (PublicFixture.failure (packet cap) s) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128 :=
  fixture_at_64 (prepend B t) A (realizes pin free body) pin
    ((charge_eq B t A).symm ▸ fits) range paid

end Cryptix.CertiAkita.Meter.Compile.APQ2.Front
