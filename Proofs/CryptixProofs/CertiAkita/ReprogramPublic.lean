import CryptixProofs.CertiAkita.ReprogramLanes

/-!
# Measuring the selected APQ2 ticket in a single-oracle experiment

The frame can be chosen by the prover after its last query. Every
accepted readout on the measured address has both checked responses
and the actual proof-of-work bit. The adversary may query all other
statements and both domains in superposition.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram OuterGkr
open FirstFold (Setup)
open Quantum.Track (Seed)
open scoped Classical

variable {W : Type}

abbrev Memory (W : Type) := Indexed.Work HeadKey Address Digest64 W 17
abbrev Register (W : Type) := Space Address Answers (Memory W)
abbrev Step (Q : ℕ) := Slot (Indexed.calls Q)

def operation : Answers → Equiv.Perm Answers := Qrom.VectorOracle.operation Qrom.xor

def start : HeadKey := (fallback,Key.blank 9)
def initial : Address × Fin 17 := ((fallback,emptyTicket),0)

variable (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)

def success (w : W) (H : Hash) := (program s context (frame w)).run H = true ∧ extra w H

def selectKey (H : Front) (w : Memory W) := choose context H (frame (Indexed.read w))

def predicate (H : Front) : Memory W → Table → Prop :=
  Indexed.event (success s context frame extra) H

def result (other : Bool) (_ : Seed) (t : Register W) :=
  reply (frame (Indexed.read t.2.2)) other

theorem covers (H : Front) (G : Table) (x : Address) (u : Rest) (c : Seed) (t : Register W)
    (hit : accept (selectKey context frame H) (predicate s context frame extra H)
      x (Function.update G x (fill u c)) t) :
    work (u.2 8) = true ∧ Quantum.Track.Adaptive.check s x.2 c (result frame false c t) := by
  have eq : choose context H (frame (Indexed.read t.2.2)) = x := hit.1
  have checks := at_query (s := s) (G := G) (h := fill u c) eq hit.2.1
  refine ⟨(work_lane u c) ▸ checks.2.1,?_⟩
  have left := checks.2.2 false
  rwa [seed_fill] at left

variable [Fintype W] (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

def continuation (H : Front) : Qrom.Prover Address Answers (Memory W) :=
  Indexed.simulator A Qrom.xor start initial Digest64.zero Q H

def measured :=
  avg fun H => game (continuation A Q H) operation (Indexed.calls Q) (selectKey context frame H)
    (predicate s context frame extra H)

private theorem invol (d : Digest64) : Function.Involutive (Qrom.xor d) :=
  fun v => (Qrom.xor d).symm_apply_apply v

theorem reduction :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ≤
      ((8*Q+1:ℕ):ℝ)^2 * measured s context frame extra A Q :=
  Indexed.bound A Qrom.xor start initial Digest64.zero Q
    (fun H w => choose context H (frame w)) (success s context frame extra)
    Qrom.xor_blank invol

theorem mass_bounds :
    0 ≤ measured s context frame extra A Q ∧ measured s context frame extra A Q ≤ 1 :=
  Indexed.normalized A Qrom.xor start initial Digest64.zero Q
    (fun H w => choose context H (frame w)) (success s context frame extra)

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
