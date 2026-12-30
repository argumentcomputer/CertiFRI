import Cryptix.CertiAkita.Oracle

/-!
# From sequential prover messages to verifier replay

At each round the prover first computes the compressed message. Only then
can it obtain the next challenge and fold its tables. The verifier replays
the messages alone. For any deterministic oracle these two procedures
produce the same challenges and the same final oracle state.
-/

namespace Cryptix.CertiAkita

open Sumcheck

variable {q : Nat} [NeZero q] {σ : Type}

/-- Split off the two low bits. Replay checks the message count before
using this split, so the fallback cannot occur in a well-sized proof. -/
def Point.split : List (Fin q) → Point q
  | x :: y :: rs => ⟨x, y, rs⟩
  | _ => ⟨0, 0, []⟩

namespace Oracle

/-- Feed the exact sequence of received messages to the verifier. -/
def replayRounds {M : Type} (next : σ → M → Fin q × σ) :
    σ → List M → List (Fin q) × σ
  | st, [] => ([], st)
  | st, msg :: ms =>
    let draw := next st msg
    let tail := replayRounds next draw.2 ms
    (draw.1 :: tail.1, tail.2)

variable (o : Oracle q σ)

def driveRange : σ → List (Fin q) → (Nat → Fin q) → List (Fin q) × σ
  | st, [], _ => ([], st)
  | st, _ :: ts, s =>
    let draw := o.range st (rangeRound ts s)
    let tail := driveRange draw.2 ts (bindBit draw.1 s)
    (draw.1 :: tail.1, tail.2)

def driveFused : σ → Nat → (Nat → Fin q) → (Nat → Fin q) → (Nat → Fin q) → List (Fin q) × σ
  | st, 0, _, _, _ => ([], st)
  | st, n+1, w, m, a =>
    let draw := o.fused st (fusedRound n w m a)
    let tail := driveFused draw.2 n (bindBit draw.1 w) (bindBit draw.1 m) (bindBit draw.1 a)
    (draw.1 :: tail.1, tail.2)

theorem range_length (st : σ) (tau : List (Fin q)) (s : Nat → Fin q) :
    (o.driveRange st tau s).1.length = tau.length := by
  induction tau generalizing st s with
  | nil => rfl
  | cons t ts ih => simp [driveRange, ih]

theorem fused_length (st : σ) (n : Nat) (w m a : Nat → Fin q) :
    (o.driveFused st n w m a).1.length = n := by
  induction n generalizing st w m a with
  | zero => rfl
  | succ n ih => simp [driveFused, ih]

theorem range_replay (st : σ) (tau : List (Fin q)) (s : Nat → Fin q) :
    replayRounds o.range st (proveRange tau (o.driveRange st tau s).1 s) =
      o.driveRange st tau s := by
  induction tau generalizing st s with
  | nil => rfl
  | cons t ts ih => simp only [driveRange, proveRange, replayRounds, ih]

theorem fused_replay (st : σ) (n : Nat) (w m a : Nat → Fin q) :
    replayRounds o.fused st (proveFused (o.driveFused st n w m a).1 w m a) =
      o.driveFused st n w m a := by
  induction n generalizing st w m a with
  | zero => rfl
  | succ n ih => simp only [driveFused, proveFused, o.fused_length, replayRounds, ih]

theorem split_replay (st : σ) (n : Nat) (w m a : Nat → Fin q) :
    replayRounds o.fused st
      (proveFused (Point.split (o.driveFused st (n+2) w m a).1).coords w m a) =
      o.driveFused st (n+2) w m a := by
  exact o.fused_replay st (n+2) w m a

end Oracle

namespace Params

variable (p : Params q) (o : Oracle q σ)

/-- The first part of the transcript ends at the witness evaluation.
Terminal challenges are only derived once the partials and nonce are fixed. -/
def drive (f : Nat → Fin q) (r : Point q) : Coins q × σ :=
  let start := o.start (p.commit f) r (value f r) (p.opening f r)
  let w := p.witness f r start.1
  let b := o.bindImages start.2 (Terminal.images p.setup w p.tail)
  let s := fun i => mapped (w i)
  let n := 2 ^ (p.tail + 2)
  let vr := o.driveRange b.2 b.1.2.1 (tabulate n s).get
  let mix := o.combine vr.2 (mle vr.1 s)
  let m := fun i => p.batch r start.1 b.1.1 b.1.2.2 (basis i)
  let a := fusedWeight vr.1 p.layout.binary mix.1.2 mix.1.1
  let last := o.driveFused mix.2 (p.tail+2) (tabulate n w).get (tabulate n m).get (tabulate n a).get
  (⟨start.1, b.1.1, b.1.2.1, b.1.2.2, vr.1, mix.1.1, mix.1.2, Point.split last.1,
    fun _ => 0⟩, last.2)

/-- The verifier needs only the public inputs and the proof to replay. -/
def replay (o : Oracle q σ) (cm : R q) (r : Point q) (v : Fin q) (π : Proof q) : Coins q × σ :=
  let start := o.start cm r v π.opening
  let b := o.bindImages start.2 π.images
  let vr := Oracle.replayRounds o.range b.2 π.range
  let mix := o.combine vr.2 π.sClaim
  let last := Oracle.replayRounds o.fused mix.2 π.fused
  (⟨start.1, b.1.1, b.1.2.1, b.1.2.2, vr.1, mix.1.1, mix.1.2, Point.split last.1,
    fun _ => 0⟩, last.2)

/-- The complete transcript up through Stage 2 agrees for any later
terminal challenge, including all retries. -/
theorem replay_prove (f : Nat → Fin q) (r : Point q) (tc : Nat → R q) :
    replay o (p.commit f) r (value f r)
      (p.prove f r { (p.drive o f r).1 with terminal := tc }) = p.drive o f r := by
  unfold drive replay prove columns weights
  simp only [tabulate_eq, o.range_replay, o.split_replay]

end Params
end Cryptix.CertiAkita
