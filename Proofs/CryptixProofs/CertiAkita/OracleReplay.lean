import Cryptix.CertiAkita.Wire
import CryptixProofs.CertiAkita.OracleReplayTrace

/-!
# Oracle computation for the one-fold Akita byte verifier

Each draw has an input and a deterministic answer decoder, including
any update of the prefix state. The plan fixes these maps before the
oracle is chosen. One draw may supply a tuple of coins. The budget here
counts these queries, including repeated keys. A refinement to a concrete
hash expansion needs to count the underlying hash calls separately.

This module proves byte-verifier refinement, rejection before any query
when the frame or shape is invalid, and exact trace length on acceptance.
It leaves domain separation and sampling distributions to each plan.
-/

namespace Cryptix.CertiAkita.OracleReplay

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom

/-- The prefix determines the key and how to interpret its answer. -/
structure Draw (X Y α : Type) where
  key : X
  decode : Y → α

/-- State and stage inputs match the fields of the executable oracle.
The setup and any public schedule identifiers can be bound into the
initial key by the plan. The terminal key sees the nonce and partials
before its answer is sampled. -/
structure Plan (q : ℕ) (σ X Y : Type) where
  start : R q → Point q → Fin q → R q → Draw X Y ((ℕ → R q) × σ)
  bindImages : σ → List (R q) → Draw X Y ((Fin q × List (Fin q) × List (Fin q)) × σ)
  range : σ → Sumcheck.RangeMsg q → Draw X Y (Fin q × σ)
  combine : σ → Fin q → Draw X Y ((Fin q × Fin q) × σ)
  fused : σ → Sumcheck.FusedMsg q → Draw X Y (Fin q × σ)
  finish : σ → Fin q → List (R q) → ℕ → Draw X Y (ℕ → R q)
  valid : σ → Bool
  tries : ℕ

variable {q : ℕ} {σ X Y α M : Type}

abbrev Comp (X Y α : Type) := OracleComp (fun _ : X => Y) α

def Draw.answer (d : Draw X Y α) (H : X → Y) : α := d.decode (H d.key)

def Draw.ask (d : Draw X Y α) : Comp X Y α :=
  .queryBind d.key fun y => .pure (d.decode y)

theorem Draw.run_ask (d : Draw X Y α) (H : X → Y) :
    d.ask.run H = d.answer H := rfl

theorem Draw.bound (d : Draw X Y α) : d.ask.QueryBound 1 := fun _ => trivial

theorem Draw.trace_ask (d : Draw X Y α) (H : X → Y) :
    trace H d.ask = [(d.key, H d.key)] := rfl

/-- Fixing the oracle function gives an ordinary executable verifier. -/
def Plan.oracle (d : Plan q σ X Y) (H : X → Y) : Oracle q σ where
  start cm r v op := (d.start cm r v op).answer H
  bindImages s ts := (d.bindImages s ts).answer H
  range s m := (d.range s m).answer H
  combine s a := (d.combine s a).answer H
  fused s m := (d.fused s m).answer H
  finish s w es k := (d.finish s w es k).answer H
  valid := d.valid
  tries := d.tries

section Rounds

variable (next : σ → M → Draw X Y (Fin q × σ))

/-- The same recursion handles quadratic range and cubic fused messages. -/
def rounds : σ → List M → Comp X Y (List (Fin q) × σ)
  | s, [] => .pure ([], s)
  | s, m :: ms =>
    (next s m).ask.bind fun a =>
      (rounds a.2 ms).bind fun b => .pure (a.1 :: b.1, b.2)

theorem run_rounds (H : X → Y) (s : σ) (ms : List M) :
    (rounds next s ms).run H =
      Oracle.replayRounds (fun st m => (next st m).answer H) s ms := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [rounds, OracleComp.run_bind, Draw.run_ask, OracleComp.run_pure,
      ih, Oracle.replayRounds]

theorem bound_rounds (s : σ) (ms : List M) :
    (rounds next s ms).QueryBound ms.length := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih =>
    rw [rounds, List.length_cons, Nat.add_comm]
    exact (next s m).bound.bind fun a =>
      (ih a.2).bind (m := 0) fun _ => trivial

theorem trace_length_rounds (H : X → Y) (s : σ) (ms : List M) :
    (trace H (rounds next s ms)).length = ms.length := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [rounds, trace_bind, Draw.trace_ask, List.length_append, ih,
      trace, List.length_cons, List.length_nil]
    omega

end Rounds

variable [NeZero q] (p : Params q) (d : Plan q σ X Y)

/-- Start, images, both sum-check loops, mix and one terminal query.
The prover may search many nonces. The verifier uses only the supplied one. -/
def budget := 2 * p.tail + 8

variable (cm : R q) (r : Point q) (v : Fin q)

/-- The caller first checks the nonce and message counts. -/
def body (a : Opening q) : Comp X Y Bool :=
  let π := a.proof
  (d.start cm r v π.opening).ask.bind fun start =>
    (d.bindImages start.2 π.images).ask.bind fun b =>
      (rounds d.range b.2 π.range).bind fun vr =>
        (d.combine vr.2 π.sClaim).ask.bind fun mix =>
          (rounds d.fused mix.2 π.fused).bind fun last =>
            (d.finish last.2 π.wClaim π.terminal.partials a.nonce).ask.bind fun tc =>
              let coins : Coins q :=
                ⟨start.1, b.1.1, b.1.2.1, b.1.2.2, vr.1, mix.1.1, mix.1.2,
                  Point.split last.1, tc⟩
              .pure (d.valid last.2 && p.verify cm r v coins π)

theorem run_body (H : X → Y) (a : Opening q) :
    (body p d cm r v a).run H =
      let t := Params.replay (d.oracle H) cm r v a.proof
      let tc := (d.oracle H).finish t.2 a.proof.wClaim a.proof.terminal.partials a.nonce
      (d.oracle H).valid t.2 && p.verify cm r v { t.1 with terminal := tc } a.proof := by
  simp only [body, OracleComp.run_bind, OracleComp.run_pure, Draw.run_ask,
    run_rounds, Params.replay, Plan.oracle]

theorem bound_body (a : Opening q) :
    (body p d cm r v a).QueryBound (a.proof.range.length + a.proof.fused.length + 4) := by
  rw [show a.proof.range.length + a.proof.fused.length + 4 =
    1 + (1 + (a.proof.range.length + (1 + (a.proof.fused.length + (1 + 0))))) by omega]
  exact (d.start _ _ _ _).bound.bind fun start =>
    (d.bindImages _ _).bound.bind fun b =>
      (bound_rounds d.range _ _).bind fun vr =>
        (d.combine _ _).bound.bind fun mix =>
          (bound_rounds d.fused _ _).bind fun last =>
            (d.finish _ _ _ _).bound.bind fun _ => trivial

theorem trace_length_body (H : X → Y) (a : Opening q) :
    (trace H (body p d cm r v a)).length =
      a.proof.range.length + a.proof.fused.length + 4 := by
  simp only [body, trace_bind, Draw.trace_ask, List.length_append, trace_length_rounds,
    trace, List.length_cons, List.length_nil]
  omega

section Admission

variable (y0 : Y)

/-- The decoder uses only the fixed nonce budget. The dummy answer is
never queried and can be replaced by any completion of the oracle. -/
def admitted? (bytes : ByteArray) : Option (Opening q) := do
  let a ← Wire.decodeOpening p (d.oracle (fun _ => y0)) bytes
  if a.nonce < d.tries ∧ p.sized r a.proof = true then some a else none

omit [NeZero q] in
theorem admitted_iff (H : X → Y) (bytes : ByteArray) (a : Opening q) :
    admitted? p d r y0 bytes = some a ↔
      Wire.encodeOpening p (d.oracle H) a = some bytes ∧
      a.nonce < d.tries ∧ p.sized r a.proof = true := by
  have he : Wire.decodeOpening p (d.oracle (fun _ => y0)) bytes =
      Wire.decodeOpening p (d.oracle H) bytes := rfl
  unfold admitted?
  rw [he]
  constructor
  · intro h
    obtain ⟨b, hb, heq⟩ := Option.bind_eq_some_iff.mp h
    split at heq
    · cases heq
      exact ⟨Wire.encode_decode_opening p _ _ _ hb, by assumption⟩
    · contradiction
  · rintro ⟨henc, hg⟩
    rw [Wire.decode_encode_opening p _ _ _ henc]
    exact ite_eq_left hg

omit [NeZero q] in
private theorem admitted_length (bytes : ByteArray) (a : Opening q)
    (ha : admitted? p d r y0 bytes = some a) :
    a.proof.range.length + a.proof.fused.length + 4 = budget p := by
  have hs := ((admitted_iff p d r y0 (fun _ => y0) bytes a).mp ha).2.2
  simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at hs
  unfold budget
  omega

end Admission

section Verifier

variable (y0 : Y) (bytes : ByteArray)

/-- Decode and check the public framing before making any oracle calls. -/
def verify (p : Params q) (d : Plan q σ X Y) (y0 : Y) (cm : R q)
    (r : Point q) (v : Fin q) (bytes : ByteArray) : Comp X Y Bool :=
  match admitted? p d r y0 bytes with
  | none => .pure false
  | some a => body p d cm r v a

/-- Exact specialization on all inputs, including failed draws and
malformed or noncanonical frames. -/
theorem run_verify (H : X → Y) :
    (verify p d y0 cm r v bytes).run H =
      Wire.verifyOpeningBytes p (d.oracle H) cm r v bytes := by
  have he : Wire.decodeOpening p (d.oracle (fun _ => y0)) bytes =
      Wire.decodeOpening p (d.oracle H) bytes := rfl
  unfold verify admitted? Wire.verifyOpeningBytes
  rw [he]
  cases Wire.decodeOpening p (d.oracle H) bytes with
  | none => rfl
  | some a =>
    simp only [Option.any_some, Params.verifyOpening]
    change (match if a.nonce < d.tries ∧ p.sized r a.proof = true then some a else none with
      | none => OracleComp.pure false
      | some b => body p d cm r v b).run H = _
    rw [show (d.oracle H).tries = d.tries from rfl]
    by_cases ok : a.nonce < d.tries ∧ p.sized r a.proof = true
    · rw [ite_eq_left ok, ite_eq_left ok]
      exact run_body p d cm r v H a
    · rw [ite_eq_right ok, ite_eq_right ok]
      rfl

theorem queryBound_verify :
    (verify p d y0 cm r v bytes).QueryBound (budget p) := by
  unfold verify
  cases he : admitted? p d r y0 bytes with
  | none => trivial
  | some a =>
    rw [← admitted_length p d r y0 bytes a he]
    exact bound_body p d cm r v a

theorem trace_length_verify (H : X → Y) :
    (trace H (verify p d y0 cm r v bytes)).length =
      if (admitted? p d r y0 bytes).isSome then budget p else 0 := by
  unfold verify
  cases he : admitted? p d r y0 bytes with
  | none => rfl
  | some a =>
    exact (trace_length_body p d cm r v H a).trans (admitted_length p d r y0 bytes a he)

theorem trace_length_accept (H : X → Y)
    (ha : Wire.verifyOpeningBytes p (d.oracle H) cm r v bytes = true) :
    (trace H (verify p d y0 cm r v bytes)).length = budget p := by
  rw [← run_verify p d cm r v y0 bytes H, verify] at ha
  rw [trace_length_verify]
  cases h : admitted? p d r y0 bytes with
  | none => rw [h] at ha; contradiction
  | some => rfl

end Verifier

end Cryptix.CertiAkita.OracleReplay
