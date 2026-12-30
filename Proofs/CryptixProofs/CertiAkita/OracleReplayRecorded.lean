import CryptixProofs.CertiAkita.OracleReplay

/-!
# From accepted Akita frames to recorded queries

An accepted frame determines a canonical opening and an ordered list
of oracle calls. Every completion of a database recording those calls
accepts the same bytes, even when some queries were repeated.
-/

namespace Cryptix.CertiAkita.OracleReplay

open Cryptix.CertiFRI.Qrom

variable {q : ℕ} {σ X Y M : Type}

def roundKeys (next : σ → M → Draw X Y (Fin q × σ)) (H : X → Y) :
    σ → List M → List X
  | _, [] => []
  | s, m :: ms =>
    let d := next s m
    d.key :: roundKeys next H (d.answer H).2 ms

theorem trace_rounds (next : σ → M → Draw X Y (Fin q × σ)) (H : X → Y)
    (s : σ) (ms : List M) :
    trace H (rounds next s ms) = (roundKeys next H s ms).map (fun x => (x, H x)) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [rounds, trace_bind, Draw.trace_ask, Draw.run_ask, trace, List.append_nil,
      ih, roundKeys, List.map_cons, List.singleton_append]

variable [NeZero q]

section Frame

variable (d : Plan q σ X Y) (cm : R q) (r : Point q) (v : Fin q)

/-- Before the prover's final two ring responses, the prefix already
binds the partials and the candidate nonce. -/
def terminalKey (a : Opening q) (H : X → Y) : X :=
  let t := Params.replay (d.oracle H) cm r v a.proof
  (d.finish t.2 a.proof.wClaim a.proof.terminal.partials a.nonce).key

/-- Keys computed by replay on the typed messages, in order. -/
def keys (a : Opening q) (H : X → Y) : List X :=
  let π := a.proof
  let start := d.start cm r v π.opening
  let images := d.bindImages (start.answer H).2 π.images
  let st := (images.answer H).2
  let vr := Oracle.replayRounds (d.oracle H).range st π.range
  let mix := d.combine vr.2 π.sClaim
  [start.key, images.key] ++ roundKeys d.range H st π.range ++
    [mix.key] ++ roundKeys d.fused H (mix.answer H).2 π.fused ++
    [terminalKey d cm r v a H]

variable (p : Params q)

theorem trace_body (a : Opening q) (H : X → Y) :
    trace H (body p d cm r v a) = (keys d cm r v a H).map (fun x => (x, H x)) := by
  simp only [body, trace_bind, Draw.trace_ask, Draw.run_ask, trace, run_rounds,
    trace_rounds, keys, terminalKey, Params.replay, Plan.oracle, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc, List.append_nil, List.nil_append,
    List.cons_append]

end Frame

/-- The canonical transcript is recovered from acceptance of the actual
noninteractive byte verifier, with its original statement and nonce. -/
theorem accepted_trace (p : Params q) (d : Plan q σ X Y) (cm : R q)
    (r : Point q) (v : Fin q) (y0 : Y) (bytes : ByteArray) (H : X → Y)
    (ha : Wire.verifyOpeningBytes p (d.oracle H) cm r v bytes = true) :
    ∃ a, Wire.encodeOpening p (d.oracle H) a = some bytes ∧
      p.verifyOpening (d.oracle H) cm r v a = true ∧
      trace H (verify p d y0 cm r v bytes) =
        (keys d cm r v a H).map (fun x => (x, H x)) := by
  obtain ⟨a, he, hv⟩ := (Wire.verifyOpeningBytes_iff ..).mp ha
  have hg : a.nonce < d.tries ∧ p.sized r a.proof = true := by
    unfold Params.verifyOpening at hv
    dsimp only at hv
    split at hv
    · assumption
    · contradiction
  have hadmit := (admitted_iff p d r y0 H bytes a).mpr ⟨he, hg⟩
  refine ⟨a, he, hv, ?_⟩
  rw [verify, hadmit]
  exact trace_body d cm r v p a H

/-- Even if the database also contains prover entries, any completion
that agrees with it reproduces the verifier verdict. The recording
condition is exactly the one on the reversible verifier registers. -/
theorem verdict_of_recording (p : Params q) (d : Plan q σ X Y) (cm : R q)
    (r : Point q) (v : Fin q) (y0 : Y) (bytes : ByteArray) (H : X → Y)
    (ans : ℕ → Y) (D : X → Option Y)
    (hstep : ∀ k < budget p, ∀ x,
      nextQueryAt ans k (verify p d y0 cm r v bytes) = some x → ans k = H x)
    (hrec : ∀ k < budget p, ∀ x,
      nextQueryAt ans k (verify p d y0 cm r v bytes) = some x → D x = some (ans k))
    (G : X → Y) (hG : ∀ x y, D x = some y → G x = y) :
    Wire.verifyOpeningBytes p (d.oracle G) cm r v bytes =
      Wire.verifyOpeningBytes p (d.oracle H) cm r v bytes := by
  rw [← run_verify p d cm r v y0 bytes G, ← run_verify p d cm r v y0 bytes H]
  apply run_of_trace
  intro x y h
  obtain ⟨k, hk, hx, rfl⟩ :=
    trace_mem_query H ans _ (queryBound_verify p d cm r v y0 bytes) hstep h
  exact hG x _ (hrec k hk x hx)

end Cryptix.CertiAkita.OracleReplay
