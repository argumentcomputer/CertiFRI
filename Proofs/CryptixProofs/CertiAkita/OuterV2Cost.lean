import Cryptix.CertiAkita.OuterV2Cost
import CryptixProofs.CertiAkita.OuterV2Replay
import CryptixProofs.CertiAkita.OuterHash
import CryptixProofs.CertiAkita.OuterKey

/-!
# The measured key lengths of every successful GKR run

The trace carries the actual requests, including repeated calls. Prove
the entire vector of preimage lengths before taking totals. Every fixed
size in the worksheet is connected to the executable framing theorem.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cost

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64 initState512)
open OracleReplay (trace trace_bind)

variable {H : Oracle} {α : Type}

def lengths (H : Oracle) (p : Program α) : List ℕ :=
  (trace H p).map fun kd => kd.1.input.size

private theorem ask (k : Key) (f : Digest64 → Program α) :
    lengths H (OracleComp.queryBind k f) = k.inputSize :: lengths H (f (H k)) := by
  simp only [lengths, trace, List.map_cons, Key.input_size]

private theorem split {p : Program (Option α)} {f : α → Steps} {out : State}
    (run : (Program.next p f).run H = some out) :
    ∃ v, p.run H = some v ∧ (f v).run H = some out ∧
      lengths H (Program.next p f) = lengths H p ++ lengths H (f v) := by
  rw [Program.next_run] at run
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨v,hv,hr,by rw [Program.next, lengths, trace_bind, hv, List.map_append]; rfl⟩

private theorem chain_steps (l : Layer) (lam : Ext) (c : OuterRound.Claim)
    (j : ℕ) (link : Digest64) (past : List Ext) (v : Ext) {out : OuterRound.Result}
    (run : (Program.lift (.sc l lam)
      (c.steps l.fan.stage l.n j link past v)).run H = some out) :
    lengths H (Program.lift (.sc l lam) (c.steps l.fan.stage l.n j link past v)) =
      rounds l.fan l.n past.length j := by
  induction j generalizing link past v with
  | zero => rfl
  | succ j ih =>
    rw [OuterRound.Claim.steps] at run ⊢
    dsimp only at run ⊢
    split at run
    · next fits =>
      rw [dite_eq_left fits, Program.lift, ask, rounds]
      rw [Program.lift, OracleComp.run_queryBind] at run
      split at run
      · contradiction
      · next r y _ =>
        dsimp only [Key.inputSize]
        rw [ih _ _ _ run, List.length_append, List.length_singleton]
    · contradiction

private theorem chain_length (l : Layer) (lam : Ext) (c : OuterRound.Claim)
    {out : OuterRound.Result}
    (run : (Program.lift (.sc l lam) (c.program l.fan.stage l.n)).run H = some out) :
    lengths H (Program.lift (.sc l lam) (c.program l.fan.stage l.n)) =
      rounds l.fan l.n 0 l.n := by
  unfold OuterRound.Claim.program at run ⊢
  split at run
  · next yes =>
    rw [ite_eq_left yes]
    exact chain_steps l lam c _ _ [] _ run
  · contradiction

private theorem fold_length (l : Layer) (link : Digest64) (v : Ext) (c : Children)
    (ln hn : Nonce) {out : State}
    (run : (Program.foldSteps l link v c ln hn).run H = some out) :
    lengths H (Program.foldSteps l link v c ln hn) = folds c.fan l.n := by
  rw [Program.foldSteps, OracleComp.run_queryBind] at run
  rw [Program.foldSteps, ask]
  split at run
  · contradiction
  · next x _ =>
    cases c with
    | two => rfl
    | four => rw [ask]; rfl

private theorem last_length (l : Layer) (p : Packet l.fan) (lam : Ext) (o : OuterRound.Result)
    {out : State} (run : (Program.last l p lam o).run H = some out) :
    lengths H (Program.last l p lam o) = folds l.fan l.n := by
  unfold Program.last at run ⊢
  split at run
  · next h =>
    rw [dite_eq_left h, fold_length _ _ _ _ _ _ run, p.shape]
    rfl
  · contradiction

private theorem layer_length (l : Layer) (link : Digest64) (v : Node) (p : Packet l.fan)
    {out : State} (run : (Program.layer l link v p).run H = some out) :
    lengths H (Program.layer l link v p) = layer l.fan l.n := by
  rw [Program.layer, OracleComp.run_queryBind] at run
  rw [Program.layer, ask, layer]
  split at run
  · contradiction
  · next lam _ =>
    obtain ⟨o,hr,hl,eq⟩ := split run
    rw [eq, chain_length _ _ _ hr, last_length _ _ _ _ hl]
    rfl

private theorem packet_length (anchor : Digest64) (fan : Fan) (n k : ℕ) (b : ByteArray)
    (s : State) {out : State} (run : (Program.packet anchor fan n k b s).run H = some out) :
    lengths H (Program.packet anchor fan n k b s) = layer fan n := by
  unfold Program.packet at run ⊢
  split at run
  · next size =>
    rw [dite_eq_left size]
    cases hp : parse? fan n b with
    | none => rw [hp] at run; contradiction
    | some p =>
      rw [hp] at run
      exact layer_length _ _ _ _ run
  · contradiction

private theorem walk_length (anchor : Digest64) (s : State) (b : ByteArray) (n k : ℕ)
    {out : State} (run : (Program.walk anchor s b n k).run H = some out) :
    lengths H (Program.walk anchor s b n k) = schedule n := by
  induction n using OuterLogUp.layerWidths.induct generalizing k out with
  | case1 => rfl
  | case2 => exact packet_length _ _ _ _ _ _ run
  | case3 d ih =>
    rw [Program.walk] at run ⊢
    obtain ⟨prev,hp,hl,eq⟩ := split run
    rw [eq, ih _ hp, packet_length _ _ _ _ _ _ hl, schedule]

theorem exact_lengths {ctx : Context} {bits : ℕ} {b : ByteArray} {out : State}
    (ok : replayWith H ctx bits b = some out) :
    lengths H (program ctx bits b) = schedule bits := by
  rw [← program_run] at ok
  unfold program at ok ⊢
  cases hs : initial? ctx bits b with
  | none => rw [hs] at ok; contradiction
  | some s =>
    rw [hs] at ok
    exact walk_length _ _ _ _ _ ok

theorem exact_queries {ctx : Context} {bits : ℕ} {b : ByteArray} {out : State}
    (ok : replayWith H ctx bits b = some out) :
    (trace H (program ctx bits b)).length = queries bits := by
  have h := congrArg List.length (exact_lengths ok)
  rwa [lengths, List.length_map, schedule_length] at h

/-- The V2 transcript's individual digests have a checked sequence of
compression traces. This is deterministic correctness for BLAKE2b. -/
theorem key_iff (k : Key) (ts : List OuterBlake.Hash.Segment) (d : Digest64) :
    let init := initState512 ByteArray.empty personal
    OuterBlake.Hash.check init k.input ts d = true ↔
      ts = OuterBlake.Hash.trace init k.input ∧ k.blake = d :=
  OuterBlake.Hash.check_iff _ _ _ _

theorem exact_compressions {ctx : Context} {bits : ℕ} {b : ByteArray} {out : State}
    (ok : replayWith H ctx bits b = some out) :
    ((trace H (program ctx bits b)).map fun kd =>
      (OuterBlake.Hash.trace (initState512 ByteArray.empty personal) kd.1.input).length).sum =
      compressions bits := by
  rw [compressions, ← exact_lengths ok, lengths, List.map_map]
  simp only [Function.comp_def, OuterBlake.Hash.trace, OuterBlake.Hash.Blocks.segment_count,
    OuterBlake.Hash.count, blocks]

end Cryptix.CertiAkita.OuterGkr.V2.Cost
