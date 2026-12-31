import Cryptix.CertiAkita.AirCost
import CryptixProofs.CertiAkita.AirReplay
import CryptixProofs.CertiAkita.OuterV2Cost

/-! # Exact challenge work of the complete AIR request -/

namespace Cryptix.CertiAkita.OuterAir.Cost

open Fp128 OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64 initState512)
open OracleReplay (trace trace_bind)

variable {n : ℕ} {H : Oracle n} {α β : Type}

def lengths (H : Oracle n) (p : Program n α) : List ℕ :=
  (trace H p).map fun kd => kd.1.input.size

private theorem ask (k : Key n) (f : Digest64 → Program n α) :
    lengths H (OracleComp.queryBind k f) = k.inputSize :: lengths H (f (H k)) := by
  simp only [lengths, trace, List.map_cons, Key.input_size]

private theorem split {p : Steps n α} {f : α → Steps n β} {out : β}
    (run : (Program.next p f).run H = some out) :
    ∃ v, p.run H = some v ∧ (f v).run H = some out ∧
      lengths H (Program.next p f) = lengths H p ++ lengths H (f v) := by
  rw [Program.next_run] at run
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨v,hv,hr,by rw [Program.next, lengths, trace_bind, hv, List.map_append]; rfl⟩

private theorem draw_length {h : Head n} {p : Packet} {c : Cursor} {out : Digest64 × Ext}
    (run : (Program.draw h p c).run H = some out) :
    lengths H (Program.draw h p c) = [422 + n*32 + c.past.length*32] := by
  unfold Program.draw at run ⊢
  split at run
  · next bound =>
    rw [dite_eq_left bound]
    cases he : V2.nonce? p.nonces (4*c.past.length) with
    | none => rw [he] at run; contradiction
    | some nonce => rw [ask]; rfl
  · contradiction

private theorem weights_length (h : Head n) (p : Packet) (k : ℕ) (c : Cursor) {out : Cursor}
    (run : (Program.weights h p k c).run H = some out) :
    lengths H (Program.weights h p k c) = draws n c.past.length k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Program.weights] at run ⊢
    obtain ⟨v,hv,hr,e⟩ := split run
    rw [e,draw_length hv,ih _ hr,draws]
    simp only [List.length_append,List.length_singleton,List.singleton_append]

private theorem round_lengths (h : Head n) (ys : List Ext) (len : ys.length = n) (lam : Ext)
    (c : OuterRound.Claim) (j : ℕ) (link : Digest64) (past : List Ext) (v : Ext)
    {out : OuterRound.Result}
    (run : (Program.lift (.sc h ys len lam) (c.steps .air n j link past v)).run H = some out) :
    lengths H (Program.lift (.sc h ys len lam) (c.steps .air n j link past v)) =
      rounds n past.length j := by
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
      · dsimp only [Key.inputSize]
        rw [ih _ _ _ run,List.length_append,List.length_singleton]
    · contradiction

private theorem sc_length {h : Head n} {ys : List Ext} {len : ys.length = n} {lam : Ext}
    {c : OuterRound.Claim} {out : OuterRound.Result}
    (run : (Program.lift (.sc h ys len lam) (c.program .air n)).run H = some out) :
    lengths H (Program.lift (.sc h ys len lam) (c.program .air n)) =
      rounds n 0 n := by
  unfold OuterRound.Claim.program at run ⊢
  split at run
  · next yes =>
    rw [ite_eq_left yes]
    exact round_lengths h ys len lam c _ _ [] _ run
  · contradiction

private theorem batch_length {ctx : Context} {h : Head n} {p : Packet} {ys : List Ext}
    {lam : Ext} {out : OuterRound.Result} {q : Request}
    (run : (Program.batch ctx h p ys lam out).run H = some q) :
    lengths H (Program.batch ctx h p ys lam out) = [1446 + n*64] := by
  unfold Program.batch at run ⊢
  split at run
  · next ok => rw [dite_eq_left ok,ask,Key.inputSize]; rfl
  · contradiction

private theorem chain_length {ctx : Context} {h : Head n} {p : Packet} {c : Cursor} {q : Request}
    (run : (Program.chain ctx h p c).run H = some q) :
    lengths H (Program.chain ctx h p c) =
      (422 + n*32 + n*32) :: (rounds n 0 n ++ [1446 + 64*n]) := by
  unfold Program.chain at run ⊢
  split at run
  · next len =>
    rw [dite_eq_left len]
    obtain ⟨_,hd,hr,e⟩ := split run
    obtain ⟨_,hc,hb,eq⟩ := split hr
    rw [e,draw_length hd,eq,sc_length hc,batch_length hb,len,Nat.mul_comm 64]
    rfl
  · contradiction

private theorem after_length {ctx : Context} {p : Packet} {s : OuterGkr.State} {q : Request}
    (run : (Program.after n ctx p s).run H = some q) :
    lengths H (Program.after n ctx p s) =
      draws n 0 n ++ ((422+n*32+n*32) :: (rounds n 0 n ++ [1446+64*n])) := by
  unfold Program.after at run ⊢
  split at run
  · next size =>
    rw [dite_eq_left size]
    obtain ⟨_,hw,hc,e⟩ := split run
    rw [e,weights_length _ _ _ _ hw,chain_length hc]
    rfl
  · contradiction

theorem exact_lengths {ctx : Context} {cm : Commitment} {b : ByteArray} {q : Request}
    (ok : requestWith H ctx cm b = some q) :
    lengths H (program n ctx cm b) = schedule n := by
  rw [← program_run] at ok
  unfold program at ok ⊢
  cases h : parse? n b with
  | none => rw [h] at ok; contradiction
  | some p =>
    rw [h] at ok
    obtain ⟨_,ht,ha,e⟩ := split ok
    rw [e,after_length ha,schedule]
    rw [Program.lift_run,V2.program_run] at ht
    rw [← V2.Cost.exact_lengths ht, lengths, Program.lift_trace, List.map_map]
    rfl

theorem exact_queries {ctx : Context} {cm : Commitment} {b : ByteArray} {q : Request}
    (ok : requestWith H ctx cm b = some q) :
    (trace H (program n ctx cm b)).length = queries n := by
  have h := congrArg List.length (exact_lengths ok)
  rwa [lengths,List.length_map,schedule_length] at h

theorem key_iff (k : Key n) (ts : List OuterBlake.Hash.Segment) (d : Digest64) :
    let init := initState512 ByteArray.empty k.domain
    OuterBlake.Hash.check init k.input ts d = true ↔
      ts = OuterBlake.Hash.trace init k.input ∧ k.blake = d := by
  rw [Key.blake_eq]
  exact OuterBlake.Hash.check_iff _ _ _ _

theorem exact_compressions {ctx : Context} {cm : Commitment} {b : ByteArray} {q : Request}
    (ok : requestWith H ctx cm b = some q) :
    ((trace H (program n ctx cm b)).map fun kd =>
      (OuterBlake.Hash.trace (initState512 ByteArray.empty kd.1.domain) kd.1.input).length).sum =
      compressions n := by
  rw [compressions, ← exact_lengths ok, lengths, List.map_map]
  simp only [Function.comp_def, OuterBlake.Hash.trace, OuterBlake.Hash.Blocks.segment_count,
    OuterBlake.Hash.count, V2.Cost.blocks]

end Cryptix.CertiAkita.OuterAir.Cost
