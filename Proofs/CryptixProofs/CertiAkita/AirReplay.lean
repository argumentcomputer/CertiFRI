import Cryptix.CertiAkita.Air
import CryptixProofs.CertiAkita.OuterV2Replay

/-!
# One oracle program through GKR, AIR and column batching

The program ends at a single opening request. It counts every challenge
including work checks and reproduces all early failures. The opening
backend has its own resource and soundness obligations.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)

abbrev Program (n : ℕ) (α : Type) := OracleComp (fun _ : Key n => Digest64) α
abbrev Steps (n : ℕ) (α : Type) := Program n (Option α)

namespace Program

variable {X α β : Type} {n : ℕ}

def lift (f : X → Key n) : OracleComp (fun _ : X => Digest64) α → Program n α
  | .pure a => .pure a
  | .queryBind x k => .queryBind (f x) fun d => lift f (k d)

theorem lift_run (H : Oracle n) (f : X → Key n) (c : OracleComp (fun _ : X => Digest64) α) :
    (lift f c).run H = c.run (fun k => H (f k)) := by
  induction c with
  | pure => rfl
  | queryBind x k ih => rw [lift, OracleComp.run_queryBind, ih]; rfl

theorem lift_cost (f : X → Key n) (c : OracleComp (fun _ : X => Digest64) α)
    {m : ℕ} (h : c.QueryBound m) : (lift f c).QueryBound m := by
  induction c generalizing m with
  | pure => exact OracleComp.queryBound_pure _ _
  | queryBind x k ih =>
    cases m with
    | zero => exact False.elim h
    | succ m => exact fun y => ih y (h y)

theorem lift_trace (H : Oracle n) (f : X → Key n) (c : OracleComp (fun _ : X => Digest64) α) :
    trace H (lift f c) = (trace (fun x => H (f x)) c).map fun p => (f p.1,p.2) := by
  induction c with
  | pure => rfl
  | queryBind x k ih => simp only [lift, trace, ih, List.map_cons]

def next (a : Steps n α) (f : α → Steps n β) : Steps n β :=
  a.bind fun o => match o with
    | none => .pure none
    | some x => f x

theorem next_run (H : Oracle n) (a : Steps n α) (f : α → Steps n β) :
    (next a f).run H = (a.run H).bind (fun x => (f x).run H) := by
  rw [next, OracleComp.run_bind]
  cases a.run H <;> rfl

theorem next_cost (a : Steps n α) (f : α → Steps n β) {i j : ℕ}
    (ha : a.QueryBound i) (hf : ∀ x, (f x).QueryBound j) : (next a f).QueryBound (i+j) := by
  apply OracleComp.QueryBound.bind ha
  rintro (_|x)
  · exact OracleComp.queryBound_pure _ _
  · exact hf x

def draw (h : Head n) (p : Packet) (c : Cursor) : Steps n (Digest64 × Ext) :=
  if bound : c.past.length ≤ n then
    match V2.nonce? p.nonces (4*c.past.length) with
    | none => .pure none
    | some nonce => .queryBind (.draw h c.link c.past bound nonce) fun d =>
      .pure ((OuterRound.draw? d).bind fun r => some (d,r))
  else .pure none

theorem draw_run (H : Oracle n) (h : Head n) (p : Packet) (c : Cursor) :
    (draw h p c).run H = drawWith H h p c := by
  unfold draw drawWith
  split
  · cases V2.nonce? p.nonces (4*c.past.length) <;> rfl
  · rfl

theorem draw_cost (h : Head n) (p : Packet) (c : Cursor) : (draw h p c).QueryBound 1 := by
  unfold draw
  split
  · split
    · trivial
    · intro d; trivial
  · trivial

def weights (h : Head n) (p : Packet) : ℕ → Cursor → Steps n Cursor
  | 0, c => .pure (some c)
  | k+1, c => next (draw h p c) fun x => weights h p k ⟨x.1,c.past ++ [x.2]⟩

theorem weights_run (H : Oracle n) (h : Head n) (p : Packet) (k : ℕ) (c : Cursor) :
    (weights h p k c).run H = weightsWith H h p k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [weights, next_run, draw_run, weightsWith]
    simp only [ih, bind]

theorem weights_cost (h : Head n) (p : Packet) (k : ℕ) (c : Cursor) :
    (weights h p k c).QueryBound k := by
  induction k generalizing c with
  | zero => trivial
  | succ k ih =>
    rw [weights, Nat.add_comm k]
    exact next_cost _ _ (draw_cost ..) (fun _ => ih _)

def batch (ctx : Context) (h : Head n) (p : Packet) (ys : List Ext)
    (lam : Ext) (out : OuterRound.Result) : Steps n Request :=
  if ok : out.point.length = n ∧ out.value = combine ctx h ys lam out.point p.val then
    .queryBind (.batch h out.link out.point ok.1 p.targets p.width p.nonce) fun d =>
      .pure (finish p out d)
  else .pure none

theorem batch_run (H : Oracle n) (ctx : Context) (h : Head n) (p : Packet)
    (ys : List Ext) (lam : Ext) (out : OuterRound.Result) :
    (batch ctx h p ys lam out).run H = batchWith H ctx h p ys lam out := by
  unfold batch batchWith
  split <;> rfl

theorem batch_cost (ctx : Context) (h : Head n) (p : Packet) (ys : List Ext)
    (lam : Ext) (out : OuterRound.Result) : (batch ctx h p ys lam out).QueryBound 1 := by
  unfold batch
  split
  · intro d; trivial
  · trivial

def chain (ctx : Context) (h : Head n) (p : Packet) (c : Cursor) : Steps n Request :=
  if len : c.past.length = n then
    next (draw h p c) fun x =>
      next (lift (.sc h c.past len x.2) ((claim h p x.1 x.2).program .air n))
        (batch ctx h p c.past x.2)
  else .pure none

theorem chain_run (H : Oracle n) (ctx : Context) (h : Head n) (p : Packet) (c : Cursor) :
    (chain ctx h p c).run H = chainWith H ctx h p c := by
  unfold chain chainWith
  split
  · simp only [next_run, draw_run, lift_run, OuterRound.Claim.program_run, batch_run, bind]
  · rfl

theorem chain_cost (ctx : Context) (h : Head n) (p : Packet) (c : Cursor) :
    (chain ctx h p c).QueryBound (1+(n+1)) := by
  unfold chain
  split
  · exact next_cost _ _ (draw_cost ..) (fun _ => next_cost _ _
      (lift_cost _ _ (OuterRound.Claim.program_cost ..)) (fun _ => batch_cost ..))
  · exact OracleComp.queryBound_pure _ _

def after (n : ℕ) (ctx : Context) (p : Packet) (s : OuterGkr.State) : Steps n Request :=
  if size : s.point.length = n+5 then
    let h : Head n := ⟨ctx.anchor,s,size⟩
    next (weights h p n ⟨s.link,[]⟩) (chain ctx h p)
  else .pure none

theorem after_run (H : Oracle n) (ctx : Context) (p : Packet) (s : OuterGkr.State) :
    (after n ctx p s).run H = afterTree H ctx p s := by
  unfold after afterTree
  split
  · simp only [next_run, weights_run, chain_run, bind]
  · rfl

theorem after_cost (n : ℕ) (ctx : Context) (p : Packet) (s : OuterGkr.State) :
    (after n ctx p s).QueryBound (n+(1+(n+1))) := by
  unfold after
  split
  · exact next_cost _ _ (weights_cost ..) (fun _ => chain_cost ..)
  · exact OracleComp.queryBound_pure _ _

end Program

variable {n : ℕ}

def program (n : ℕ) (ctx : Context) (cm : Commitment) (b : ByteArray) : Steps n Request :=
  match parse? n b with
  | none => .pure none
  | some p =>
    let st := bindTrace n ctx cm
    Program.next (Program.lift Key.tree (V2.program st (n+5) p.tree)) (Program.after n st p)

theorem program_run (H : Oracle n) (ctx : Context) (cm : Commitment) (b : ByteArray) :
    (program n ctx cm b).run H = requestWith H ctx cm b := by
  unfold program requestWith
  cases parse? n b with
  | none => rfl
  | some p =>
    simp only [Program.next_run, Program.lift_run, V2.program_run, Program.after_run,
      bind, Option.bind_some]

theorem program_cost (n : ℕ) (ctx : Context) (cm : Commitment) (b : ByteArray) :
    (program n ctx cm b).QueryBound (queries n) := by
  unfold program
  split
  · exact OracleComp.queryBound_pure _ _
  · rw [queries, show V2.queries (n+5) + n + 1 + n + 1 =
      V2.queries (n+5) + (n+(1+(n+1))) by omega]
    exact Program.next_cost _ _ (Program.lift_cost _ _ (V2.program_cost ..))
      (fun _ => Program.after_cost ..)

end Cryptix.CertiAkita.OuterAir
