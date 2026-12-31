import Cryptix.CertiAkita.OuterV2
import CryptixProofs.CertiAkita.OuterChain

/-!
# One oracle program for all layers of the indexed GKR verifier

Embed the existing sum-check program into the same 512-bit answer
register as mixing and folding. Failed parsing and failed work checks
take the same branches as the executable verifier.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace trace_bind)

abbrev Program (α : Type) := OracleComp (fun _ : Key => Digest64) α
abbrev Steps := Program (Option State)

namespace Program

variable {X α : Type}

def lift (f : X → Key) : OracleComp (fun _ : X => Digest64) α → Program α
  | .pure a => .pure a
  | .queryBind x k => .queryBind (f x) fun d => lift f (k d)

theorem lift_run (H : Oracle) (f : X → Key) (c : OracleComp (fun _ : X => Digest64) α) :
    (lift f c).run H = c.run (fun k => H (f k)) := by
  induction c with
  | pure => rfl
  | queryBind x k ih => rw [lift, OracleComp.run_queryBind, ih]; rfl

theorem lift_cost (f : X → Key) (c : OracleComp (fun _ : X => Digest64) α)
    {n : ℕ} (h : c.QueryBound n) : (lift f c).QueryBound n := by
  induction c generalizing n with
  | pure => exact OracleComp.queryBound_pure _ _
  | queryBind x k ih =>
    cases n with
    | zero => exact False.elim h
    | succ n => exact fun y => ih y (h y)

theorem lift_trace (H : Oracle) (f : X → Key) (c : OracleComp (fun _ : X => Digest64) α) :
    trace H (lift f c) =
      (trace (fun x => H (f x)) c).map fun pair => (f pair.1,pair.2) := by
  induction c with
  | pure => rfl
  | queryBind x k ih => simp only [lift, trace, ih, List.map_cons]

/-- Continue a successful computation or stop before any further query. -/
def next (a : Program (Option α)) (f : α → Steps) : Steps :=
  a.bind fun o => match o with
    | none => .pure none
    | some x => f x

theorem next_run (H : Oracle) (a : Program (Option α)) (f : α → Steps) :
    (next a f).run H = (a.run H).bind (fun x => (f x).run H) := by
  rw [next, OracleComp.run_bind]
  cases a.run H <;> rfl

theorem next_cost (a : Program (Option α)) (f : α → Steps) {n m : ℕ}
    (ha : a.QueryBound n) (hf : ∀ x, (f x).QueryBound m) : (next a f).QueryBound (n+m) := by
  apply OracleComp.QueryBound.bind ha
  rintro (_|x)
  · exact OracleComp.queryBound_pure _ _
  · exact hf x

def foldSteps (l : Layer) (link : Digest64) (v : Ext) (c : Children)
    (loNonce hiNonce : Nonce) : Steps :=
  .queryBind (.lo l link v c loNonce) fun lo =>
    match OuterRound.draw? lo with
    | none => .pure none
    | some x =>
      match c with
      | .two a b => .pure (some ⟨lo,x :: l.point,foldPair x a b⟩)
      | .four a b u w =>
        .queryBind (.hi l lo c hiNonce) fun hi =>
          .pure ((OuterRound.draw? hi).bind fun y => some
            ⟨hi,x :: y :: l.point,foldQuad x y a b u w⟩)

theorem fold_run (H : Oracle) (l : Layer) (link : Digest64) (v : Ext) (c : Children)
    (loNonce hiNonce : Nonce) :
    (foldSteps l link v c loNonce hiNonce).run H =
      descendWith H l link v c loNonce hiNonce := by
  cases c <;> simp only [foldSteps, OracleComp.run_queryBind, descendWith] <;>
    split <;> simp_all only [bind, Option.bind_none, Option.bind_some, OracleComp.run_pure,
      OracleComp.run_queryBind] <;> rfl

theorem fold_cost (l : Layer) (link : Digest64) (v : Ext) (c : Children)
    (loNonce hiNonce : Nonce) :
    (foldSteps l link v c loNonce hiNonce).QueryBound c.fan.bits := by
  cases c <;> rw [foldSteps] <;> intro d <;> dsimp only <;> split
  · trivial
  · trivial
  · trivial
  · intro y; trivial

def last (l : Layer) (p : Packet l.fan) (lam : Ext) (out : OuterRound.Result) : Steps :=
  if h : out.point.length = l.n ∧
      equality l.point out.point * p.children.gate lam = out.value then
    foldSteps (l.atPoint out.point h.1) out.link out.value p.children p.lo p.hi
  else .pure none

theorem last_run (H : Oracle) (l : Layer) (p : Packet l.fan) (lam : Ext)
    (out : OuterRound.Result) : (last l p lam out).run H = l.finish H p lam out := by
  unfold last Layer.finish
  split
  · apply fold_run
  · rfl

def chain (l : Layer) (p : Packet l.fan) (seed : Digest64) (lam : Ext) (v : Node) :
    OuterRound.Claim := ⟨seed,mix lam v,p.chain⟩

def layer (l : Layer) (link : Digest64) (v : Node) (p : Packet l.fan) : Steps :=
  .queryBind (.mc l link v p.mc) fun seed =>
    match OuterRound.draw? seed with
    | none => .pure none
    | some lam =>
      next (lift (.sc l lam) ((chain l p seed lam v).program l.fan.stage l.n))
        (last l p lam)

theorem layer_run (H : Oracle) (l : Layer) (link : Digest64) (v : Node) (p : Packet l.fan) :
    (layer l link v p).run H = l.run H link v p := by
  simp only [layer, OracleComp.run_queryBind, Layer.run]
  split
  · next h => simp only [h, bind, Option.bind_none, OracleComp.run_pure]
  · next lam h =>
    rw [next_run, lift_run, OuterRound.Claim.program_run]
    simp only [h, bind, Option.bind_some, chain, last_run]

theorem layer_cost (l : Layer) (link : Digest64) (v : Node) (p : Packet l.fan) :
    (layer l link v p).QueryBound (l.n + l.fan.bits + 1) := by
  rw [layer, OracleComp.queryBound_queryBind_succ]
  intro seed
  split
  · exact OracleComp.queryBound_pure _ _
  · apply next_cost _ _ (lift_cost _ _ (OuterRound.Claim.program_cost ..))
    intro out
    unfold last
    split
    · apply OracleComp.QueryBound.mono _ (congrArg Fan.bits p.shape).le
      apply fold_cost
    · exact OracleComp.queryBound_pure _ _

def packet (anchor : Digest64) (fan : Fan) (n remain : ℕ)
    (b : ByteArray) (s : State) : Steps :=
  if h : n < 256 ∧ remain < 256 ∧ s.point.length = n then
    match parse? fan n b with
    | none => .pure none
    | some p =>
      layer ⟨fan,n,remain,anchor,s.point,h.1,h.2.1,h.2.2⟩ s.link s.node p
  else .pure none

theorem packet_run (H : Oracle) (anchor : Digest64) (fan : Fan) (n remain : ℕ)
    (b : ByteArray) (s : State) :
    (packet anchor fan n remain b s).run H = layerWith H anchor fan n remain s b := by
  unfold packet layerWith
  split
  · cases parse? fan n b with
    | none => rfl
    | some p => exact layer_run H _ _ _ _
  · rfl

theorem packet_cost (anchor : Digest64) (fan : Fan) (n remain : ℕ)
    (b : ByteArray) (s : State) :
    (packet anchor fan n remain b s).QueryBound (n + fan.bits + 1) := by
  unfold packet
  split
  · split
    · exact OracleComp.queryBound_pure _ _
    · exact layer_cost _ _ _ _
  · exact OracleComp.queryBound_pure _ _

def walk (anchor : Digest64) (s : State) (b : ByteArray) : ℕ → ℕ → Steps
  | 0, _ => .pure (some s)
  | 1, k => packet anchor .two 0 k (b.extract 32 (byteSize 1)) s
  | d+2, k => next (walk anchor s b d (k+1))
      (packet anchor .four d k (b.extract (byteSize d) (byteSize (d+2))))

theorem walk_run (H : Oracle) (anchor : Digest64) (s : State) (b : ByteArray) (n k : ℕ) :
    (walk anchor s b n k).run H = walkWith H anchor s b n k := by
  induction n using OuterLogUp.layerWidths.induct generalizing k with
  | case1 => rfl
  | case2 => exact packet_run H _ _ _ _ _ _
  | case3 d ih =>
    rw [walk, next_run, ih, walkWith]
    simp only [packet_run, bind]

theorem walk_cost (anchor : Digest64) (s : State) (b : ByteArray) (n k : ℕ) :
    (walk anchor s b n k).QueryBound (queries n) := by
  induction n using OuterLogUp.layerWidths.induct generalizing k with
  | case1 => trivial
  | case2 => exact packet_cost _ _ _ _ _ _
  | case3 d ih =>
    rw [walk, queries]
    exact next_cost _ _ (ih _) (fun _ => packet_cost _ _ _ _ _ _)

end Program

def program (ctx : Context) (bits : ℕ) (proof : ByteArray) : Steps :=
  match initial? ctx bits proof with
  | none => .pure none
  | some s => Program.walk ctx.anchor s proof bits 0

theorem program_run (H : Oracle) (ctx : Context) (bits : ℕ) (proof : ByteArray) :
    (program ctx bits proof).run H = replayWith H ctx bits proof := by
  unfold program replayWith
  cases initial? ctx bits proof with
  | none => rfl
  | some s => exact Program.walk_run H _ _ _ _ _

theorem program_cost (ctx : Context) (bits : ℕ) (proof : ByteArray) :
    (program ctx bits proof).QueryBound (queries bits) := by
  unfold program
  split
  · exact OracleComp.queryBound_pure _ _
  · apply Program.walk_cost

end Cryptix.CertiAkita.OuterGkr.V2
