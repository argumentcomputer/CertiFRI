import Cryptix.CertiAkita.WorkSearch
import Cryptix.CertiAkita.OuterV2Table

/-!
# Reference prover for indexed GKR with work at every draw

The parent point stays fixed while the sum-check builds its partial
point. Both fold requests bind the completed point and all child
evaluations. The trusted schedule determines the fan, parent depth
and number of four-way layers still below each query.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

namespace Prover

/-- Use a fresh bounded four-byte nonce search for each key. A successful
reply determines both the next BLAKE2b-512 link and the extension scalar. -/
def search? (tries : Nat) (key : Nonce → Key) : WorkSearch.Result :=
  WorkSearch.search tries (fun x => (key x).blake)

def cached? (tries : Nat) (key : Nonce → Key) (pre post : ByteArray)
    (_frame : ∀ x, (key x).input = pre ++ (x.val ++ post)) : WorkSearch.Result :=
  WorkSearch.cached tries personal pre post

theorem cached_eq (tries : Nat) (key : Nonce → Key) (pre post : ByteArray)
    (frame : ∀ x, (key x).input = pre ++ (x.val ++ post)) :
    cached? tries key pre post frame = search? tries key :=
  WorkSearch.cached_eq tries personal pre post _ fun x => by rw [Key.blake, frame]

def round? (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (prev : OuterRound.Result) (m : OuterRound.Message) :
    Option (ByteArray × OuterRound.Result) := do
  let body := Ext.encodeList (m.constant :: m.higher)
  if h : body.size + 4 = l.fan.stage.size ∧ prev.point.length ≤ l.n then
    let key := fun nonce : Nonce =>
      Key.sc l lam ⟨anchor, prev.link, prev.value, body ++ nonce.val, prev.point,
        by rw [ByteArray.size_append, nonce.property, h.1], h.2⟩
    let pre := octet 1 ++ l.frame (lam.encode ++ WorkSearch.sc l.n l.fan.stage anchor prev body)
    let (nonce, link, r) ← cached? tries key pre (Ext.encodeList prev.point) (by
      intro x
      simp only [key, Key.input, Layer.frame, pre, WorkSearch.sc, OuterRound.Key.input,
        OuterRound.Key.request, OuterRound.Request.input, ByteArray.append_assoc]
      rfl)
    return (body ++ nonce.val, ⟨link, prev.point ++ [r], m.next prev.value r⟩)
  else none

/-- The mixing digest anchors the nested chain. Its first claim is the
random linear combination of the current numerator and denominator. -/
def chain? (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (node : Node) (table : Array Node) : Option (OuterRound.Claim × OuterRound.Result) := do
  let message := fastMessage l.fan l.n l.point lam (lookup table)
  let initial := mix lam node
  let mut out : OuterRound.Result := ⟨anchor, [], initial⟩
  let mut proof := ByteArray.empty
  for _ in [0:l.n] do
    let (packet, next) ← round? l tries anchor lam out (message out.point out.value)
    proof := proof ++ packet
    out := next
  return (⟨anchor, initial, proof⟩, out)

def folds? (l : Layer) (tries : Nat) (out : OuterRound.Result) (c : Children)
    (prior : ByteArray) : Option (ByteArray × State) := do
  let child := octet (fanTag c.fan) ++ c.encode
  let pre := octet 2 ++ l.frame (out.link.toBytes ++ out.value.encode ++ child)
  let (low, loDigest, x) ← cached? tries (Key.lo l out.link out.value c) pre .empty (by
    intro nonce
    simp only [Key.input, pre, child, childrenFrame, Layer.frame,
      ByteArray.append_empty, ByteArray.append_assoc])
  let packet := prior ++ c.encode ++ low.val
  match c with
  | .two a b => return (packet, ⟨loDigest, x :: out.point, foldPair x a b⟩)
  | .four a b c' d =>
    let highPre := octet 3 ++ l.frame (loDigest.toBytes ++ child)
    let (high, hiDigest, y) ← cached? tries (Key.hi l loDigest c) highPre .empty (by
      intro nonce
      simp only [Key.input, highPre, child, childrenFrame, Layer.frame,
        ByteArray.append_empty, ByteArray.append_assoc])
    return (packet ++ high.val, ⟨hiDigest, x :: y :: out.point, foldQuad x y a b c' d⟩)

abbrev Driver := Layer → Nat → Digest64 → Ext → Node → Array Node →
  Option (OuterRound.Claim × OuterRound.Result)

abbrev EmitLayer := Digest64 → Fan → Nat → Nat → Nat → State → Array Node →
  Option (ByteArray × State)

/-- The original and incremental provers differ only in how they compute
the sum-check messages on the current partial point. -/
def layerBy (driver : Driver) (anchor : Digest64) (fan : Fan) (n remain tries : Nat)
    (s : State) (table : Array Node) : Option (ByteArray × State) := do
  if h : n < 256 ∧ remain < 256 ∧ s.point.length = n ∧ table.size = 2^(n+fan.bits) then
    let l : Layer := ⟨fan, n, remain, anchor, s.point, h.1, h.2.1, h.2.2.1⟩
    let pre := octet 0 ++ l.frame (s.link.toBytes ++ s.node.num.encode ++ s.node.den.encode)
    let (mc, mixDigest, lam) ← cached? tries (Key.mc l s.link s.node) pre .empty (by
      intro nonce
      simp only [Key.input, pre, Layer.frame, ByteArray.append_empty, ByteArray.append_assoc])
    let (chain, out) ← driver l tries mixDigest lam s.node table
    if len : out.point.length = n then
      let c := fastChildren fan out.point (lookup table)
      if equality s.point out.point * c.gate lam != out.value then return ← none
      let next := l.atPoint out.point len
      folds? next tries out c (mc.val ++ chain.proof)
    else none
  else none

abbrev layer? := layerBy chain?

/-- Recursing toward the root increments the remaining depth. Emit
the root first, then append one layer per level on the way back. -/
def emitBy (step : EmitLayer) (anchor : Digest64) (s : State) (levels : Array (Array Node)) (tries : Nat) :
    Nat → Nat → Option (ByteArray × State)
  | 0, _ => some (s.node.den.encode, s)
  | 1, remain => do
    let table ← levels[0]?
    let (packet, next) ← step anchor .two 0 remain tries s table
    return (s.node.den.encode ++ packet, next)
  | d+2, remain => do
    let (prior, prev) ← emitBy step anchor s levels tries d (remain+1)
    let table ← levels[(d+1)/2]?
    let (packet, next) ← step anchor .four d remain tries prev table
    return (prior ++ packet, next)

abbrev emit? := emitBy layer?

def generateBy (step : EmitLayer) (ctx : Context) (bits tries : Nat) (groups : Array (List Entry)) :
    Option (ByteArray × State) := do
  if bits > 257 || tries > 2^32 then return ← none
  let tree ← OuterLogUp.prove? ctx.alpha ctx.beta bits groups
  let s ← OuterGkr.start? ctx bits tree.root.den
  if s.node != tree.root then return ← none
  emitBy step ctx.anchor s tree.children tries bits 0

abbrev generate? := generateBy layer?

private theorem shape {ctx : Context} {bits tries : Nat} {groups : Array (List Entry)}
    {result : ByteArray × State} (h : generate? ctx bits tries groups = some result) :
    bits ≤ 257 ∧ groups.size = 2^bits := by
  unfold generate? generateBy at h
  split at h
  · cases h
  next bound =>
    obtain ⟨tree, built, _⟩ := Option.bind_eq_some_iff.mp h
    have small : bits ≤ 257 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at bound
      exact Nat.le_of_not_lt bound.1
    refine ⟨small, ?_⟩
    unfold OuterLogUp.prove? at built
    split at built
    · assumption
    · cases built

end Prover

/-- The public reference prover recomputes the final leaf claim and
checks the entire emitted frame before returning it. Exhaustion of any
one nonce search rejects the proof attempt. -/
def checked? (ctx : Context) (bits : Nat) (groups : Array (List Entry))
    (generated : Option (ByteArray × State)) : Option (ByteArray × State) := do
  let (proof, out) ← generated
  if replay? ctx bits proof = some out ∧ checkLeaf ctx groups out = true then
    return (proof, out)
  else none

def prove? (ctx : Context) (bits tries : Nat) (groups : Array (List Entry)) :=
  checked? ctx bits groups (Prover.generate? ctx bits tries groups)

theorem prove_checked {ctx : Context} {bits tries : Nat} {groups : Array (List Entry)}
    {proof : ByteArray} {out : State} (h : prove? ctx bits tries groups = some (proof,out)) :
    replay? ctx bits proof = some out ∧ out.point.length = bits ∧
      out.node = evaluate out.point (lookup (groups.map (group ctx.alpha ctx.beta))) := by
  unfold prove? checked? at h
  obtain ⟨⟨b, s⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next check =>
    cases h
    exact ⟨check.1, replay_length check.1, of_decide_eq_true check.2⟩
  · cases h

theorem prove_replay {ctx : Context} {bits tries : Nat} {groups : Array (List Entry)}
    {proof : ByteArray} {out : State} (h : prove? ctx bits tries groups = some (proof,out)) :
    replay? ctx bits proof = some out :=
  (prove_checked h).1

/-- Success suffices for the public-table verifier with the same
groups, context and depth. No guarantee of nonce-search success is used. -/
theorem prove_verifyTable {ctx : Context} {bits tries : Nat} {groups : Array (List Entry)}
    {proof : ByteArray} {out : State} (h : prove? ctx bits tries groups = some (proof,out)) :
    verifyTable ctx bits groups proof = true := by
  obtain ⟨run, _, leaf⟩ := prove_checked h
  unfold prove? checked? at h
  obtain ⟨_, generated, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨depth, size⟩ := Prover.shape generated
  exact (verifyTable_iff ..).mpr ⟨depth, size, out, run, leaf⟩

end Cryptix.CertiAkita.OuterGkr.V2
