import Cryptix.CertiAkita.OuterGkr
import Cryptix.CertiAkita.OuterDense

/-!
# Small-table prover for the outer LogUp reduction

For each layer the child columns use the same parent coordinates.
The dense prover enumerates the remaining Boolean cube on each round.
After reproducing the chain challenges, it appends the actual child
evaluations and folds them at the verifier's new low-bit challenges.
-/

namespace Cryptix.CertiAkita.OuterGkr

open Fp128 OuterLogUp Cryptix.CertiBlake2b

def evaluate : List Ext → (Nat → Node) → Node
  | [], f => f 0
  | r :: rs, f => evaluate rs (fun i => foldPair r (f (2*i)) (f (2*i+1)))

def atChildren (fan : Fan) (u : List Ext) (f : Nat → Node) : Children :=
  match fan with
  | .two => .two (evaluate u (fun i => f (2*i))) (evaluate u (fun i => f (2*i+1)))
  | .four => .four (evaluate u (fun i => f (4*i))) (evaluate u (fun i => f (4*i+1)))
      (evaluate u (fun i => f (4*i+2))) (evaluate u (fun i => f (4*i+3)))

theorem atChildren_fan (fan : Fan) (u : List Ext) (f : Nat → Node) :
    (atChildren fan u f).fan = fan := by cases fan <;> rfl

def summand (fan : Fan) (r : List Ext) (lam : Ext) (f : Nat → Node) (u : List Ext) :=
  equality r u * (atChildren fan u f).gate lam

def lookup (table : Array Node) (i : Nat) := table.getD i emptyLeaf

/-- Reconstruct the final partial point from the actual serialized
sum-check and derive the child scalars from the supplied layer table. -/
def finishLayer? (fan : Fan) (n : Nat) (s : State) (table : Array Node)
    (lam : Ext) (proof : ByteArray) : Option (ByteArray × State) := do
  let out ← (claim fan s lam proof).replay fan.stage n
  let c := atChildren fan out.point (lookup table)
  if out.point.length = n ∧ equality s.point out.point * c.gate lam = out.value then
    let next ← descend? out c
    return (proof ++ c.encode, next)
  else none

def proveLayer? (fan : Fan) (n tries : Nat) (s : State) (table : Array Node) :
    Option (ByteArray × State) :=
  if n < 256 ∧ s.point.length = n ∧ table.size = 2^(n+fan.bits) then do
    let link := mixLink fan s
    let lam ← draw? link
    let f := summand fan s.point lam (lookup table)
    let (rounds,_) ← OuterRound.prove? fan.stage n tries link (mix lam s.node)
      (OuterRound.denseMessage fan.stage n f)
    finishLayer? fan n s table lam rounds.proof
  else none

def emit? (s : State) (levels : Array (Array Node)) (tries : Nat) :
    Nat → Option (ByteArray × State)
  | 0 => some (s.node.den.encode, s)
  | 1 => do
    let table ← levels[0]?
    let (packet,next) ← proveLayer? .two 0 tries s table
    return (s.node.den.encode ++ packet, next)
  | d+2 => do
    let (prior,prev) ← emit? s levels tries d
    let table ← levels[(d+1)/2]?
    let (packet,next) ← proveLayer? .four d tries prev table
    return (prior ++ packet, next)

def prove? (ctx : Context) (bits tries : Nat) (groups : Array (List Entry)) :
    Option (ByteArray × State) :=
  if bits ≤ 257 then do
    let tree ← OuterLogUp.prove? ctx.alpha ctx.beta bits groups
    let s ← start? ctx bits tree.root.den
    if s.node = tree.root then emit? s tree.children tries bits else none
  else none

private theorem replay_size {c : OuterRound.Claim} {s : OuterRound.Stage} {n : Nat}
    {out : OuterRound.Result} (h : c.replay s n = some out) : c.proof.size = n * s.size := by
  unfold OuterRound.Claim.replay OuterRound.Claim.replayWith at h
  split at h
  · next ok => exact ok.2
  · cases h

/-- Every emitted layer replays, with children evaluated from the
supplied table at the exact point returned by the chain. -/
theorem proveLayer_sound {fan : Fan} {n tries : Nat} {s : State} {table : Array Node}
    {packet : ByteArray} {next : State}
    (h : proveLayer? fan n tries s table = some (packet,next)) :
    layer? fan n s packet = some next ∧ packet.size = fan.size n ∧
      ∃ out : OuterRound.Result, out.point.length = n ∧
        descend? out (atChildren fan out.point (lookup table)) = some next := by
  unfold proveLayer? at h
  split at h
  · next ok =>
    obtain ⟨lam,hm,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rounds,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    change finishLayer? fan n s table lam rounds.proof = some (packet,next) at h
    unfold finishLayer? at h
    obtain ⟨out,ho,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · next gate =>
      obtain ⟨st,hd,he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      have len := replay_size (c := claim fan s lam rounds.proof) (s := fan.stage) (n := n)
        (out := out) ho
      simp only [claim] at len
      refine ⟨(layer_iff fan n s _ _).mpr ⟨ok.1, ok.2.1, rounds.proof,
        atChildren fan out.point (lookup table), lam, out, len,
        atChildren_fan fan out.point (lookup table), rfl, hm, ho, gate.1, gate.2, hd⟩,
        ?_, out, gate.1, hd⟩
      rw [ByteArray.size_append, len, Children.size, atChildren_fan, Fan.size]
    · cases h
  · cases h

private theorem extract_append {xs : ByteArray} (ys : ByteArray) (i : Nat)
    {j : Nat} (le : j ≤ xs.size) :
    (xs ++ ys).extract i j = xs.extract i j := by
  rw [ByteArray.extract_append, ByteArray.extract_eq_empty_iff.mpr
    (show min (j-xs.size) ys.size ≤ i-xs.size by omega), ByteArray.append_empty]

private theorem walk_append (s : State) (xs ys : ByteArray) (bits : Nat)
    (bound : byteSize bits ≤ xs.size) : walk? s (xs ++ ys) bits = walk? s xs bits := by
  induction bits using byteSize.induct with
  | case1 => rfl
  | case2 => rw [walk?, walk?, extract_append _ _ bound]
  | case3 d ih =>
    have prior : byteSize d ≤ xs.size := Nat.le_trans (Nat.le_add_right _ _) bound
    rw [walk?, walk?, ih prior, extract_append _ _ bound]

theorem emit_sound {s : State} {levels : Array (Array Node)} {tries bits : Nat}
    {bytes : ByteArray} {out : State}
    (h : emit? s levels tries bits = some (bytes,out)) :
    bytes.size = byteSize bits ∧ bytes.extract 0 32 = s.node.den.encode ∧
      walk? s bytes bits = some out := by
  induction bits using byteSize.induct generalizing bytes out with
  | case1 =>
    rw [emit?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Ext.encode_size _, by rw [← Ext.encode_size s.node.den, ByteArray.extract_zero_size], rfl⟩
  | case2 =>
    rw [emit?] at h
    obtain ⟨table,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨packet,next⟩,hp,he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have ⟨pass, size, _⟩ := proveLayer_sound hp
    have sz : byteSize 1 = s.node.den.encode.size + packet.size := by
      rw [byteSize, Ext.encode_size, size]
    refine ⟨by rw [ByteArray.size_append, sz],
      ByteArray.extract_append_eq_left (Ext.encode_size _).symm, ?_⟩
    rw [walk?, ByteArray.extract_append_eq_right (Ext.encode_size _).symm sz]
    exact pass
  | case3 d ih =>
    rw [emit?] at h
    obtain ⟨⟨prior,prev⟩,hprev,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨table,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨packet,next⟩,hp,he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have ⟨pass,size,_⟩ := proveLayer_sound hp
    have ⟨len,start,run⟩ := ih hprev
    have sz : byteSize (d+2) = prior.size + packet.size := by
      rw [byteSize, len, size]
    have low : 32 ≤ prior.size := by
      have hh := congrArg ByteArray.size start
      rw [ByteArray.size_extract, Ext.encode_size] at hh
      omega
    refine ⟨by rw [ByteArray.size_append, sz], by rw [extract_append _ _ low, start], ?_⟩
    rw [walk?, walk_append s _ _ d (Nat.le_of_eq len.symm), run,
      ByteArray.extract_append_eq_right len.symm sz]
    exact pass

/-- Success of the dense prover implies acceptance on the returned
byte string and equality of the complete output state. This theorem
does not give a lower bound on successful nonce search. -/
theorem prove_replay {ctx : Context} {bits tries : Nat} {groups : Array (List Entry)}
    {proof : ByteArray} {out : State}
    (h : prove? ctx bits tries groups = some (proof,out)) :
    replay? ctx bits proof = some out := by
  unfold prove? at h
  split at h
  · next depth =>
    obtain ⟨tree,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hr =>
      obtain ⟨size,header,run⟩ := emit_sound h
      rw [hr] at header
      have read := (Ext.read_iff proof 0 tree.root.den).mpr header
      rw [replay?, ite_eq_left ⟨depth,size⟩, read]
      simp only [bind, Option.bind_some, hs, run]
    · cases h
  · cases h

end Cryptix.CertiAkita.OuterGkr
