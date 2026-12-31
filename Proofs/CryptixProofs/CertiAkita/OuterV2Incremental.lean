import CryptixProofs.CertiAkita.OuterV2Invariant

/-!
# Equivalence of the incremental and reference GKR chains

The stored child table determines the same message at every iteration.
Both drivers then call exactly the same nonce search on the same key.
A successful round appends one challenge and advances the invariant.
A failed round terminates both computations at the same point.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

/-- The last coordinate is always present after a successful round. -/
private theorem append_point {l : Layer} {tries : Nat} {anchor : Digest64} {lam : Ext}
    {prev next : OuterRound.Result} {m : OuterRound.Message} {packet : ByteArray}
    (h : Prover.round? l tries anchor lam prev m = some (packet,next)) :
    ∃ r, next.point = prev.point ++ [r] := by
  unfold Prover.round? at h
  dsimp only at h
  split at h
  · obtain ⟨⟨_,_,r⟩,_,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    exact ⟨r,rfl⟩
  · cases h

/-- The loop body used by the reference prover, including byte order. -/
private def originalStep (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (original : Array Node) (_ : Nat) (s : OuterRound.Result × ByteArray) :
    Option (ForInStep (OuterRound.Result × ByteArray)) := do
  let message := fastMessage l.fan l.n l.point lam (lookup original)
  let (packet, next) ← Prover.round? l tries anchor lam s.1 (message s.1.point s.1.value)
  return .yield (next, s.2 ++ packet)

/-- The full state and accumulated proof agree after any remaining
suffix of the reference loop. -/
private theorem loop_eq (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (original : Array Node) (indices : List Nat)
    (prev : OuterRound.Result) (before : ByteArray) (table : Array Node)
    (ok : Valid l.fan indices.length original table prev.point) :
    loop? l tries anchor lam indices.length prev before table =
      forIn indices (prev,before) (originalStep l tries anchor lam original) := by
  induction indices generalizing prev before table with
  | nil => rfl
  | cons i rest ih =>
    rw [List.length_cons, loop?, List.forIn_cons]
    dsimp only [originalStep]
    rw [message_eq l lam ok prev.value]
    cases hr : Prover.round? l tries anchor lam prev
        (fastMessage l.fan l.n l.point lam (lookup original) prev.point prev.value) with
    | none => rfl
    | some output =>
      obtain ⟨packet,next⟩ := output
      obtain ⟨r,point⟩ := append_point hr
      simp only [Option.bind_eq_bind, Option.bind_some, pure, point, List.getLast?_concat]
      apply ih
      rw [point]
      exact advance ok r

/-- Byte-for-byte equivalence, including equality of the final link,
point, value and any search failure. -/
theorem chain_eq (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (node : Node) (table : Array Node) (size : table.size = 2^(l.n+l.fan.bits)) :
    chain? l tries anchor lam node table = Prover.chain? l tries anchor lam node table := by
  let ns := List.range' ([:l.n] : Std.Legacy.Range).start [:l.n].size [:l.n].step
  have len : ns.length = l.n := by simp [ns, Std.Legacy.Range.size]
  let start : OuterRound.Result := ⟨anchor, [], mix lam node⟩
  have ok : Valid l.fan ns.length table table start.point := by
    rw [len]
    exact initial _ _ _ size
  have run := loop_eq l tries anchor lam table ns start .empty table ok
  rw [len] at run
  unfold chain? Prover.chain?
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range', run]
  rfl

end Cryptix.CertiAkita.OuterGkr.V2.Cache
