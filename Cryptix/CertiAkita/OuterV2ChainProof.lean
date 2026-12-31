import Cryptix.CertiAkita.OuterV2Prover

/-!
# Replay of the indexed GKR prover's actual sum-check loop

The nonce search and chain traverse the executable ranges directly.
For each successful iteration the emitted bytes reconstruct the same
query, digest, challenge, partial point and next claim. The proof does
not use the final prover self-check.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Prover

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

/-- A successful search returns the digest at the reported nonce and
the scalar decoded from that digest, including the work check. -/
theorem search_sound {tries : Nat} {key : Nonce → Key} {nonce : Nonce}
    {digest : Digest64} {r : Ext} (h : search? tries key = some (nonce,digest,r)) :
    digest = (key nonce).blake ∧ OuterRound.draw? digest = some r := by
  unfold search? at h
  split at h
  · contradiction
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize List.range' _ _ _ = ns at h
  induction ns with
  | nil => simp at h
  | cons i rest ih =>
    rw [List.forIn_cons] at h
    dsimp only [bind, pure, Id.run] at h
    cases hd : OuterRound.draw? (key ⟨le 4 i, le_size 4 i⟩).blake with
    | none => rw [hd] at h; exact ih h
    | some u => rw [hd] at h; cases h; exact ⟨rfl, hd⟩

/-- Replaying the current packet gives the same continuation for any
number of remaining rounds. Only the current frame is inspected. -/
private theorem round_replay {l : Layer} {tries : Nat} {anchor : Digest64} {lam : Ext}
    {prev next : OuterRound.Result} {m : OuterRound.Message} {packet : ByteArray}
    (h : round? l tries anchor lam prev m = some (packet,next)) :
    packet.size = l.fan.stage.size ∧ next.point.length = prev.point.length+1 ∧
      ∀ c : OuterRound.Claim, ∀ j, c.anchor = anchor →
        c.frame l.fan.stage prev.point.length = packet →
        c.walk (fun k => (Key.sc l lam k).blake) (j+1) prev.link prev.point prev.value =
          c.walk (fun k => (Key.sc l lam k).blake) j next.link next.point next.value := by
  unfold round? at h
  dsimp only at h
  split at h
  · next bounds =>
    obtain ⟨⟨nonce,link,r⟩,found,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    obtain ⟨digest,draw⟩ := search_sound found
    have size : (m.encode nonce.val).size = l.fan.stage.size := by
      rw [OuterRound.Message.encode, ByteArray.size_append, nonce.property, bounds.1]
    have width : m.higher.length + 1 = l.fan.stage.degree := by
      have hwidth := bounds.1
      rw [Ext.encodeList_size, List.length_cons, OuterRound.Stage.size] at hwidth
      omega
    have parse : l.fan.stage.parse? (m.encode nonce.val) = some m :=
      (OuterRound.Stage.parse_iff ..).mpr ⟨width, nonce.val, nonce.property, rfl⟩
    refine ⟨size, by simp, ?_⟩
    intro c j start atFrame
    rw [OuterRound.Claim.walk]
    dsimp only
    have ok : (c.frame l.fan.stage prev.point.length).size = l.fan.stage.size ∧
        prev.point.length ≤ l.n := ⟨(congrArg ByteArray.size atFrame).trans size,bounds.2⟩
    rw [dite_eq_left ok]
    simp only [OuterRound.Message.encode] at parse
    simp only [atFrame, start, ← digest, OuterRound.Key.request, OuterRound.Request.reply?,
      parse, draw, bind, pure, Option.bind_some]
  · cases h

/-- The verifier reads the packet that follows the already emitted
prefix. Appending any remaining packets leaves this slice intact. -/
private theorem frame_middle (c : OuterRound.Claim) (s : OuterRound.Stage) (i : Nat)
    (before packet tail : ByteArray) (h : c.proof = before ++ packet ++ tail)
    (start : before.size = i * s.size) (size : packet.size = s.size) :
    c.frame s i = packet := by
  have stop : (i+1) * s.size = before.size + packet.size := by
    rw [Nat.succ_mul, start, size]
  rw [OuterRound.Claim.frame, h, ByteArray.extract_append,
    ByteArray.extract_append_eq_right start.symm stop]
  rw [ByteArray.size_append, stop, Nat.sub_self, ByteArray.extract_eq_empty_iff.mpr
    (by omega), ByteArray.append_empty]

/-- The unchanged body of the executable chain loop. -/
private def step (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (message : List Ext → Ext → OuterRound.Message) (_ : Nat)
    (s : OuterRound.Result × ByteArray) : Option (ForInStep (OuterRound.Result × ByteArray)) := do
  let (packet,next) ← round? l tries anchor lam s.1 (message s.1.point s.1.value)
  return .yield (next,s.2 ++ packet)

/-- Replay a suffix starting at the current partial point. Even after
all appends, the original prefix is preserved, each frame starts on
its scheduled boundary, and the final verifier state is exact. -/
private theorem loop_replay (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (message : List Ext → Ext → OuterRound.Message) (indices : List Nat)
    (prev : OuterRound.Result) (before : ByteArray) (out : OuterRound.Result) (bytes : ByteArray)
    (aligned : before.size = prev.point.length * l.fan.stage.size)
    (run : forIn indices (prev,before) (step l tries anchor lam message) = some (out,bytes)) :
    (∃ tail, bytes = before ++ tail) ∧
      bytes.size = before.size + indices.length * l.fan.stage.size ∧
      ∀ initial, (OuterRound.Claim.mk anchor initial bytes).walk
        (fun k => (Key.sc l lam k).blake) indices.length prev.link prev.point prev.value = some out := by
  induction indices generalizing prev before with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨⟨.empty,ByteArray.append_empty.symm⟩,by simp,fun _ => rfl⟩
  | cons i rest ih =>
    rw [List.forIn_cons] at run
    obtain ⟨st,hs,tailRun⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨packet,next⟩,hr,done⟩ := Option.bind_eq_some_iff.mp hs
    cases done
    obtain ⟨size,point,transition⟩ := round_replay hr
    have aligned' : (before ++ packet).size = next.point.length * l.fan.stage.size := by
      rw [ByteArray.size_append, point, Nat.succ_mul, aligned, size]
    obtain ⟨⟨tail,he⟩,len,replay⟩ := ih next (before ++ packet) aligned' tailRun
    refine ⟨⟨packet ++ tail, he.trans ByteArray.append_assoc⟩, ?_, ?_⟩
    · rw [len, ByteArray.size_append, size, List.length_cons, Nat.succ_mul]
      omega
    · intro initial
      let c : OuterRound.Claim := ⟨anchor,initial,bytes⟩
      have loc := frame_middle c l.fan.stage prev.point.length before packet tail he aligned size
      rw [List.length_cons, transition c rest.length rfl loc]
      exact replay initial

/-- Every successful chain carries the designated mixing digest and
incoming node claim. Verifier replay consumes exactly the emitted
packets and returns the full prover state. -/
theorem chain_replay {l : Layer} {tries : Nat} {anchor : Digest64} {lam : Ext}
    {node : Node} {table : Array Node} {chain : OuterRound.Claim} {out : OuterRound.Result}
    (h : chain? l tries anchor lam node table = some (chain,out)) :
    chain.anchor = anchor ∧ chain.initial = mix lam node ∧
      chain.proof.size = l.n * l.fan.stage.size ∧
      chain.replayWith (fun k => (Key.sc l lam k).blake) = some out := by
  unfold chain? at h
  dsimp only at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨⟨next,bs⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  let msg := fastMessage l.fan l.n l.point lam (lookup table)
  let init : OuterRound.Result := ⟨anchor, [], mix lam node⟩
  let ns := List.range' ([:l.n] : Std.Legacy.Range).start [:l.n].size [:l.n].step
  have nlen : ns.length = l.n := by
    simp [ns, Std.Legacy.Range.size]
  obtain ⟨_,len,walk⟩ := loop_replay l tries anchor lam msg ns init .empty next bs
    (by simp [init]) hs
  rw [nlen] at len walk
  have size : bs.size = l.n * l.fan.stage.size := by simpa using len
  refine ⟨rfl,rfl,size,?_⟩
  rw [OuterRound.Claim.replayWith, ite_eq_left ⟨l.small,size⟩]
  exact walk (mix lam node)

end Cryptix.CertiAkita.OuterGkr.V2.Prover
