import CryptixProofs.CertiAkita.OracleReplayTagged

/-!
# Query positions of the tagged Akita experiment

For every accepted frame, the key ordinals are the entire interval
from zero to the budget, excluding the upper endpoint. In particular,
even a repeated linking value cannot cause two queries of this run to
share a key. This is a property of one verifier invocation.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ} (p : Params q) (tries : ℕ)

private def positions (s n : ℕ) := (List.range' s n).map (· % budget p)

private theorem append_positions (m n : ℕ) :
    positions p 0 m ++ positions p m n = positions p 0 (m+n) := by
  unfold positions
  rw [← List.map_append]
  exact congrArg (List.map (· % budget p)) (by
    simpa only [Nat.one_mul, Nat.zero_add] using
      List.range'_append (s := 0) (m := m) (n := n) (step := 1))

private def index (x : Key p tries) : ℕ := x.1.val

variable (H : Key p tries → Word)

private theorem progress {M : Type} (next : State → M → Draw (Key p tries) Word (Fin q × State))
    (tag : ∀ s m, index p tries (next s m).key = s.index % budget p)
    (adv : ∀ s m, ((next s m).answer H).2.index = s.index + 1)
    (s : State) (msgs : List M) :
    (roundKeys next H s msgs).map (index p tries) = positions p s.index msgs.length ∧
    (Oracle.replayRounds (fun st m => (next st m).answer H) s msgs).2.index =
      s.index + msgs.length := by
  induction msgs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    have ⟨hk, hn⟩ := ih ((next s m).answer H).2
    rw [roundKeys, Oracle.replayRounds]
    dsimp only
    rw [List.map_cons, tag, hk, hn, adv, List.length_cons]
    constructor
    · simp only [positions, List.range'_succ, List.map_cons]
    · omega

variable [NeZero q] (cm : R q) (r : Point q) (v : Fin q)

private theorem all_positions (a : Opening q) :
    (keys (plan p tries) cm r v a H).map (index p tries) =
      positions p 0 (2 + a.proof.range.length + 1 + a.proof.fused.length + 1) := by
  let d := plan p tries
  let π := a.proof
  let start := d.start cm r v π.opening
  let st := (d.bindImages (start.answer H).2 π.images).answer H
  let vr := Oracle.replayRounds (d.oracle H).range st.2 π.range
  let mix := (d.combine vr.2 π.sClaim).answer H
  let last := Oracle.replayRounds (d.oracle H).fused mix.2 π.fused
  obtain ⟨hk, hn⟩ := progress p tries H d.range (fun _ _ => rfl)
    (fun _ _ => rfl) st.2 π.range
  obtain ⟨hk', hn'⟩ := progress p tries H d.fused (fun _ _ => rfl)
    (fun _ _ => rfl) mix.2 π.fused
  change vr.2.index = st.2.index + π.range.length at hn
  change last.2.index = mix.2.index + π.fused.length at hn'
  simp only [keys, List.map_append, List.map_cons, List.map_nil]
  change positions p 0 2 ++ (roundKeys d.range H st.2 π.range).map (index p tries) ++
    positions p vr.2.index 1 ++
    (roundKeys d.fused H mix.2 π.fused).map (index p tries) ++
    positions p last.2.index 1 = _
  rw [hk, hk', hn', show mix.2.index = vr.2.index + 1 from rfl, hn,
    show st.2.index = 2 from rfl, append_positions, append_positions,
    append_positions, append_positions]

variable (y0 : Word) (bytes : ByteArray)

theorem trace_positions
    (ha : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm r v bytes = true) :
    (trace H (verify p (plan p tries) y0 cm r v bytes)).map (fun t => t.1.1.val) =
      List.range (budget p) := by
  obtain ⟨a, _, hverify, he⟩ := accepted_trace p (plan p tries) cm r v y0 bytes H ha
  have hs : p.sized r a.proof = true := by
    unfold Params.verifyOpening at hverify
    dsimp only at hverify
    split at hverify
    · next h => exact h.2
    · contradiction
  have len : 2 + a.proof.range.length + 1 + a.proof.fused.length + 1 = budget p := by
    simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at hs
    unfold budget
    omega
  rw [he, List.map_map]
  change (keys (plan p tries) cm r v a H).map (index p tries) = _
  rw [all_positions, len, positions, ← List.range_eq_range']
  exact (List.map_congr_left (g := id) (fun i hi =>
    Nat.mod_eq_of_lt (List.mem_range.mp hi))).trans (List.map_id _)

theorem keys_nodup
    (ha : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm r v bytes = true) :
    ((trace H (verify p (plan p tries) y0 cm r v bytes)).map Prod.fst).Nodup := by
  apply List.Nodup.of_map (index p tries)
  rw [List.map_map]
  change ((trace H (verify p (plan p tries) y0 cm r v bytes)).map (fun t => t.1.1.val)).Nodup
  rw [trace_positions p tries H cm r v y0 bytes ha]
  exact List.nodup_range

end Cryptix.CertiAkita.OracleReplay.Tagged
