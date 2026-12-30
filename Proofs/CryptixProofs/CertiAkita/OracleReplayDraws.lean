import CryptixProofs.CertiAkita.OracleReplayOrder

/-!
# Challenge lookup on accepted tagged byte frames

Rejection of a partial interval is sticky. An accepted frame therefore
certifies every scalar draw in both sum-check loops. The `Forall₂` facts
preserve the pairing of each message with that round's scalar, including
when different rounds return the same scalar.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ} [NeZero q] {M : Type}
  (p : Params q) (tries : ℕ) (H : Key p tries → Word)

abbrev RoundDraw (M : Type) := State → M → Draw (Key p tries) Word (Fin q × State)

/-- This exact message and scalar were queried under the preceding
state. The second half of the answer fell in the usable interval. -/
def Seen (log : List (Key p tries × Word)) (next : RoundDraw p tries M)
    (m : M) (z : Fin q) : Prop :=
  ∃ s, let x := (next s m).key
       (x, H x) ∈ log ∧ fitsDraw q 1 (H x).2 = true ∧ digit q (H x) 0 = z

private theorem loop (log : List (Key p tries × Word)) (next : RoundDraw p tries M)
    (read : ∀ s m, (next s m).answer H =
        (digit q (H (next s m).key) 0, step q s 1 (H (next s m).key)))
    (s : State) (msgs : List M) :
    let r := Oracle.replayRounds (fun st m => (next st m).answer H) s msgs
    r.2.valid = true →
    (∀ x ∈ roundKeys next H s msgs, (x, H x) ∈ log) →
    s.valid = true ∧ List.Forall₂ (Seen p tries H log next) msgs r.1 := by
  induction msgs generalizing s with
  | nil =>
    intro r h _
    exact ⟨h, .nil⟩
  | cons m ms ih =>
    simp only [Oracle.replayRounds, roundKeys]
    intro h mem
    have ⟨valid, tail⟩ := ih ((next s m).answer H).2 h
      (fun x hx => mem x (List.mem_cons_of_mem _ hx))
    rw [read] at valid
    have good := Bool.and_eq_true_iff.mp valid
    refine ⟨good.1, .cons ?_ tail⟩
    exact ⟨s, mem _ List.mem_cons_self, good.2, by rw [read]⟩

omit [NeZero q] in
private theorem replay_length (next : State → M → Fin q × State)
    (s : State) (msgs : List M) :
    (Oracle.replayRounds next s msgs).1.length = msgs.length := by
  induction msgs generalizing s with
  | nil => rfl
  | cons m ms ih => simp [Oracle.replayRounds, ih]

private theorem coords_split (rs : List (Fin q)) (h : 2 ≤ rs.length) :
    (Point.split rs).coords = rs := by
  match rs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => rfl

variable (cm : R q) (r : Point q) (v : Fin q) (y0 : Word) (bytes : ByteArray)
  (a : Opening q)

/-- Every sum-check message from the decoded proof corresponds to its
accepted scalar draw on the actual oracle-computation trace. -/
theorem accepted_draws
    (he : Wire.encodeOpening p ((plan p tries).oracle H) a = some bytes)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true) :
    let log := trace H (verify p (plan p tries) y0 cm r v bytes)
    let t := Params.replay ((plan p tries).oracle H) cm r v a.proof
    List.Forall₂ (Seen p tries H log (plan p tries).range) a.proof.range t.1.virt ∧
    List.Forall₂ (Seen p tries H log (plan p tries).fused) a.proof.fused
      t.1.finalPoint.coords := by
  let d := plan p tries
  let o := d.oracle H
  let π := a.proof
  let start := o.start cm r v π.opening
  let st := (o.bindImages start.2 π.images).2
  let vr := Oracle.replayRounds o.range st π.range
  let mix := (o.combine vr.2 π.sClaim).2
  let last := Oracle.replayRounds o.fused mix π.fused
  let log := trace H (verify p d y0 cm r v bytes)
  have guard : a.nonce < d.tries ∧ p.sized r a.proof = true := by
    unfold Params.verifyOpening at ha
    dsimp only at ha
    split at ha
    · assumption
    · contradiction
  have hkeys : log = (keys d cm r v a H).map (fun x => (x, H x)) := by
    unfold log verify
    rw [(admitted_iff p d r y0 H bytes a).mpr ⟨he, guard⟩]
    exact trace_body d cm r v p a H
  have ok : last.2.valid = true := by
    unfold Params.verifyOpening at ha
    dsimp only at ha
    split at ha
    · exact (Bool.and_eq_true_iff.mp ha).1
    · contradiction
  have tail (x) (hx : x ∈ roundKeys d.fused H mix π.fused) : (x, H x) ∈ log := by
    rw [hkeys]
    exact List.mem_map.mpr ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), rfl⟩
  have front (x) (hx : x ∈ roundKeys d.range H st π.range) : (x, H x) ∈ log := by
    rw [hkeys]
    exact List.mem_map.mpr ⟨x, List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hx))), rfl⟩
  have ⟨mix_ok, hf⟩ := loop p tries H log d.fused (fun _ _ => rfl) mix π.fused ok tail
  have vr_ok : vr.2.valid = true := (Bool.and_eq_true_iff.mp mix_ok).1
  have hr := (loop p tries H log d.range (fun _ _ => rfl) st π.range vr_ok front).2
  have length : 2 ≤ last.1.length := by
    rw [show last.1.length = π.fused.length from replay_length o.fused mix π.fused]
    have hs := guard.2
    simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs.1.1.2.symm ▸ Nat.le_add_left 2 p.tail
  refine ⟨hr, ?_⟩
  change List.Forall₂ _ _ (Point.split last.1).coords
  rw [coords_split _ length]
  exact hf

private theorem lookup (log : List (Key p tries × Word)) (next : RoundDraw p tries M)
    {msgs : List M} {rs : List (Fin q)}
    (pairing : List.Forall₂ (Seen p tries H log next) msgs rs)
    (z : Fin q) (hz : z ∈ rs) :
    ∃ x, (x,H x) ∈ log ∧ fitsDraw q 1 (H x).2 = true ∧ digit q (H x) 0 = z := by
  induction pairing with
  | nil => contradiction
  | @cons m r _ _ h _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · obtain ⟨s, hs⟩ := h
      exact ⟨(next s m).key, hs⟩
    · exact ih hz

theorem scalar_query
    (he : Wire.encodeOpening p ((plan p tries).oracle H) a = some bytes)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true)
    (z : Fin q)
    (hit : z ∈ (Params.replay ((plan p tries).oracle H) cm r v a.proof).1.virt ∨
      z ∈ (Params.replay ((plan p tries).oracle H) cm r v a.proof).1.finalPoint.coords) :
    ∃ x, (x,H x) ∈ trace H (verify p (plan p tries) y0 cm r v bytes) ∧
      fitsDraw q 1 (H x).2 = true ∧ digit q (H x) 0 = z := by
  have hd := accepted_draws p tries H cm r v y0 bytes a he ha
  exact hit.elim (lookup p tries H _ _ hd.1 z) (lookup p tries H _ _ hd.2 z)

end Cryptix.CertiAkita.OracleReplay.Tagged
