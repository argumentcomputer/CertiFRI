import CryptixProofs.CertiAkita.TaggedSecurity
import CryptixProofs.CertiAkita.OracleReplayDraws
import CryptixProofs.CertiAkita.ComparedRounds

/-!
# Sum-check comparisons on accepted noninteractive byte frames

Compare the two sum-checks against candidate tables. The table and the
opening can be chosen after the experiment. The function assigning the
comparison at each query key is fixed before the experiment. Agreement
between this function and a particular comparison is an explicit event.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Sumcheck
open scoped Classical
set_option exponentiation.threshold 512

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ)
  (H : Key p tries → Word) (log : List (Key p tries × Word))

def stageKey (s : State) : RoundPair q → Key p tries
  | .range a _ _ _ _ => ((plan p tries).range s a).key
  | .fused a _ _ _ => ((plan p tries).fused s a).key

/-- A comparison entry is linked to a draw on its left message. -/
def readAt (e : RoundPair q × Fin q) : Prop :=
  ∃ s, let x := stageKey p tries s e.1
       (x,H x) ∈ log ∧ fitsDraw q 1 (H x).2 = true ∧ digit q (H x) 0 = e.2

private theorem range_read {ms : List (RangeMsg q)} {rs : List (Fin q)}
    (seen : List.Forall₂ (Seen p tries H log (plan p tries).range) ms rs)
    (taus : List (Fin q)) (other : List (RangeMsg q)) (a b : Fin q) :
    ∀ e ∈ rangeTrace taus rs ms other a b, readAt p tries H log e := by
  induction seen generalizing taus other a b with
  | nil => simp [rangeTrace]
  | @cons m r ms rs here _ ih =>
    cases taus with
    | nil => simp [rangeTrace]
    | cons t ts =>
      cases other with
      | nil => simp [rangeTrace]
      | cons u us =>
        intro e he
        rw [rangeTrace] at he
        rcases List.mem_cons.mp he with rfl | he
        · exact here
        · exact ih _ _ _ _ _ he

private theorem fused_read {ms : List (FusedMsg q)} {rs : List (Fin q)}
    (seen : List.Forall₂ (Seen p tries H log (plan p tries).fused) ms rs)
    (other : List (FusedMsg q)) (a b : Fin q) :
    ∀ e ∈ fusedTrace rs ms other a b, readAt p tries H log e := by
  induction seen generalizing other a b with
  | nil => simp [fusedTrace]
  | @cons m r ms rs here _ ih =>
    cases other with
    | nil => simp [fusedTrace]
    | cons u us =>
      intro e he
      rw [fusedTrace] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact here
      · exact ih _ _ _ _ he

variable (predict : Key p tries → RoundPair q)

/-- Agreement is about the two messages and incoming values alone.
It does not assert equality of their outputs or a probability bound. -/
def aligned (steps : List (RoundPair q × Fin q)) : Prop :=
  ∀ e ∈ steps, ∀ s : State, let x := stageKey p tries s e.1
    (x,H x) ∈ log → digit q (H x) 0 = e.2 → predict x = e.1

private theorem locate {steps : List (RoundPair q × Fin q)}
    (seen : ∀ e ∈ steps, readAt p tries H log e)
    (matchKey : aligned p tries H log predict steps) (first : FirstHit steps) :
    ∃ x, (x,H x) ∈ log ∧ mark (predict x) (H x) := by
  obtain ⟨e,he,collision⟩ := first.mem
  obtain ⟨s,found,valid,draw⟩ := seen e he
  refine ⟨stageKey p tries s e.1,found,valid,?_⟩
  rw [matchKey e he s found draw, draw]
  exact collision

/-- A wrong starting sum but the correct final evaluation of the
comparison table, with a comparison fixed at every relevant key. -/
def discrepancy (f : Qrom.Frame q) (a : Opening q) : Prop :=
  let d := (Params.replay ((plan p tries).oracle H)
    f.commitment f.point f.value a.proof).1
  (∃ table, 0 ≠ rangeSum d table ∧ a.proof.sClaim = mle d.virt table ∧
    aligned p tries H log predict (compareRange a.proof d table)) ∨
  (∃ table, claimedFused f.commitment f.value a.proof d ≠ fusedSum p f.point d table ∧
    a.proof.wClaim = mle d.finalPoint.coords table ∧
    aligned p tries H log predict
      (compareFused p f.commitment f.point f.value a.proof d table))

variable {W : Type} (frame : W → Qrom.Frame q)

/-- The event is evaluated on the noninteractive verifier and its
canonical opening. The 512-bit experiment here uses the tagged plan. -/
def disputed (w : W) (G : Key p tries → Word) : Prop :=
  let f := frame w
  let o := (plan p tries).oracle G
  let calls := trace G (verify p (plan p tries) (0,0) f.commitment f.point f.value f.bytes)
  Wire.verifyOpeningBytes p o f.commitment f.point f.value f.bytes = true ∧
    ∃ a, Wire.encodeOpening p o a = some f.bytes ∧ discrepancy p tries G calls predict f a

theorem disputed_query (w : W) (h : disputed p tries predict frame w H) :
    ∃ x y, (x,y) ∈ trace H (Qrom.program p (plan p tries) frame (0,0) w) ∧ mark (predict x) y := by
  let f := frame w
  let d := plan p tries
  let o := d.oracle H
  let calls := trace H (verify p d (0,0) f.commitment f.point f.value f.bytes)
  obtain ⟨acc,a,enc,dis⟩ := h
  have ha : p.verifyOpening o f.commitment f.point f.value a = true := by
    unfold Wire.verifyOpeningBytes at acc
    rw [Wire.decode_encode_opening _ _ _ _ enc] at acc
    exact acc
  have seen := accepted_draws p tries H f.commitment f.point f.value (0,0) f.bytes a enc ha
  have checks := checked_rounds p f.commitment f.point f.value o a ha
  suffices found : ∃ x, (x,H x) ∈ calls ∧ mark (predict x) (H x) by
    obtain ⟨x,hx,hm⟩ := found
    exact ⟨x,H x,hx,hm⟩
  rcases dis with ⟨t,wrong,carry,hk⟩ | ⟨t,wrong,carry,hk⟩
  · exact locate p tries H calls predict (range_read p tries H calls seen.1 _ _ _ _) hk
      (range_meeting _ _ _ checks.1 wrong carry)
  · exact locate p tries H calls predict (fused_read p tries H calls seen.2 _ _ _) hk
      (fused_meeting p _ _ _ _ _ _ checks.2 wrong carry)

/-- Both loops share one database event. The query bound charges the
real program once, with no independence assumption between rounds. -/
theorem disputed_bound [Fintype W] (hq : Nat.Prime q)
    (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word)
    (hop : ∀ u, op u (0,0) = u) (x₀ : Key p tries) (Q : ℕ) :
    Qrom.probability A op Q (disputed p tries predict frame) ≤
      16 * ((Q+1+budget p : ℕ) : ℝ)^2 * (3 / q) + 2 * (budget p : ℝ) / 2^512 := by
  have h := Qrom.trace_bound (Qrom.program p (plan p tries) frame (0,0))
    (fun x => mark (predict x)) (fun _ => mark_rate hq _) (by positivity)
    A op x₀ (0,0) hop Q (budget p) (disputed p tries predict frame)
    (fun w => queryBound_verify p (plan p tries) _ _ _ _ _)
    (fun w G => disputed_query p tries G predict frame w)
  rwa [word_card, Nat.cast_pow, Nat.cast_ofNat] at h

end Cryptix.CertiAkita.OracleReplay.Tagged
