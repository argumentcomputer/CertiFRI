import CryptixProofs.CertiAkita.PrefixSound
import CryptixProofs.CertiAkita.TranscriptBinding

/-!
# From reference byte acceptance to an authenticated successor table

The missing terminal opening and two different bounded openings are
explicit residual events. The comparison used for the algebraic bound
depends only on the image vector and the previous oracle replies.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open scoped Classical
set_option exponentiation.threshold 512

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ)
  {W : Type} (frame : W → Qrom.Frame q)

abbrev CoinsAt (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q) : Coins q :=
  (Params.replay ((plan p tries).oracle H) f.commitment f.point f.value a.proof).1

/-- Always parse the accepted bytes using the same nonce budget. -/
def onAccept (event : Qrom.Frame q → Opening q → (Key p tries → Word) → Prop)
    (out : W) (H : Key p tries → Word) : Prop :=
  let f := frame out
  Qrom.accepts p (plan p tries) frame out H ∧
    ∃ a, Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes ∧ event f a H

/-- Opening of the actual image and partial lists at the actual final point. -/
def authentic (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word)
    (w : ℕ → Fin q) : Prop :=
  let st := terminalStatement p tries H f.commitment f.point f.value a
  ∃ o : TerminalExtract.Opening st, TerminalExtract.WeakOpening st o ∧ o.table = w

/-- The statement is about one successor. The source opening at the
parent commitment requires additional work across root challenges. -/
def successor (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  ∃ w, authentic p tries f a H w ∧ Algebraic p f a.proof (CoinsAt p tries H f a) w

/-- Failure of the terminal relation or of uniqueness at these images.
This is an existential event, with no computational assumption built in. -/
def residual (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  (¬ ∃ w, authentic p tries f a H w) ∨ ambiguous p (rows p a.proof.images)

/-- A fixed table resolver supplies truthful terminal data but some
earlier algebraic check fails on its output. -/
def mismatch (resolve : Resolver p) (f : Qrom.Frame q) (a : Opening q)
    (H : Key p tries → Word) : Prop :=
  let d := CoinsAt p tries H f a
  let I := rows p a.proof.images
  certified p I (resolve I) ∧ a.proof.wClaim = mle d.finalPoint.coords (resolve I) ∧
    ¬Algebraic p f a.proof d (resolve I)

theorem opening_fits (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true) :
    p.Fits f.point (CoinsAt p tries H f a) := by
  unfold Params.verifyOpening at ok
  dsimp only at ok
  split at ok
  · exact (p.accepted_shape _ _ _ _ _ (Bool.and_eq_true_iff.mp ok).2).1
  · contradiction

theorem of_authentic (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true)
    {w : ℕ → Fin q} (h : authentic p tries f a H w) :
    certified p (rows p a.proof.images) w ∧
      a.proof.wClaim = mle (CoinsAt p tries H f a).finalPoint.coords w := by
  obtain ⟨o,weak,rfl⟩ := h
  exact ⟨⟨_,o,rfl,rfl,(opening_fits p tries H f a ok).2.2.2.2.2,rfl,weak,rfl⟩,
    weak.2.2.1.symm⟩

theorem verified (out : W) (H : Key p tries → Word) (a : Opening q)
    (acc : Qrom.accepts p (plan p tries) frame out H)
    (enc : Wire.encodeOpening p ((plan p tries).oracle H) a = some (frame out).bytes) :
    let f := frame out
    p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true := by
  unfold Qrom.accepts Wire.verifyOpeningBytes at acc
  dsimp only at acc
  rw [Wire.decode_encode_opening _ _ _ _ enc] at acc
  exact acc

theorem split_failure (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (fun f a G => ¬successor p tries f a G) out H) :
    onAccept p tries frame (residual p tries) out H ∨
    onAccept p tries frame (mismatch p tries (chosen p)) out H := by
  obtain ⟨ok,a,enc,fail⟩ := h
  by_cases bad : residual p tries (frame out) a H
  · exact Or.inl ⟨ok,a,enc,bad⟩
  obtain ⟨w,auth⟩ := of_not_not (fun h => bad (Or.inl h))
  obtain ⟨cert,carry⟩ := of_authentic p tries H _ a (verified p tries frame out H a ok enc) auth
  refine Or.inr ⟨ok,a,enc,?_⟩
  unfold mismatch
  dsimp only
  rw [chosen_eq p _ cert (fun h => bad (Or.inr h))]
  exact ⟨cert,carry,fun eq => fail ⟨w,auth,eq⟩⟩

theorem mismatch_marked (resolve : Resolver p) (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (mismatch p tries resolve) out H) :
    markedTrace p tries frame (prefixTest p tries resolve) out H := by
  obtain ⟨ok,a,enc,cert,carry,wrong⟩ := h
  refine ⟨ok, of_not_not fun hc => ?_⟩
  exact wrong (algebraic_of_clean p tries resolve H _ a enc
    (verified p tries frame out H a ok enc) hc cert carry)

/-- Arithmetic contribution from all five pre-terminal tests. The link
terms use the 256-bit chaining register, not the full answer width. -/
def algebraicError (Q : ℕ) : ℝ :=
  let N : ℝ := (Q + 1 + budget p : ℕ)
  8 * N^2 * (((p.tail : ℝ) + 9) / q + 2*N / 2^256) + 2 * (budget p : ℝ) / 2^512

variable [Fintype W] (hq : Nat.Prime q) (A : Qrom.Prover (Key p tries) Word W)
  (op : Word → Equiv.Perm Word) (hop : ∀ u, op u (0,0) = u)
  (x₀ : Key p tries) (Q : ℕ)

include hq hop x₀

/-- Uniform in the fixed choice of image-to-table function. No assumed
alignment with a comparison at a compressed query key is needed. -/
theorem mismatch_bound (resolve : Resolver p) :
    Qrom.probability A op Q (onAccept p tries frame (mismatch p tries resolve)) ≤
      algebraicError p Q :=
  linked_bound p tries frame _ (prefixTest p tries resolve) (prefix_rate p tries hq resolve)
    (by positivity) (mismatch_marked p tries frame resolve) A op hop x₀ Q

/-- All rows, digit checks and carried claims on one authenticated table,
up to the explicit terminal and algebraic events. -/
theorem successor_bound :
    Qrom.probability A op Q (onAccept p tries frame (fun f a H => ¬successor p tries f a H)) ≤
      Qrom.probability A op Q (onAccept p tries frame (residual p tries)) +
      algebraicError p Q :=
  (Qrom.probability_split A op Q _ _ _ (split_failure p tries frame)).trans
    (add_le_add le_rfl (mismatch_bound p tries frame hq A op hop x₀ Q (chosen p)))

end Cryptix.CertiAkita.OracleReplay.Tagged
