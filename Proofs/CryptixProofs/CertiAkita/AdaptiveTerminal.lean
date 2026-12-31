import CryptixProofs.CertiAkita.TerminalDraw
import CryptixProofs.CertiAkita.TranscriptBinding
import CryptixProofs.CertiAkita.TaggedLog
import CryptixProofs.CertiAkita.LinkedBound
import CryptixProofs.CertiAkita.BindingReduction

/-!
# Adaptive terminal selection on the single-word verifier

The terminal statement is recovered from the prefix strictly before the
last query and the key of that query. It does not depend on the final
reply. A fixed support threshold therefore gives a linked-database test
even when the prover chooses the nonce and the entire frame adaptively.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle
open scoped Classical

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ)

private def listRows (I : Rows p) : List (R q) :=
  List.ofFn fun i => ⟨(I i).1, (I i).2⟩

private theorem listRows_rows (xs : List (R q)) (h : xs.length = 2^p.tail) :
    listRows p (rows p xs) = xs := by
  apply List.ext_getElem (by simp [listRows, h])
  intro i _ hi
  simp [listRows, rows, pair, List.getElem?_eq_getElem hi]

/-- Read the images at ordinal one and the coordinates from the fused
draws. The last key, which includes the nonce, supplies the claimed
evaluation and every partial. This view is total on arbitrary histories. -/
def terminalView (pre : List (Entry p tries)) (x : Key p tries) :
    TerminalExtract.Statement q :=
  let I := match pre with
    | _ :: img :: _ => imagesView p tries img
    | _ => fun _ => (0,0)
  let coords := (pre.drop (p.tail+5)).map fun e => digit q e.2 0
  let fin := finishView p tries x
  ⟨p.setup, listRows p I, listRows p fin.2.1, Point.split coords, fin.1, p.cap⟩

private theorem coefficients (st : TerminalExtract.Statement q) (u : Word) :
    FoldExtract.coeff st.params (finalChallenge st u) = signs q u st.params.count := by
  funext i
  by_cases hi : i < st.params.count <;>
    simp [FoldExtract.coeff, FoldExtract.extend, finalChallenge, signs, hi]

section Recover

variable (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q)
  (enc : Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes)
  (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true)

include ok in
private theorem checked :
    let x := terminalKey (plan p tries) f.commitment f.point f.value a H
    let t := terminalStatement p tries H f.commitment f.point f.value a
    TerminalExtract.check t (finalChallenge t (H x)) (a.proof.terminal.z0, a.proof.terminal.z1) =
      true := by
  intro x t
  have hv : p.verify f.commitment f.point f.value
      { CoinsAt p tries H f a with terminal := signs q (H x) (2^p.tail) } a.proof = true := by
    unfold Params.verifyOpening at ok
    dsimp only at ok
    split at ok
    · exact (Bool.and_eq_true_iff.mp ok).2
    · contradiction
  have len : t.r.blocks.length = p.tail := (opening_fits p tries H f a ok).2.2.2.2.2
  have count : t.params.count = 2^p.tail := congrArg (fun n : ℕ => 2^n) len
  rw [TerminalExtract.check, coefficients, count]
  exact (Bool.and_eq_true_iff.mp hv).2

include enc ok in
/-- Recover both the actual candidate nonce and the exact statement
checked against its reply, without assuming that the nonce was fixed
before the oracle was sampled. -/
theorem terminal_cut :
    let x := terminalKey (plan p tries) f.commitment f.point f.value a H
    let t := terminalStatement p tries H f.commitment f.point f.value a
    ∃ pre : List (Entry p tries),
      trace H (verify p (plan p tries) (0,0) f.commitment f.point f.value f.bytes) =
        pre ++ [(x,H x)] ∧
      finishView p tries x = (a.proof.wClaim, rows p a.proof.terminal.partials, a.nonce) ∧
      terminalView p tries pre x = t ∧
      TerminalExtract.check t (finalChallenge t (H x))
        (a.proof.terminal.z0, a.proof.terminal.z1) = true := by
  intro x t
  obtain ⟨s, log, hm⟩ := Parts.recover H a f enc ok
  let pre := [s.root,s.img] ++ s.ranges ++ [s.mix] ++ s.fused
  have hg : a.nonce < tries ∧ p.sized f.point a.proof = true := by
    unfold Params.verifyOpening at ok
    dsimp only at ok
    split at ok
    · assumption
    · contradiction
  have finish : finishView p tries x =
      (a.proof.wClaim, rows p a.proof.terminal.partials, a.nonce) := by
    change (a.proof.wClaim, rows p a.proof.terminal.partials, a.nonce % (tries+1)) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨pre, ?_, finish, ?_, checked p tries H f a ok⟩
  · have last : (trace H (verify p (plan p tries) (0,0)
        f.commitment f.point f.value f.bytes)).getLast? = some (x,H x) := by
      unfold verify
      rw [(admitted_iff p (plan p tries) f.point (0,0) H f.bytes a).mpr ⟨enc, hg⟩]
      change (trace H (body p (plan p tries) f.commitment f.point f.value a)).getLast? = _
      rw [trace_body, keys]
      dsimp only
      rw [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]
    rw [log, Parts.log, List.getLast?_concat] at last
    rw [log, Parts.log, Option.some.inj last]
  · have size := hg.2
    simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at size
    have suffix : pre.drop (p.tail+5) = s.fused := by
      have len : ([s.root,s.img] ++ s.ranges ++ [s.mix]).length = p.tail+5 := by
        simp only [List.length_append, List.length_cons, List.length_nil, hm.len]
        omega
      rw [← len, List.drop_left]
    have digits : s.fused.map (fun e => digit q e.2 0) =
        (CoinsAt p tries H f a).finalPoint.coords := by
      have eq := congrArg (List.map Prod.snd) hm.fusedMap
      rw [List.map_snd_zip (by rw [hm.finalLen, size.1.1.2]), List.map_map] at eq
      exact eq
    change TerminalExtract.Statement.mk p.setup (listRows p (imagesView p tries s.img))
      (listRows p (finishView p tries x).2.1)
      (Point.split ((pre.drop (p.tail+5)).map fun e => digit q e.2 0))
      (finishView p tries x).1 p.cap = t
    rw [hm.images, listRows_rows p _ size.1.2, finish, suffix, digits]
    simp only [listRows_rows p _ size.2]
    rfl

end Recover

def compatibleWord (t : TerminalExtract.Statement q) (u : Word) : Prop :=
  TerminalExtract.possible t (finalChallenge t u)

/-- A test on an arbitrary database history. The support test quantifies
over fresh words at that statement, without conditioning on the observed
word. The last conjunct checks compatibility of the actual reply. -/
def terminalTest (δ : ℝ) (pre : List (Entry p tries)) (x : Key p tries) (u : Word) : Prop :=
  let t := terminalView p tries pre x
  (¬ ∃ o, TerminalExtract.WeakOpening t o) ∧
    FractionLE (compatibleWord t) δ ∧ compatibleWord t u

theorem terminal_rate {δ : ℝ} (hδ : 0 ≤ δ) (pre : List (Entry p tries)) (x : Key p tries) :
    FractionLE (terminalTest p tries δ pre x) δ := by
  by_cases small : FractionLE (compatibleWord (terminalView p tries pre x)) δ
  · exact small.mono_left fun _ hit => hit.2.2
  · exact (FractionLE.false.mono_right hδ).mono_left fun _ hit => small hit.2.1

/-- The event includes the support threshold as a property of the
statement determined by the accepted opening. -/
def rareTerminal (δ : ℝ) (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  let t := terminalStatement p tries H f.commitment f.point f.value a
  (¬ ∃ w, authentic p tries f a H w) ∧ FractionLE (compatibleWord t) δ

variable {W : Type} (frame : W → Qrom.Frame q)

theorem terminal_marked (δ : ℝ) (out : W) (H : Key p tries → Word)
    (event : onAccept p tries frame (rareTerminal p tries δ) out H) :
    markedTrace p tries frame (terminalTest p tries δ) out H := by
  obtain ⟨acc, a, enc, missing, small⟩ := event
  have ok := verified p tries frame out H a acc enc
  obtain ⟨pre, cut, _, view, pass⟩ := terminal_cut p tries H _ a enc ok
  let f := frame out
  let x := terminalKey (plan p tries) f.commitment f.point f.value a H
  refine ⟨acc, pre, x, H x, [], cut, ?_⟩
  unfold terminalTest
  dsimp only
  rw [view]
  exact ⟨fun ⟨o, weak⟩ => missing ⟨o.table, o, weak, rfl⟩, small, ⟨_, pass⟩⟩

set_option exponentiation.threshold 512

/-- The single-word query budget. Unfold explicitly to keep the
elaborator from normalizing the 512-bit denominator at each use. -/
@[irreducible] def terminalError (δ : ℝ) (Q : ℕ) : ℝ :=
  let N : ℝ := (Q + 1 + budget p : ℕ)
  8 * N^2 * (δ + 2*N / 2^256) + 2 * (budget p : ℝ) / 2^512

section Probability

variable [Fintype W] (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word)
  (hop : ∀ u, op u (0,0) = u) (x₀ : Key p tries) (Q : ℕ)

include hop x₀

/-- A single terminal word, with adaptive selection of all message
bytes and the candidate nonce. The support restriction remains explicit. -/
theorem adaptive_terminal_bound {δ : ℝ} (hδ : 0 ≤ δ) :
    Qrom.probability A op Q (onAccept p tries frame (rareTerminal p tries δ)) ≤
      terminalError p δ Q := by
  unfold terminalError
  exact linked_bound p tries frame _ (terminalTest p tries δ) (terminal_rate p tries hδ)
    hδ (terminal_marked p tries frame δ) A op hop x₀ Q

/-- The fixed-statement half-support theorem removes the support
restriction. Its resulting numerical bound exceeds one. -/
theorem adaptive_missing_bound (half : Fin q) (hh : half + half = 1) (size : fits p = true) :
    Qrom.probability A op Q
      (onAccept p tries frame (fun f a H => ¬ ∃ w, authentic p tries f a H w)) ≤
      terminalError p (1/2) Q := by
  unfold terminalError
  refine linked_bound p tries frame _ (terminalTest p tries (1/2))
    (terminal_rate p tries (by norm_num)) (by norm_num) ?_ A op hop x₀ Q
  rintro out H ⟨acc, a, enc, missing⟩
  have ok := verified p tries frame out H a acc enc
  have small := missing_terminal p tries H _ a half hh size ok missing
  exact terminal_marked p tries frame _ out H ⟨acc, a, enc, missing, small⟩

end Probability

omit [NeZero q] in
/-- This one-word estimate alone gives no numerical security guarantee,
even against a prover that makes no oracle queries. -/
theorem terminal_half_vacuous (Q : ℕ) : 1 < terminalError p (1/2) Q := by
  unfold terminalError
  dsimp only
  set N : ℝ := ↑(Q + 1 + budget p : ℕ)
  have hn : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Q + 1 + budget p by omega)
  have hs : 1 ≤ N^2 := by nlinarith
  have main : 1 < 8 * N^2 * (1/2) := by linarith
  have extra : 0 ≤ 2*N / 2^256 := by positivity
  have record : 0 ≤ 2 * (budget p : ℝ) / 2^512 := by positivity
  calc
    1 < 8 * N^2 * (1/2) := main
    _ ≤ 8 * N^2 * (1/2 + 2*N / 2^256) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right extra) (by positivity)
    _ ≤ _ := le_add_of_nonneg_right record

end Cryptix.CertiAkita.OracleReplay.Tagged
