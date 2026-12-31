import CryptixProofs.CertiAkita.TerminalSupport
import CryptixProofs.CertiAkita.BindingReduction

/-!
# The missing terminal opening on the actual word alphabet

This is a support bound at one fixed terminal statement. The 512-bit
answer is fresh. The proof permits every response that would pass the
terminal checks, including responses chosen after the answer.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle FoldExtract TerminalExtract
open scoped Classical

private def reverseIndex (i : Fin 4) : Fin 4 := (Sign.ofFin i).flip.toFin

private def turn (i : Fin 256) (v : Fin 256 → Fin 4) :=
  fun j => if j = i then reverseIndex (v j) else v j

private theorem turn_twice (i : Fin 256) : Function.Involutive (turn i) := by
  intro v
  funext j
  by_cases h : j = i <;> simp [turn,h,reverseIndex]

private def toggle (i : Fin 256) (w : Word) : Word :=
  (Equiv.ofBijective signVector sign_bijective).symm (turn i (signVector w))

private theorem sign_toggle (i : Fin 256) (w : Word) :
    signVector (toggle i w) = turn i (signVector w) :=
  (Equiv.ofBijective signVector sign_bijective).apply_symm_apply _

private theorem toggle_twice (i : Fin 256) : Function.Involutive (toggle i) := by
  intro w
  apply sign_bijective.1
  rw [sign_toggle,sign_toggle,turn_twice i (signVector w)]

variable {q : ℕ} [NeZero q] (st : TerminalExtract.Statement q)

omit [NeZero q] in
private theorem toggle_challenge (size : st.params.count ≤ 256) (i : Fin st.params.count)
    (w : Word) :
    finalChallenge st (toggle (i.castLE size) w) = change st.params (finalChallenge st w) i := by
  funext j
  have h := congrFun (sign_toggle (i.castLE size) w) (j.castLE size)
  have iff : j.castLE size = i.castLE size ↔ j = i := by simp [Fin.ext_iff]
  simp only [turn,iff,signVector,Fin.val_castLE] at h
  simp only [finalChallenge,change_apply,h]
  by_cases he : j = i <;> simp [he,reverseIndex]

private theorem half_of_involution {α : Type} [Fintype α] (p : α → Prop)
    (g : α → α) (inv : Function.Involutive g) (disjoint : ∀ a, p a → ¬p (g a)) :
    FractionLE p (1/2) := by
  let good := Finset.univ.filter p
  have bound : good.card ≤ goodᶜ.card := by
    apply Finset.card_le_card_of_injOn g
    · intro w hw
      refine Finset.mem_compl.mpr fun h => disjoint w (Finset.mem_filter.mp hw).2 ?_
      exact (Finset.mem_filter.mp h).2
    · exact inv.injective.injOn
  rw [Finset.card_compl] at bound
  have twice : 2 * good.card ≤ Fintype.card α := by omega
  refine ⟨good, ?_, fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hr : (2:ℝ) * good.card ≤ Fintype.card α := by exact_mod_cast twice
  linarith

/-- At most half of the possible full words allow a successful answer,
even if only a prefix of the sign vector is read. -/
theorem missing_word_rate (size : st.params.count ≤ 256)
    (half : Fin q) (hh : half + half = 1) (missing : ¬∃ o, WeakOpening st o) :
    FractionLE (fun w => possible st (finalChallenge st w)) (1 / 2) := by
  obtain ⟨⟨i,noPair⟩,_⟩ := missing_support st half hh missing
  apply half_of_involution _ _ (toggle_twice (i.castLE size))
  intro w good flipped
  rw [toggle_challenge st size i] at flipped
  exact noPair ⟨_,good,flipped⟩

/-- Apply the fixed-statement count to the first alternative in the
residual event. This supplies no independence from an adaptive nonce. -/
theorem missing_terminal (p : Params q) (tries : ℕ) (H : Key p tries → Word)
    (f : Qrom.Frame q) (a : Cryptix.CertiAkita.Opening q)
    (half : Fin q) (hh : half + half = 1) (size : fits p = true)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true)
    (missing : ¬∃ w, authentic p tries f a H w) :
    let t := terminalStatement p tries H f.commitment f.point f.value a
    FractionLE (fun u => possible t (finalChallenge t u)) (1/2) := by
  let t := terminalStatement p tries H f.commitment f.point f.value a
  have length : t.r.blocks.length = p.tail := (opening_fits p tries H f a ok).2.2.2.2.2
  have count : t.params.count ≤ 256 := by
    change 2^t.r.blocks.length ≤ 256
    rw [length]
    exact (of_decide_eq_true size).2
  exact missing_word_rate t count half hh fun ⟨o,h⟩ => missing ⟨o.table,o,h,rfl⟩

end Cryptix.CertiAkita.OracleReplay.Tagged
