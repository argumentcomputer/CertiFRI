import CryptixProofs.CertiAkita.RootCoverage

/-!
# Root support at a fixed commitment and evaluation

Each source block may be recovered from a different pair of responses.
The pairs must authenticate the same inner images and partials. If a
weak opening is missing, some coordinate has no such pair, so flipping
that coordinate sends the entire accepting support into its complement.
-/

namespace Cryptix.CertiAkita.RootBatch

open Cryptix.CertiFRI.Oracle FoldExtract
open scoped Classical

variable {q : ℕ} [NeZero q] (p : Params q) (st : Statement q) (paths : Paths p)

/-- Any response chosen after seeing the challenge may witness membership. -/
def possible (c : Challenge p) : Prop := ∃ z, Branch p st paths c z

/-- The two endpoints for one coordinate need not appear among the
endpoints for any other coordinate. Their authenticated paths are shared. -/
theorem weak_of_pairs (half : Fin q) (hh : half + half = 1)
    (pairs : ∀ i : Fin p.count, ∃ c, possible p st paths c ∧
      possible p st paths (change p c i)) :
    ∃ out, WeakOpening p st paths out := by
  have witnesses : ∀ i : Fin p.count, ∃ c z z',
      Branch p st paths c z ∧ Branch p st paths (change p c i) z' := by
    intro i
    obtain ⟨c, ⟨z, hz⟩, ⟨z', hz'⟩⟩ := pairs i
    exact ⟨c, z, z', hz, hz'⟩
  choose c z z' good using witnesses
  let out : FoldExtract.Opening p :=
    ⟨fun i => recover p half (c i i) (z i) (z' i), fun i => c i i⟩
  let first : Fin p.count := ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩
  refine ⟨out, (good first).1.1, ?_⟩
  intro i
  obtain ⟨left, right⟩ := good i
  obtain ⟨ht, he⟩ := recover_correct p st paths half hh _ i _ _ left right
  exact ⟨ht, he, ⟨_, Sign.inverse_delta half hh _⟩, Sign.delta_norm _,
    recover_bound p half hh _ _ _ st.cap left.2.2.2 right.2.2.2⟩

/-- At most half of all 512-bit root words can have a successful
response at fixed paths that admit no weak opening. -/
theorem possible_rate (half : Fin q) (hh : half + half = 1) (width : p.count ≤ 256)
    (missing : ¬ ∃ out, WeakOpening p st paths out) :
    FractionLE (fun u : TerminalBatch.Word => possible p st paths (challenge p u)) (1/2) := by
  have incomplete : ¬ ∀ i : Fin p.count, ∃ c, possible p st paths c ∧
      possible p st paths (change p c i) :=
    fun pairs => missing (weak_of_pairs p st paths half hh pairs)
  obtain ⟨i, noPair⟩ := not_forall.mp incomplete
  refine FractionLE.comap (p := possible p st paths) (challenge_balanced p width) ?_
  let good := Finset.univ.filter (possible p st paths)
  have bound : good.card ≤ goodᶜ.card := by
    apply Finset.card_le_card_of_injOn (fun c => change p c i)
    · intro c hc
      exact Finset.mem_compl.mpr fun flipped =>
        noPair ⟨c, (Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp flipped).2⟩
    · exact (show Function.Involutive (fun c => change p c i) from
        fun c => change_change p c i).injective.injOn
  rw [Finset.card_compl] at bound
  have twice : 2 * good.card ≤ Fintype.card (Challenge p) := by omega
  refine ⟨good, ?_, fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hr : (2 : ℝ) * good.card ≤ Fintype.card (Challenge p) := by exact_mod_cast twice
  linarith

/-- Two distinct pairs of inner paths pass the checks for this statement. -/
def pathConflict : Prop := ∃ a b, PathOK p st a ∧ PathOK p st b ∧ a ≠ b

def possibleAny (c : Challenge p) : Prop := ∃ paths, possible p st paths c

/-- If paths can be chosen after the challenge, keep the path-conflict
alternative explicit. No uniqueness property of the setup is assumed. -/
theorem any_rate (half : Fin q) (hh : half + half = 1) (width : p.count ≤ 256)
    (missing : ¬ ∃ paths out, WeakOpening p st paths out) (unique : ¬ pathConflict p st) :
    FractionLE (fun u : TerminalBatch.Word => possibleAny p st (challenge p u)) (1/2) := by
  by_cases valid : ∃ a, PathOK p st a
  · obtain ⟨a, ha⟩ := valid
    have miss : ¬ ∃ out, WeakOpening p st a out :=
      fun ⟨out, h⟩ => missing ⟨a, out, h⟩
    refine (possible_rate p st a half hh width miss).mono_left ?_
    rintro u ⟨b, z, hb⟩
    have eq : a = b := by
      by_contra ne
      exact unique ⟨a, b, ha, hb.1, ne⟩
    exact ⟨z, eq.symm ▸ hb⟩
  · refine (FractionLE.false.mono_right (by norm_num)).mono_left ?_
    rintro u ⟨b, _, hb⟩
    exact valid ⟨b, hb.1⟩

end Cryptix.CertiAkita.RootBatch
