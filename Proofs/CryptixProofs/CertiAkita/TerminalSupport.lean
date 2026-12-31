import Cryptix.CertiAkita.TerminalExtract
import CryptixProofs.CertiAkita.ChallengeChain
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent

/-!
# Terminal support at a fixed prefix

Each block may use its own pair of accepting challenges. We require
the two challenges in each pair to agree away from that block, but
we do not require one common path through the sign cube.
-/

noncomputable section

namespace Cryptix.CertiAkita.TerminalExtract

open Cryptix.CertiFRI.Oracle FoldExtract
open scoped Classical

variable {q : ℕ} [NeZero q] (st : Statement q)

def possible (c : Challenge st.params) : Prop := ∃ z, check st c z = true

def paired (i : Fin st.params.count) : Prop :=
  ∃ c, possible st c ∧ possible st (change st.params c i)

private theorem as_list {n : ℕ} (xs : List (R q)) (hx : xs.length = n)
    (f : ℕ → R q) (h : ∀ i : Fin n, f i.val = xs[i.val]?.getD 0) :
    (List.range n).map f = xs := by
  apply List.ext_getElem (by simp [hx])
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, h ⟨i, by omega⟩]
  simp [hi]

/-- Disjoint local pairs can be assembled because the images,
partials, position and bound are identical for all of them. -/
theorem weak_of_pairs (half : Fin q) (hh : half + half = 1)
    (all : ∀ i, paired st i) : ∃ o, WeakOpening st o := by
  have pairs : ∀ i : Fin st.params.count, ∃ c z t,
      check st c z = true ∧ check st (change st.params c i) t = true := by
    intro i
    obtain ⟨c,⟨z,a⟩,⟨t,b⟩⟩ := all i
    exact ⟨c,z,t,a,b⟩
  choose c z t good using pairs
  let o : TerminalExtract.Opening st :=
    ⟨fun i => recover half (c i i) (z i) (t i), fun i => c i i⟩
  have eq := fun i => recover_correct st half hh (c i) i (z i) (t i) (good i).1 (good i).2
  have first := (good ⟨0,Nat.pow_pos (by decide : 0 < 2)⟩).1
  unfold check at first
  obtain ⟨ht,he,_,_,_,_,_,_,hv⟩ := (Terminal.verify_iff ..).mp first
  have images : Terminal.images st.setup o.table st.r.blocks.length = st.images := by
    apply as_list st.images ht
    intro i
    rw [(table_block o i).1,(table_block o i).2]
    exact (eq i).1
  have partials : Terminal.partials o.table st.r.pos st.r.blocks.length = st.partials := by
    apply as_list st.partials he
    intro i
    rw [(table_block o i).1,(table_block o i).2]
    exact (eq i).2.1
  refine ⟨o, images, partials, ?_, fun i => (eq i).2.2⟩
  rw [← Terminal.recover_eq, partials]
  exact hv

/-- If one coordinate has no pair, its flip injects the entire
accepting support into the complement. -/
theorem support_half (i : Fin st.params.count) (noPair : ¬paired st i) :
    FractionLE (possible st) (1/2) := by
  let good := Finset.univ.filter (possible st)
  have bound : good.card ≤ goodᶜ.card := by
    apply Finset.card_le_card_of_injOn (fun c => change st.params c i)
    · intro c hc
      refine Finset.mem_compl.mpr fun h => noPair ⟨c,(Finset.mem_filter.mp hc).2,?_⟩
      exact (Finset.mem_filter.mp h).2
    · exact (show Function.Involutive (fun c => change st.params c i) from
        fun c => change_change st.params c i).injective.injOn
  rw [Finset.card_compl] at bound
  have twice : 2 * good.card ≤ Fintype.card (Challenge st.params) := by omega
  refine ⟨good, ?_,fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hr : (2:ℝ) * good.card ≤ Fintype.card (Challenge st.params) := by exact_mod_cast twice
  linarith

/-- This is a uniform single-challenge statement at a fixed terminal
prefix. It does not estimate the result of adaptive nonce selection. -/
theorem missing_support (half : Fin q) (hh : half + half = 1)
    (missing : ¬∃ o, WeakOpening st o) :
    (∃ i, ¬paired st i) ∧ FractionLE (possible st) (1/2) := by
  have h : ¬ ∀ i, paired st i := fun all => missing (weak_of_pairs st half hh all)
  obtain ⟨i,none⟩ := not_forall.mp h
  exact ⟨⟨i,none⟩,support_half st i none⟩

end Cryptix.CertiAkita.TerminalExtract
