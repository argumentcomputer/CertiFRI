import CryptixProofs.CertiAkita.PairedFamily
import CryptixProofs.CertiAkita.MatrixWitnessPublic

/-!
# Dense paired reduction over one statement-labelled quantum oracle

One measurement specifies the public label and bytes. The same
classical computation uses at most 100 additional calls to the original
oracle to produce a matrix witness. No probability for a differing
partial table outside the compact support remains.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Family

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open Pinned.MatrixWitness (Witness Success extractPublic public_cost public_iff)
open scoped Classical

variable {S W : Type} (s : Setup) (ctx : S → Context) (grid : S → Grid)
  (statement : W → S) (packet : W → ByteArray)

def accepts (i : S) (b : ByteArray) (H : Hash S) :=
  Paired.verifyWith (airCoins (H ∘ Sum.inl) i) (last (H ∘ Sum.inr) i)
    s (ctx i) (commit s (grid i)) b

def consistent (i : S) (b : ByteArray) (H : Hash S) :=
  Consistent s (ctx i) (grid i) b (airCoins (H ∘ Sum.inl) i) (last (H ∘ Sum.inr) i)

def failure (w : W) (H : Hash S) :=
  accepts s ctx grid (statement w) (packet w) H = true ∧
    ¬consistent s ctx grid (statement w) (packet w) H

def extract (i : S) (b : ByteArray) : Sequence.Comp (Domain S) (Option Witness) :=
  Sequence.move (address i) (extractPublic s (ctx i) (grid i) b)

theorem cost (i : S) (b : ByteArray) : (extract s ctx grid i b).QueryBound 100 :=
  Sequence.move_cost _ _ (public_cost ..)

theorem witness_iff (i : S) (b : ByteArray) (H : Hash S) :
    Success s ((extract s ctx grid i b).run H) ↔
      accepts s ctx grid i b H = true ∧ Matrix s (ctx i) (grid i) b
        (airCoins (H ∘ Sum.inl) i) (last (H ∘ Sum.inr) i) := by
  rw [extract, Sequence.move_run,←public_iff]
  rfl

def found (w : W) (H : Hash S) :=
  Success s ((extract s ctx grid (statement w) (packet w)).run H)

theorem cases_of_failure (w : W) (H : Prefix S → Digest64) (G : Last S → Digest64)
    (bad : failure s ctx grid statement packet w (Sum.elim H G)) :
    found s ctx grid statement packet w (Sum.elim H G) ∨
    foldEvent s ctx grid statement packet w H G ∨
    prefixEvent s ctx grid statement packet w H G := by
  rcases Paired.reduce bad.1 bad.2 with binding|exceptional|other
  · exact .inl ((witness_iff ..).mpr ⟨bad.1,binding⟩)
  · exact False.elim (never_exceptional _ _ exceptional)
  · exact .inr other

variable [Fintype S] [DecidableEq S] [Fintype W] (base : S)
  (A : Qrom.Prover (Domain S) Digest64 W) (Q : ℕ)
include base

theorem reduction :
    Qrom.probability A Qrom.xor Q (failure s ctx grid statement packet) ≤
      Qrom.probability A Qrom.xor Q (found s ctx grid statement packet) +
        21/256 * Pinned.target Q := by
  let x₀ : Prefix S := (base,Key.blank 9)
  let y₀ : Last S := ((base,emptyTicket),0)
  let a := Qrom.JointSum.simulator A Qrom.xor x₀ y₀ Digest64.zero Q
  let T := Domain S × Digest64 × W
  let lab := fun u : T => statement u.2.2
  let body := fun u : T => packet u.2.2
  have invol (d : Digest64) : Function.Involutive (Qrom.xor d) :=
    fun v => (Qrom.xor d).symm_apply_apply v
  have transfer := Qrom.JointSum.probability_eq A Qrom.xor x₀ y₀ Digest64.zero
    Qrom.xor_blank invol Q
  have bound : a.probability₂ Qrom.xor (2*Q) (fun w H G =>
      foldEvent s ctx grid lab body w H G ∨ prefixEvent s ctx grid lab body w H G) ≤
      21/256 * Pinned.target Q :=
    (a.probability₂_split _ _ _ _ _ (fun _ _ _ h => h)).trans
      ((add_le_add (fold_bound s ctx grid lab body base a (2*Q))
        (prefix_bound s ctx grid lab body base a (2*Q))).trans (Pinned.standard_budget Q))
  rw [transfer,transfer]
  refine le_trans ?_ (add_le_add le_rfl bound)
  exact a.probability₂_split _ _ _ _ _ fun w H G =>
    cases_of_failure s ctx grid statement packet w.2.2 H G

end Cryptix.CertiAkita.OuterAir.Paired.Family
