import CryptixProofs.CertiAkita.MatrixWitnessBounds

/-!
# Deterministic selection among B, H1 and H2

On disagreement of the eight input blocks, compare the complete B
images. If they agree, take the first unequal pair of input blocks.
Otherwise compare the two successive compression images. All operands
come from the submitted blocks or the public reference blocks.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128
open Fp128.CommitBinding (stack first last)
open FirstFold (Setup Blocks inputPayload input_eq)

/-- On equal vectors the default is immaterial. The caller uses this
index only after establishing that the block vectors differ. -/
def index (x y : Blocks) : Fin 8 :=
  ((List.finRange 8).find? (fun i => decide (x.get i ≠ y.get i))).getD 0

theorem index_ne {x y : Blocks} (ne : x ≠ y) :
    x.get (index x y) ≠ y.get (index x y) := by
  let f := fun i => decide (x.get i ≠ y.get i)
  have hit : ((List.finRange 8).find? f).isSome := by
    rw [List.find?_isSome]
    by_contra! h
    exact ne (Vector.ext fun i hi => by
      have z := h ⟨i,hi⟩ (List.mem_finRange _)
      change x.get ⟨i,hi⟩ = y.get ⟨i,hi⟩
      simpa [f] using z)
  obtain ⟨i,found⟩ := Option.isSome_iff_exists.mp hit
  change x.get (((List.finRange 8).find? f).getD 0) ≠
    y.get (((List.finRange 8).find? f).getD 0)
  rw [found]
  have g := List.find?_some found
  exact of_decide_eq_true g

def input (s : Setup) (x y : Blocks) : Witness :=
  let u := stack s x
  let v := stack s y
  if u = v then
    let i := index x y
    difference .b (outerDigits (x.get i)) (outerDigits (y.get i))
  else
    let a := first s u
    let b := first s v
    if a = b then
      difference .first (compressionDigits u (by decide)) (compressionDigits v (by decide))
    else
      difference .last (compressionDigits a (by decide)) (compressionDigits b (by decide))

private theorem setup_at (s : Setup) (i : Fin 65536) :
    Poly.read s.get i.val = s.get i := by simp [Poly.read]

private theorem block {s : Setup} {x y : Blocks} (ne : x ≠ y)
    (eq : stack s x = stack s y) : Relation s
      (difference .b (outerDigits (x.get (index x y))) (outerDigits (y.get (index x y)))) := by
  let i := index x y
  refine of_digits .b (m := 4) (by decide) rfl
    ⟨fun e => index_ne ne (CommitBinding.outer_injective _ _ e),
      CommitBinding.outer_bounded _,CommitBinding.outer_bounded _,?_⟩
  change directImage (Poly.read s.get) (outerDigits (x.get i)) =
    directImage (Poly.read s.get) (outerDigits (y.get i))
  rw [← outer_correct s _ (setup_at s), ← outer_correct s _ (setup_at s)]
  apply Vector.ext
  intro k hk
  have e := congrArg (fun z => z.get ⟨i.val*64+k,by omega⟩) eq
  rw [stack, stack, stackSlices_at _ i ⟨k,hk⟩, stackSlices_at _ i ⟨k,hk⟩] at e
  exact e

private theorem compressed {s : Setup} {l n d : ℕ} {x y : Vector F l}
    (live : 0 < l) (shape : n*d = 128*l) (fits : n*d ≤ 65536) (ne : x ≠ y)
    (eq : compress s x live shape fits = compress s y live shape fits) :
    CommitBinding.Mismatch (n := n) (d := d) s 1
      (compressionDigits x live) (compressionDigits y live) := by
  refine ⟨fun h => ne (CommitBinding.compression_injective x y live shape h),
    CommitBinding.compression_bounded x live, CommitBinding.compression_bounded y live, ?_⟩
  simpa only [compress_correct s _ (setup_at s)] using eq

theorem input_relation {s : Setup} {x y : Blocks} (ne : x ≠ y)
    (eq : inputPayload s x = inputPayload s y) : Relation s (input s x y) := by
  unfold input
  dsimp only
  split
  · next same => exact block ne same
  · next diff =>
    split
    · next agree =>
      exact of_digits .first (m := 1) (by decide) rfl
        (compressed (by decide) (by decide) (by decide) diff agree)
    · next different =>
      rw [input_eq,input_eq] at eq
      exact of_digits .last (m := 1) (by decide) rfl
        (compressed (by decide) (by decide) (by decide) different eq)

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
