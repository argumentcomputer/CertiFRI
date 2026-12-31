import CryptixProofs.CertiAkita.FirstFoldRows

/-!
# Input consistency of the direct first-fold verifier

The reference grid fixes every B input and the folded response to the
actual challenge tuple. When either differs after acceptance, identify
a bounded pair with equal images at the corresponding matrix. The A
response interval includes both endpoints, unlike the digit alphabets
for B and its compressions. No probability estimate is assumed here.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128
open Fp128.QuadraticResponse (Challenges Response)

/-- The matrices use exactly the overlapping setup views from the
verifier and the two inputs are obtained from the two block vectors. -/
def InputMismatch (s : Setup) (x y : Blocks) : Prop :=
  let u := CommitBinding.stack s x
  let v := CommitBinding.stack s y
  (∃ i : Fin 8, CommitBinding.Mismatch s 4 (outerDigits (x.get i)) (outerDigits (y.get i))) ∨
  CommitBinding.Mismatch (n := 2048) (d := 32) s 1
    (compressionDigits u (by decide)) (compressionDigits v (by decide)) ∨
  CommitBinding.Mismatch (n := 256) (d := 16) s 1
    (compressionDigits (CommitBinding.first s u) (by decide))
    (compressionDigits (CommitBinding.first s v) (by decide))

/-- The A row has 52 signed response polynomials of dimension 512. -/
def ResponseMismatch (s : Setup) (x y : Response) : Prop :=
  zCols x ≠ zCols y ∧
  QuadraticResponse.Bounded x ∧ QuadraticResponse.Bounded y ∧
  directImage (Poly.read s.get) (zCols x) = directImage (Poly.read s.get) (zCols y)

/-- The A row is compared only after fixing all eight B inputs. -/
def BindingResidual (s : Setup) (g : Grid) (o : Opening) (c : Challenges) : Prop :=
  let xs := CommitBinding.blocks s g
  let z := QuadraticResponse.response g c
  (o.inputs ≠ xs ∧ InputMismatch s o.inputs xs) ∨
  (o.inputs = xs ∧ o.z ≠ z ∧ ResponseMismatch s o.z z)

private theorem setup_eq (s : Setup) (i : Fin 65536) :
    Poly.read s.get i.val = s.get i := by simp [Poly.read]

private theorem compression {l n d : ℕ} (s : Setup) (x y : Vector F l)
    (live : 0 < l) (shape : n*d = 128*l) (cap : n*d ≤ 65536) (ne : x ≠ y)
    (eq : compress s x live shape cap = compress s y live shape cap) :
    CommitBinding.Mismatch (n := n) (d := d) s 1
      (compressionDigits x live) (compressionDigits y live) := by
  refine ⟨fun e => ne (CommitBinding.compression_injective x y live shape e),
    CommitBinding.compression_bounded x live,CommitBinding.compression_bounded y live,?_⟩
  simpa only [compress_correct s _ (setup_eq s)] using eq

theorem input_mismatch (s : Setup) (x y : Blocks) (ne : x ≠ y)
    (eq : inputPayload s x = inputPayload s y) : InputMismatch s x y := by
  by_cases stack : CommitBinding.stack s x = CommitBinding.stack s y
  · have diff : ∃ i, x.get i ≠ y.get i := by
      by_contra! all
      exact ne (Vector.ext (fun j hj => all ⟨j,hj⟩))
    obtain ⟨i,hi⟩ := diff
    refine Or.inl ⟨i,fun e => hi (CommitBinding.outer_injective _ _ e),
      CommitBinding.outer_bounded _,CommitBinding.outer_bounded _,?_⟩
    rw [← outer_correct s _ (setup_eq s),← outer_correct s _ (setup_eq s)]
    apply Vector.ext
    intro k hk
    have e := congrArg (fun z => z.get ⟨i.val*64+k,by omega⟩) stack
    rw [CommitBinding.stack, CommitBinding.stack,
      stackSlices_at _ i ⟨k,hk⟩, stackSlices_at _ i ⟨k,hk⟩] at e
    exact e
  by_cases first : CommitBinding.first s (CommitBinding.stack s x) =
      CommitBinding.first s (CommitBinding.stack s y)
  · exact Or.inr (Or.inl (compression s _ _ (by decide) (by decide) (by decide) stack first))
  · rw [input_eq, input_eq] at eq
    exact Or.inr (Or.inr (compression s _ _ (by decide) (by decide) (by decide) first eq))

private theorem cols_injective {x y : Response} (h : zCols x = zCols y) : x = y := by
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro k hk
  exact congrFun (congrFun h ⟨j,hj⟩) ⟨k,hk⟩

theorem rows_binding (s : Setup) (g : Grid) (r : Request) (p : QuadraticRoot.Point)
    (o : Opening) (c : Challenges) (support : ∀ i, Sparse.Valid (c.get i))
    (pass : checkRows s (commit s g) r p o c = true) :
    BindingResidual s g o c ∨
      (o.inputs = CommitBinding.blocks s g ∧ o.z = QuadraticResponse.response g c) := by
  obtain ⟨bound,_,payload,_,_,_,row⟩ := (rows_iff ..).mp pass
  by_cases inputs : o.inputs = CommitBinding.blocks s g
  · by_cases same : o.z = QuadraticResponse.response g c
    · exact Or.inr ⟨inputs,same⟩
    · refine Or.inl (Or.inr ⟨inputs,same,fun h => same (cols_injective h),bound,
        QuadraticResponse.response_bound g c support,?_⟩)
      have honest := inner_digits s g (QuadraticResponse.polys c)
      rw [image_correct s _ _ (Poly.read s.get)
        (fun i hi => setup_eq s ⟨i,by omega⟩)] at honest
      rw [inputs] at row
      simp only [slices, CommitBinding.blocks, get_ofFn] at row
      exact row.trans honest.symm
  · refine Or.inl (Or.inl ⟨inputs,input_mismatch s _ _ inputs ?_⟩)
    rw [input_correct, ← payload, input_eq,CommitBinding.commit_eq]

end Cryptix.CertiAkita.OuterAir.FirstFold
