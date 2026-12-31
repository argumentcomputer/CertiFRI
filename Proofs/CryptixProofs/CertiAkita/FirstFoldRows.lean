import Cryptix.CertiAkita.FirstFold
import Cryptix.CertiAkita.QuadraticResponseBounds
import CryptixProofs.CertiAkita.QuadraticRootFold

/-!
# Verification equations on arbitrary decoded first-fold data

Here B and D inputs need not have come from any grid. Both carrier
rows and the A equation use the very same bounded response. The
right-hand sides are direct negacyclic matrix actions. The prover
specialization is derived afterward from the honest-digit lemmas.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128
open Fp128.QuadraticRoot (Point Message Partials Side Rows)
open Fp128.QuadraticResponse (Response Challenges polys Bounded)

def slices (x : Blocks) (i : Fin 8) := outerDigits (x.get i)

theorem input_correct (s : Setup) (x : Blocks) :
    inputPayload s x = QuadraticRoot.originalPayload (Poly.read s.get) (slices x) := by
  have ha (i : Fin 65536) : Poly.read s.get i.val = s.get i := by simp [Poly.read]
  simp only [input_eq,CommitBinding.last,CommitBinding.first,CommitBinding.stack,
    QuadraticRoot.originalPayload,slices,outer_correct s _ ha,compress_correct s _ ha]

theorem fold_images (xs : Blocks) (c : Challenges) :
    foldImages xs c = Vector.ofFn (Poly.addRows 8 (fun i =>
      Poly.mul (Poly.embed 8 (Poly.column (polys c) i))
        (if hi : i < 8 then decodedInner (slices xs ⟨i,hi⟩) else fun _ => 0))) := by
  let A : RingMatrix q 512 1 8 := fun _ i => Poly.embed 8 (polys c i)
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  refine (Poly.Packed.row_correct A (fun i => (xs.get i).get) 0 ⟨j,hj⟩).trans ?_
  apply Poly.sum_congr
  intro i hi
  simp only [Poly.column,hi,↓reduceDIte,A,slices,decodedInner_outer]

theorem fold_partials (es : Partials) (c : Challenges) (side : Side) :
    foldPartials es c side = Vector.ofFn (Poly.addRows 8 (fun i =>
      Poly.mul (Poly.column (polys c) i)
        (fun k => side.pick (QuadraticRoot.decoded (QuadraticRoot.digits es) i k.val)))) := by
  let A : RingMatrix q 64 1 8 := fun _ => polys c
  let y : Fin 8 → Poly q 64 :=
    fun i k => side.pick (es.get ⟨i.val*64+k.val,by omega⟩)
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  refine (Poly.Packed.row_correct A y 0 ⟨j,hj⟩).trans ?_
  apply Poly.sum_congr
  intro i hi
  simp only [Poly.column,hi,↓reduceDIte,A]
  apply congrArg (fun v => Poly.mul (polys c ⟨i,hi⟩) v ⟨j,hj⟩)
  funext k
  exact congrArg side.pick (QuadraticRoot.decoded_digits es ⟨i,hi⟩ k).symm

private theorem ofFn_iff {n : ℕ} {x y : Fin n → F} :
    Vector.ofFn x = Vector.ofFn y ↔ x = y := by
  constructor
  · intro h
    funext j
    rw [← get_ofFn x j, ← get_ofFn y j,h]
  · exact congrArg Vector.ofFn

private theorem message_eq (x y : Message) :
    QuadraticRoot.encode x = QuadraticRoot.encode y ↔ x = y := by
  constructor
  · intro h
    exact Option.some.inj (((QuadraticRoot.decode_iff _ _).mpr rfl).symm.trans
      ((QuadraticRoot.decode_iff _ _).mpr h))
  · exact congrArg QuadraticRoot.encode

/-- The checker is equivalent to the original A, B, D and compression
rows, two projections and scalar equation on these transmitted inputs. -/
theorem rows_iff (s : Setup) (cm : Commitment) (r : Request) (p : Point)
    (o : Opening) (c : Challenges) :
    checkRows s cm r p o c = true ↔
      Bounded o.z ∧ Rows (Poly.read s.get) cm r (QuadraticRoot.encode o.msg)
        (polys c) p (slices o.inputs) (QuadraticRoot.digits o.partials) (zCols o.z) := by
  have direct : image s (zCols o.z) (by decide) =
      directImage (Poly.read s.get) (zCols o.z) :=
    image_correct s _ _ _ (by intro i hi; simp [Poly.read, show i < 65536 by omega])
  simp only [checkRows, Bool.and_eq_true, QuadraticResponse.check_iff, same_iff,
    beq_iff_eq, project, fold_partials, ofFn_iff, direct, fold_images, input_correct,
    QuadraticRoot.opening_payload, QuadraticRoot.Rows, message_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨bound,point⟩,value⟩,re⟩,im⟩,eq⟩,msg⟩,cm⟩
    exact ⟨bound,point,cm.symm,msg.symm,value.symm,(by intro side; cases side; exact re; exact im),eq⟩
  · rintro ⟨bound,point,cm,msg,value,both,eq⟩
    exact ⟨⟨⟨⟨⟨⟨⟨bound,point⟩,value.symm⟩,both .real⟩,both .imag⟩,eq⟩,msg.symm⟩,cm.symm⟩

end Cryptix.CertiAkita.OuterAir.FirstFold
