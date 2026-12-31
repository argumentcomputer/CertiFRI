import Cryptix.CertiAkita.QuadraticRoot
import CryptixProofs.CertiAkita.AirMle

/-!
# Scalar row of the first quadratic opening

Each partial contracts the pack and position coordinates in fp128².
The two digit tables entering the D images recover the scalar requested
by the AIR verifier. This does not establish opening soundness.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticRoot

open OuterAir

private theorem eval_swap (xs ys : List Ext) (f : ℕ → ℕ → Ext) :
    eval xs (fun i => eval ys (f i)) = eval ys (fun j => eval xs (fun i => f i j)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [eval]
    simp only [eval]
    rw [← ih (fun i j => (1-x) * f (2*i) j + x * f (2*i+1) j)]
    apply congrArg (eval xs)
    funext i
    exact (eval_linear ys (1-x) x (f (2*i)) (f (2*i+1))).symm

theorem scalar_partials (g : Grid) (r : Point) :
    eval r.coords (packed 9 (asTrace g)) =
      eval r.blocks (fun b => eval r.tail (partialAt g r b)) := by
  rw [← r.split_coords, eval_append]
  apply congrArg (eval r.blocks)
  funext b
  rw [eval_append]
  simp only [eval_append, List.length_append, Point.pack_length, Point.tail_length,
    Point.pos_length, packed_trace]
  refine Eq.trans ?_ (eval_swap r.pos r.tail (fun j k =>
    eval r.pack fun u => Ext.embed (g.toArray[(4*b+j)*512 + (8*k+u)]?.getD 0)))
  apply congrArg (eval r.pos)
  funext j
  apply congrArg (eval r.tail)
  funext k
  apply congrArg (eval r.pack)
  funext u
  rw [show 2^(3+6+2)*b+(2^(3+6)*j+(2^3*k+u)) = (4*b+j)*512+(8*k+u) by omega]

theorem scalar_recomposed (g : Grid) (r : Point) :
    scalar r (digits (partials g r)) = eval r.coords (packed 9 (asTrace g)) := by
  rw [scalar_partials, scalar]
  apply eval_congr
  intro b hb
  apply eval_congr
  intro k hk
  exact decoded_partials g r ⟨b, by simpa using hb⟩ ⟨k, by simpa using hk⟩

theorem check_iff (s : Setup) (g : Grid) (req : Request) (b : ByteArray) :
    check s g req b = true ↔
      req.value = eval req.point (packed 9 (asTrace g)) ∧
      ∃ r : Point, req.point = r.coords ∧ decode? b = some (opening s g r) := by
  simp only [check, Option.any_eq_true, Point.ofCoords_iff, Bool.and_eq_true, beq_iff_eq,
    scalar_recomposed, decode_iff, opening]
  constructor
  · rintro ⟨r,eq,val,bs⟩
    exact ⟨eq.symm ▸ val.symm,r,eq,bs⟩
  · rintro ⟨val,r,eq,bs⟩
    exact ⟨r,eq,eq ▸ val.symm,bs⟩

/-- Successful AIR replay fixes the shape without another prover-chosen
length. Requiring the first message additionally checks the scalar row
and the two D,H₁,H₂ chains on this supplied grid. -/
theorem request_iff {H : Oracle 9} {ctx : OuterGkr.Context} {cm : Commitment}
    {pre : ByteArray} {req : Request} (run : requestWith H ctx cm pre = some req)
    (s : Setup) (g : Grid) (b : ByteArray) :
    check s g req b = true ↔
      req.value = eval req.point (packed 9 (asTrace g)) ∧
      b = encode (opening s g ⟨req.point,request_length run⟩) := by
  rw [check_iff]
  constructor
  · rintro ⟨val,r,eq,h⟩
    have same : r = ⟨req.point,request_length run⟩ := by cases r; congr; exact eq.symm
    rw [same, decode_iff] at h
    exact ⟨val,h⟩
  · rintro ⟨val,h⟩
    exact ⟨val,⟨req.point,request_length run⟩,rfl,(decode_iff ..).mpr h⟩

end Cryptix.CertiAkita.Fp128.QuadraticRoot
