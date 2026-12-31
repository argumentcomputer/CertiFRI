import CryptixProofs.CertiAkita.QuadraticRoot

/-!
# Both fp128² carrier rows share the original root response

Recompose the D digits of the quadratic partials in the same block order
used to authenticate the scalar. Projecting the folded source response
against the real and imaginary parts of the public weights gives the two
respective folds of these recomposed limbs. The original A row uses that
same response and the same eight challenges.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticRoot

open OuterAir

private theorem eval_sum (xs : List Ext) (n : ℕ) (f : ℕ → Values) :
    eval xs (fun k => ∑ i ∈ Finset.range n, f i k) =
      ∑ i ∈ Finset.range n, eval xs (f i) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [eval, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact ih (fun i k => (1-x)*f i (2*k) + x*f i (2*k+1))

private theorem eval_mul (xs : List Ext) (a : Ext) (f : Values) :
    eval xs (fun k => f k * a) = eval xs f * a := by
  simpa [mul_comm a] using eval_linear xs a 0 f f

private theorem pick_sum (side : Side) (n : ℕ) (f : ℕ → Ext) :
    side.pick (∑ i ∈ Finset.range n, f i) = Poly.sum n (fun i => side.pick (f i)) := by
  induction n with
  | zero => cases side <;> simp [Poly.sum, Side.pick]
  | succ n ih =>
    rw [Poly.sum, ← ih, Finset.sum_range_succ]
    cases side <;> rfl

private theorem pick_smul (side : Side) (w : Ext) (a : F) :
    side.pick (w * Ext.embed a) = side.pick w * a := by
  cases side <;> simp [Side.pick]

private theorem as_sum (g : Grid) (r : Point) (b k : ℕ) :
    partialAt g r b k =
      ∑ j ∈ Finset.range 4, ∑ u ∈ Finset.range 8,
        weights r j u * Ext.embed (g.toArray[(4*b+j)*512 + (8*k+u)]?.getD 0) := by
  let f := fun j u => Ext.embed (g.toArray[(4*b+j)*512 + (8*k+u)]?.getD 0)
  trans eval r.pos fun i => eval r.pack fun v =>
    ∑ j ∈ Finset.range 4, ∑ u ∈ Finset.range 8,
      (if i = j ∧ v = u then 1 else 0 : Ext) * f j u
  · apply eval_congr
    intro i hi
    apply eval_congr
    intro v hv
    have h₁ : i < 4 := by simpa using hi
    have h₂ : v < 8 := by simpa using hv
    simp [ite_and, Finset.sum_ite_eq, h₁, h₂, ite_mul, f]
  · simp only [eval_sum, eval_mul, weights, f]

theorem project_source (side : Side) (g : Grid) (r : Point) (b : Fin 8) :
    carrier side r (sourceBlock g b.val) =
      fun k => side.pick (partialAt g r b.val k.val) := by
  funext k
  simp only [carrier, Poly.project, Poly.addRows, as_sum, pick_sum, pick_smul]
  apply Poly.sum_congr
  intro j hj
  rw [position_source g b ⟨j,hj⟩]
  unfold Poly.contract
  apply Poly.sum_congr
  intro u hu
  have hlookup (i : ℕ) : Poly.read g.get i = g.toArray[i]?.getD 0 := by
    by_cases hi : i < 16384 <;> simp [Poly.read, hi, Vector.get]
  rw [Poly.read, dite_eq_left (show 8*k.val + u < 8*64 by omega), Poly.packedBlock,
    hlookup]
  rw [show 8*64*(4*b.val+j) + (8*k.val+u) = (4*b.val+j)*512 + (8*k.val+u) by omega]

theorem carrier_digits (side : Side) (g : Grid) (r : Point) (c : Fin 8 → Poly q 64) :
    carrier side r (fun j => ((packedResponse g c).get j).get) =
      Poly.addRows 8 (fun b => Poly.mul (Poly.column c b)
        (fun k => side.pick (decoded (digits (partials g r)) b k.val))) := by
  rw [packedResponse_correct, carrier, funext (position_response g c), Poly.project_fold]
  funext k
  apply Poly.sum_congr
  intro i hi
  apply congrArg (fun x => Poly.mul (Poly.column c i) x k)
  refine (project_source side g r ⟨i,hi⟩).trans ?_
  funext j
  exact congrArg side.pick (decoded_partials g r ⟨i,hi⟩ j).symm

/-- Evaluate all eight B images and then both commitment compressions. -/
def originalPayload (a : ℕ → F) (ys : Fin 8 → LimbDigits) : Commitment :=
  let stack := stackSlices (fun i => directImage a (ys i))
  let first : Vector F 32 := directImage (n := 2048) a (compressionDigits stack (by decide))
  directImage (n := 256) a (compressionDigits first (by decide))

def openingPayload (a : ℕ → F) (x : Digits) : Message :=
  Vector.ofFn (fun i => ⟨(directLimb a x.re).get i, (directLimb a x.im).get i⟩)

def slices (s : Setup) (g : Grid) (i : Fin 8) := outerDigits (inner s g i)

theorem original_payload (s : Setup) (g : Grid) :
    commit s g = originalPayload (Poly.read s.get) (slices s g) := by
  have h (i : Fin 65536) : Poly.read s.get i.val = s.get i := by simp [Poly.read]
  simp only [commit_direct, directCommit, originalPayload, slices,
    inner_correct s _ h]
  rfl

theorem opening_payload (s : Setup) (x : Digits) :
    message s x = openingPayload (Poly.read s.get) x := by
  apply Vector.ext
  intro i hi
  have h (j : Fin 65536) : Poly.read s.get j.val = s.get j := by simp [Poly.read]
  rw [openingPayload, Vector.getElem_ofFn]
  exact message_correct s _ h x ⟨i,hi⟩

/-- The algebraic rows for fixed public inputs, the candidate B and D
digits and the response. This isolated relation does not impose bounds
on witness digits or prescribe the distribution of fold challenges. -/
def Rows (a : ℕ → F) (cm : Commitment) (req : Request) (bs : ByteArray)
    (c : Fin 8 → Poly q 64) (r : Point) (ys : Fin 8 → LimbDigits)
    (x : Digits) (z : Fin 52 → Poly q 512) : Prop :=
  req.point = r.coords ∧
  cm = originalPayload a ys ∧
  bs = encode (openingPayload a x) ∧
  req.value = scalar r x ∧
  (∀ side, carrier side r z = Poly.addRows 8 (fun i =>
    Poly.mul (Poly.column c i) (fun k => side.pick (decoded x i k.val)))) ∧
  directImage a z = Vector.ofFn (Poly.addRows 8 (fun i =>
    Poly.mul (Poly.embed 8 (Poly.column c i))
      (if hi : i < 8 then decodedInner (ys ⟨i,hi⟩) else fun _ => 0)))

/-- For each challenge tuple, the prover-side check is equivalent to
all the root rows on these honest digits and the actual packed response.
The commitment passed to AIR replay is the one reconstructed from B. -/
theorem request_rows_iff (s : Setup) (g : Grid) {H : Oracle 9} {ctx : OuterGkr.Context}
    {pre : ByteArray} {req : Request}
    (run : requestWith H ctx (commit s g) pre = some req) (bs : ByteArray)
    (c : Fin 8 → Poly q 64) :
    let r : Point := ⟨req.point, request_length run⟩
    check s g req bs = true ↔ Rows (Poly.read s.get) (commit s g) req bs c r (slices s g)
      (digits (partials g r)) (fun j => ((packedResponse g c).get j).get) := by
  rw [request_iff run]
  constructor
  · rintro ⟨value,bytes⟩
    refine ⟨rfl,original_payload s g,?_,?_,fun side => carrier_digits side g _ c,?_⟩
    · rw [bytes, opening, opening_payload]
    · rw [scalar_recomposed]
      exact value
    · rw [← image_correct s _ (by decide) _ (by intro i hi; simp [Poly.read, show i < 65536 by omega])]
      exact inner_digits s g c
  · rintro ⟨_,_,bytes,value,_⟩
    rw [scalar_recomposed] at value
    rw [opening, opening_payload]
    exact ⟨value,bytes⟩

end Cryptix.CertiAkita.Fp128.QuadraticRoot
