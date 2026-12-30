import Cryptix.CertiAkita.Carrier
import Cryptix.CertiAkita.Fp128OpeningCorrect

/-!
# The fp128_dense root folding equations

The same eight dimension-64 challenges multiply the partial opening
evaluations and, via Y ↦ X^8, the 52 dimension-512 source columns.
Recomposing the folded digits commutes with this multiplication.
-/

namespace Cryptix.CertiAkita

namespace Poly

variable {q d : Nat} [NeZero q]

/-- Apply the gadget row to each polynomial coefficient. -/
def unpack (base : Fin q) (n : Nat) (x : Nat → Poly q d) : Poly q d :=
  fun k => Gadget.decode base n (fun i => x i k)

theorem unpack_succ (base : Fin q) (n : Nat) (x : Nat → Poly q d) :
    unpack base (n+1) x = mix base (unpack base n (fun i => x (i+1))) (x 0) := by
  funext k
  simp only [unpack, mix, Gadget.decode]
  grind only

theorem unpack_mul (base : Fin q) (n : Nat) (c : Poly q d) (x : Nat → Poly q d) :
    unpack base n (fun i => mul c (x i)) = mul c (unpack base n x) := by
  induction n generalizing x with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [unpack_succ, unpack_succ, mul_mix, ih (fun i => x (i+1))]

theorem unpack_addRows (base : Fin q) (n b : Nat) (x : Nat → Nat → Poly q d) :
    unpack base n (fun j => addRows b (fun i => x i j)) =
      addRows b (fun i => unpack base n (x i)) := by
  induction n generalizing x with
  | zero =>
    funext k
    symm
    apply sum_zero
    intros
    rfl
  | succ n ih =>
    rw [unpack_succ, ih (fun i j => x i (j+1))]
    funext k
    simp only [unpack_succ, mix, addRows, sum_add, sum_scale]

end Poly

namespace Fp128

/-- The source digits extended by zero outside the eight committed blocks. -/
def sourceBlock (f : Vector F 16384) (i : Nat) : Fin 52 → Poly q 512 :=
  if hi : i < 8 then innerDigits f ⟨i,hi⟩ else fun _ _ => 0

/-- The folded root response (73), with the commitment-ring action
of each challenge induced by the carrier-ring embedding (60). -/
def response (f : Vector F 16384) (c : Fin 8 → Poly q 64) (j : Fin 52) : Poly q 512 :=
  Poly.addRows 8 (fun i => Poly.mul (Poly.embed 8 (Poly.column c i)) (sourceBlock f i j))

/-- Recompose the thirteen base-1024 columns of a position. -/
def position (x : Fin 52 → Poly q 512) (j : Nat) : Poly q 512 :=
  Poly.unpack 1024 13 (fun u => Poly.column x (j*13+u))

private theorem column_response (f : Vector F 16384) (c : Fin 8 → Poly q 64) (j : Nat) :
    Poly.column (response f c) j =
      Poly.addRows 8 (fun i => Poly.mul (Poly.embed 8 (Poly.column c i))
        (Poly.column (sourceBlock f i) j)) := by
  by_cases hj : j < 52
  · simp only [Poly.column, hj, ↓reduceDIte]; rfl
  · funext k
    rw [Poly.column, dite_eq_right hj]
    symm
    apply Poly.sum_zero
    intro i _
    simp only [Poly.column, hj, ↓reduceDIte, Poly.mul_zero]

theorem position_response (f : Vector F 16384) (c : Fin 8 → Poly q 64) (j : Nat) :
    position (response f c) j =
      Poly.addRows 8 (fun i => Poly.mul (Poly.embed 8 (Poly.column c i))
        (position (sourceBlock f i) j)) := by
  simp only [position, column_response, Poly.unpack_addRows, Poly.unpack_mul]

private theorem decode_congr (b : F) (n : Nat) {x y : Nat → F}
    (h : ∀ i, i < n → x i = y i) : Gadget.decode b n x = Gadget.decode b n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Gadget.decode, Gadget.decode, h 0 (by omega),
      ih (x := fun i => x (i+1)) (y := fun i => y (i+1)) (fun i hi => h _ (by omega))]

/-- Unpacking the exact commitment columns recovers the packed input. -/
theorem position_source (f : Vector F 16384) (i : Fin 8) (j : Fin 4) :
    position (sourceBlock f i.val) j.val =
      Poly.packedBlock 8 64 4 (Poly.read f.get) i.val j.val := by
  funext k
  refine Eq.trans ?_ ((innerDigits_recompose f i j k).trans ?_)
  · apply decode_congr
    intro u hu
    simp only [sourceBlock, i.isLt, ↓reduceDIte, Poly.column,
      show j.val*13+u < 52 by omega, hu]
  · unfold Poly.packedBlock
    rw [Poly.read, dite_eq_left (by omega)]
    apply congrArg f.get
    exact Fin.ext (by dsimp; omega)

private theorem projection_packed (r : RootPoint) (f : Nat → F) (i : Nat) (k : Fin 64) :
    Poly.project (d := 64) 8 4 (Poly.openingWeights r.pack.toList r.pos.toList)
      (Poly.packedBlock 8 64 4 f i) k = partialAt r f i k.val := by
  have hp : 2^r.pack.toList.length = 8 := by simp
  have hm : 2^r.pos.toList.length = 4 := by simp
  have he := Poly.project_packed r.pack.toList r.pos.toList f i k
  rw [hp, hm] at he
  exact he

theorem project_source (r : RootPoint) (f : Vector F 16384) (i : Fin 8) :
    Poly.project (d := 64) 8 4 (Poly.openingWeights r.pack.toList r.pos.toList)
      (position (sourceBlock f i.val)) =
      fun k => partialAt r (Poly.read f.get) i.val k.val := by
  funext k
  rw [← projection_packed]
  unfold Poly.project Poly.addRows
  apply Poly.sum_congr
  intro j hj
  exact congrArg (fun x => Poly.contract (d := 64) 8
    (Poly.openingWeights r.pack.toList r.pos.toList j) x k) (position_source f i ⟨j,hj⟩)

/-- The actual root carrier equation (63) against the opening partials. -/
theorem response_carrier (f : Vector F 16384) (r : RootPoint) (c : Fin 8 → Poly q 64) :
    Poly.project (d := 64) 8 4 (Poly.openingWeights r.pack.toList r.pos.toList)
        (position (response f c)) =
      Poly.addRows 8 (fun i => Poly.mul (Poly.column c i)
        (fun k => partialAt r (Poly.read f.get) i k.val)) := by
  rw [funext (position_response f c), Poly.project_fold]
  funext k
  apply Poly.sum_congr
  intro i hi
  exact congrArg (fun e => Poly.mul (Poly.column c i) e k) (project_source r f ⟨i,hi⟩)

/-- The root A row (64) holds for the same folded source digits and
the actual packed implementation of the inner image. -/
theorem response_inner (s : Vector F 65536) (f : Vector F 16384)
    (c : Fin 8 → Poly q 64) :
    image s (response f c) (by decide) =
    Vector.ofFn (Poly.addRows 8 (fun i => Poly.mul (Poly.embed 8 (Poly.column c i))
      (if hi : i < 8 then (inner s f ⟨i,hi⟩).get else fun _ => 0))) := by
  have ha : ∀ i : Fin 65536, Poly.read s.get i.val = s.get i := by
    intro i
    simp [Poly.read]
  rw [image_correct s _ _ (Poly.read s.get) (fun j hj => ha ⟨j, by omega⟩)]
  unfold directImage response
  rw [Poly.action_exchange]
  apply congrArg Vector.ofFn
  funext k
  apply Poly.sum_congr
  intro i hi
  simp only [sourceBlock, hi, ↓reduceDIte, inner_correct s _ ha, directImage]
  have hget {n : Nat} (f : Fin n → F) : (Vector.ofFn f).get = f := funext (get_ofFn f)
  rw [hget]

/-- Evaluate all 52 response columns with carry-free packed products. -/
def packedResponse (f : Vector F 16384) (c : Fin 8 → Poly q 64) :
    Vector (Vector F 512) 52 :=
  Vector.ofFn fun j => Poly.Packed.row (fun i => Poly.embed 8 (c i))
    (fun i => innerDigits f i j)

theorem packedResponse_correct (f : Vector F 16384) (c : Fin 8 → Poly q 64) :
    (fun j => ((packedResponse f c).get j).get) = response f c := by
  let A : RingMatrix q 512 1 8 := fun _ i => Poly.embed 8 (c i)
  funext j k
  rw [packedResponse, get_ofFn]
  refine Eq.trans (Poly.Packed.row_correct A (fun i => innerDigits f i j) 0 k) ?_
  apply Poly.sum_congr
  intro i hi
  simp only [Poly.column, hi, ↓reduceDIte, A, sourceBlock]

/-- The carrier row using exactly the digits that enter the D image. -/
theorem carrier_digits (f : Vector F 16384) (r : RootPoint) (c : Fin 8 → Poly q 64) :
    Poly.project (d := 64) 8 4 (Poly.openingWeights r.pack.toList r.pos.toList)
        (position (fun j => ((packedResponse f c).get j).get)) =
      Poly.addRows 8 (fun i => Poly.mul (Poly.column c i)
        (fun k => decodedPartial (openingDigits (Poly.read f.get) r) i k.val)) := by
  rw [packedResponse_correct, response_carrier]
  funext k
  apply Poly.sum_congr
  intro i hi
  apply congrArg (fun x => Poly.mul (Poly.column c i) x k)
  funext j
  simp only [decodedPartial, hi, j.isLt, ↓reduceDIte]
  exact (openingDigits_recompose _ _ ⟨i,hi⟩ j).symm

/-- Reassemble the 512 coefficients of one inner image from its B slice. -/
def decodedInner (digits : Fin 344 → Poly q 64) : Poly q 512 :=
  fun k => recompose 8 (fun u : Fin 43 =>
    digits ⟨(k.val/64)*43+u.val, by omega⟩ ⟨k.val%64, by omega⟩)

theorem decodedInner_outer (t : Vector F 512) : decodedInner (outerDigits t) = t.get := by
  funext k
  have he := outerDigits_recompose t ⟨k.val/64, by omega⟩ ⟨k.val%64, by omega⟩
  refine he.trans (congrArg t.get ?_)
  exact Fin.ext (by dsimp; omega)

/-- The A row using the same folded response and the original B-slice digits. -/
theorem inner_digits (s : Vector F 65536) (f : Vector F 16384) (c : Fin 8 → Poly q 64) :
    image s (fun j => ((packedResponse f c).get j).get) (by decide) =
    Vector.ofFn (Poly.addRows 8 (fun i => Poly.mul (Poly.embed 8 (Poly.column c i))
      (if hi : i < 8 then decodedInner (outerDigits (inner s f ⟨i,hi⟩))
       else fun _ => 0))) := by
  simp only [packedResponse_correct, decodedInner_outer, response_inner]

end Fp128

end Cryptix.CertiAkita
