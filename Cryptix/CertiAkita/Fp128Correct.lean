import Cryptix.CertiAkita.Fp128

/-!
# Correctness of the eight-slice fp128 commitment

The specification reads row-major matrix entries from one scalar stream
and uses ordinary negacyclic products. Each of the three layouts below
has an address lemma and an inverse gadget lemma. The final theorem
connects the executable commitment to the two successive compressions
of the eight B images in slice order.
-/

namespace Cryptix.CertiAkita.Fp128

variable {m d n : Nat}

/-- One row of the public coefficient stream (35) acting on n ring elements. -/
def directImage (a : Nat → F) (x : Fin n → Poly q d) : Vector F d :=
  Vector.ofFn (Poly.action (Poly.setupMatrix a d 1 n) x 0)

/-- For this matrix only, it suffices to match the first n·d scalars. -/
theorem image_correct (s : Vector F 65536) (x : Fin n → Poly q d)
    (cap : n*d ≤ 65536) (a : Nat → F)
    (ha : ∀ i, ∀ hi : i < n*d, a i = s.get ⟨i, Nat.lt_of_lt_of_le hi cap⟩) :
    image s x cap = directImage a x := by
  let A := Poly.setupMatrix a d 1 n
  have hA : A 0 = fun (j : Fin n) (k : Fin d) =>
      s.get ⟨j.val*d + k.val, by
        have h := Nat.mul_le_mul_right d j.isLt
        rw [Nat.succ_mul] at h
        omega⟩ := by
    funext j k
    have h := Nat.mul_le_mul_right d j.isLt
    rw [Nat.succ_mul] at h
    simpa only [A, Poly.setupMatrix, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      using ha (j.val*d + k.val) (by omega)
  unfold image directImage
  rw [← hA]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact Poly.Packed.row_correct A x 0 ⟨i, hi⟩

/-- Apply a gadget row to a length-indexed family of digits. -/
def recompose (b : F) (digits : Fin n → F) : F :=
  Gadget.decode b n (fun i => if h : i < n then digits ⟨i,h⟩ else 0)

private theorem recompose_eq (b : F) (digits : Fin n → F) (g : Nat → F)
    (h : ∀ i, digits i = g i.val) (hp : ∀ i, n ≤ i → g i = 0) :
    recompose b digits = Gadget.decode b n g := by
  apply congrArg (Gadget.decode b n)
  funext i
  split
  · next hi => exact h ⟨i,hi⟩
  · exact (hp i (by omega)).symm

/-- Source digits, in position then digit order within each block. -/
def innerDigits (f : Vector F 16384) (i : Fin 8) (j : Fin 52) : Poly q 512 :=
  fun k => Gadget.balanced 512 13
    (f.get ⟨(i.val*4 + j.val/13)*512 + k.val, by omega⟩) (j.val%13)

theorem innerDigits_at (f : Vector F 16384) (i : Fin 8) (p : Fin 4)
    (u : Fin 13) (k : Fin 512) :
    innerDigits f i ⟨p.val*13 + u.val, by omega⟩ k =
      Gadget.balanced 512 13 (f.get ⟨(i.val*4 + p.val)*512 + k.val, by omega⟩) u.val := by
  simp only [innerDigits, show (p.val*13 + u.val)/13 = p.val by omega,
    show (p.val*13 + u.val)%13 = u.val by omega]

theorem innerDigits_recompose (f : Vector F 16384) (i : Fin 8) (p : Fin 4) (k : Fin 512) :
    recompose 1024 (fun u : Fin 13 => innerDigits f i ⟨p.val*13 + u.val, by omega⟩ k) =
    f.get ⟨(i.val*4 + p.val)*512 + k.val, by omega⟩ := by
  rw [recompose_eq _ _ _ (fun u => innerDigits_at f i p u k) (Gadget.balanced_past _ _ _)]
  exact Gadget.decode_balanced 512 13 _ (by decide) (by decide)

/-- Each inner image has eight 64-coefficient groups. Each group contributes
43 consecutive digit columns to the B map. -/
def outerDigits (t : Vector F 512) (j : Fin 344) : Poly q 64 :=
  fun k => Gadget.balanced 4 43 (t.get ⟨(j.val/43)*64 + k.val, by omega⟩) (j.val%43)

theorem outerDigits_at (t : Vector F 512) (g : Fin 8) (u : Fin 43) (k : Fin 64) :
    outerDigits t ⟨g.val*43 + u.val, by omega⟩ k =
      Gadget.balanced 4 43 (t.get ⟨g.val*64 + k.val, by omega⟩) u.val := by
  simp only [outerDigits, show (g.val*43 + u.val)/43 = g.val by omega,
    show (g.val*43 + u.val)%43 = u.val by omega]

theorem outerDigits_recompose (t : Vector F 512) (g : Fin 8) (k : Fin 64) :
    recompose 8 (fun u : Fin 43 => outerDigits t ⟨g.val*43 + u.val, by omega⟩ k) =
    t.get ⟨g.val*64 + k.val, by omega⟩ := by
  rw [recompose_eq _ _ _ (fun u => outerDigits_at t g u k) (Gadget.balanced_past _ _ _)]
  exact Gadget.decode_balanced 4 43 _ (by decide) (by decide)

/-- Bit-major order across the entire previous image, at either depth. -/
def compressionDigits (x : Vector F m) (live : 0 < m) (j : Fin n) : Poly q d :=
  fun k =>
    let idx := j.val*d + k.val
    Gadget.binary 128 (x.get ⟨idx % m, Nat.mod_lt _ live⟩) (idx / m)

/-- Read a scalar by its flat address in the matrix input. -/
def flat (x : Fin n → Poly q d) (i : Fin (n*d)) : F :=
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; have hi := i.isLt; simp [h] at hi)
  x ⟨i.val / d, (Nat.div_lt_iff_lt_mul hd).mpr i.isLt⟩ ⟨i.val % d, Nat.mod_lt _ hd⟩

def planeIndex (shape : n*d = 128*m) (u : Fin 128) (i : Fin m) : Fin (n*d) :=
  ⟨i.val + m*u.val, by
    have h := Nat.mul_le_mul_right m u.isLt
    rw [Nat.succ_mul, Nat.mul_comm u.val] at h
    omega⟩

theorem compressionDigits_at (x : Vector F m) (live : 0 < m)
    (shape : n*d = 128*m) (u : Fin 128) (i : Fin m) :
    flat (compressionDigits x live) (planeIndex shape u i) =
      Gadget.binary 128 (x.get i) u.val := by
  simp only [flat, compressionDigits, Nat.div_add_mod', planeIndex,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt,
    Nat.add_mul_div_left _ _ live, Nat.div_eq_of_lt i.isLt, Nat.zero_add]

theorem compressionDigits_recompose (x : Vector F m) (live : 0 < m)
    (shape : n*d = 128*m) (i : Fin m) :
    recompose 2 (fun u => flat (compressionDigits x live) (planeIndex shape u i)) = x.get i := by
  rw [recompose_eq _ _ _ (fun u => compressionDigits_at x live shape u i) (Gadget.binary_past _ _)]
  exact Gadget.decode_binary 128 _ (by decide)

/-! ## Direct commitment specification -/

/-- Eight single-block B slices share the same matrix. -/
def directSlices (a : Nat → F) (f : Vector F 16384) (i : Fin 8) : Vector F 64 :=
  directImage a (outerDigits (directImage a (innerDigits f i)))

/-- The input to the first compression is the concatenation of the B
images, with the 64 coefficients of each slice contiguous. -/
def stackSlices (us : Fin 8 → Vector F 64) : Vector F 512 :=
  Vector.ofFn fun i => (us ⟨i.val/64, by omega⟩).get ⟨i.val%64, by omega⟩

theorem get_ofFn {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

theorem stackSlices_at (us : Fin 8 → Vector F 64) (i : Fin 8) (k : Fin 64) :
    (stackSlices us).get ⟨i.val*64 + k.val, by omega⟩ = (us i).get k := by
  simp only [stackSlices, get_ofFn, show (i.val*64 + k.val)/64 = i.val by omega,
    show (i.val*64 + k.val)%64 = k.val by omega]

/-- Apply the two public compression matrices F₁ and F₂ to the bit planes
of the stacked B image and the intermediate image, respectively. -/
def directCommit (a : Nat → F) (f : Vector F 16384) : Vector F 16 :=
  let stack := stackSlices (directSlices a f)
  let first : Vector F 32 := directImage (n := 2048) a (compressionDigits stack (by decide))
  directImage (n := 256) a (compressionDigits first (by decide))

variable (s : Vector F 65536) (a : Nat → F)
  (ha : ∀ i : Fin 65536, a i.val = s.get i)

include ha in
theorem inner_correct (f : Vector F 16384) (i : Fin 8) :
    inner s f i = directImage a (innerDigits f i) :=
  image_correct s (innerDigits f i) (by decide) a
    (fun j hj => ha ⟨j, Nat.lt_of_lt_of_le hj (by decide)⟩)

include ha in
theorem outer_correct (t : Vector F 512) :
    outer s t = directImage a (outerDigits t) :=
  image_correct s (outerDigits t) (by decide) a
    (fun j hj => ha ⟨j, Nat.lt_of_lt_of_le hj (by decide)⟩)

include ha in
theorem compress_correct (x : Vector F m) (live : 0 < m)
    (shape : n*d = 128*m) (cap : n*d ≤ 65536) :
    compress s x live shape cap = directImage (n := n) (d := d) a (compressionDigits x live) :=
  image_correct s _ cap a (fun j hj => ha ⟨j, Nat.lt_of_lt_of_le hj cap⟩)

include ha in
/-- Every output coefficient agrees with direct ring arithmetic on the
same 65,536-scalar prefix, independently of the remainder of the stream. -/
theorem commit_correct (f : Vector F 16384) : commit s f = directCommit a f := by
  simp only [commit, directCommit, stackSlices, directSlices, get_ofFn,
    inner_correct s a ha, outer_correct s a ha, compress_correct s a ha]

/-- The executable commitment equals its specification with the setup
prefix extended by zero. -/
theorem commit_direct (f : Vector F 16384) :
    commit s f = directCommit (Poly.read s.get) f := by
  apply commit_correct
  intro i
  simp [Poly.read]

/-- Setup scalars after the first 65,536 cannot change the commitment. -/
theorem directCommit_prefix (b : Nat → F) (f : Vector F 16384)
    (h : ∀ j, j < 65536 → a j = b j) : directCommit a f = directCommit b f := by
  let v : Vector F 65536 := Vector.ofFn (fun i => a i.val)
  have hv (i : Fin 65536) : a i.val = v.get i :=
    (get_ofFn (fun j : Fin 65536 => a j.val) i).symm
  rw [← commit_correct v a hv, ← commit_correct v b (fun i => (h _ i.isLt).symm.trans (hv i))]

end Cryptix.CertiAkita.Fp128
