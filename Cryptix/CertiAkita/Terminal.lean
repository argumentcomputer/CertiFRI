import Cryptix.CertiAkita.Algebra

/-!
# Direct terminal for Akita (§8.2)

The preceding fold fixes the inner images before the terminal point is
known. Each block has two positions of two coefficients each and one
digit per position. With extension degree one the trace is a two-term
interpolation. The prover discloses every partial before receiving the
ring challenges, then sends the two folded response elements.

The caller supplies the bound images, challenges and coefficient cap.
The verifier checks (128)–(130) with the full list of partials. This
profile does not omit or reconstruct the last block.
-/

namespace Cryptix.CertiAkita.Terminal

variable {q : Nat} [NeZero q]

structure Proof (q : Nat) where
  partials : List (R q)
  z0 : R q
  z1 : R q
  deriving DecidableEq, Repr

/-- One row of the terminal A matrix, using the first four setup coefficients. -/
def image (setup : Nat → Fin q) (x y : R q) : R q :=
  R.pair setup 0 * x + R.pair setup 1 * y

/-- The predecessor sends one image for each of the 2^n live blocks. -/
def images (setup w : Nat → Fin q) (n : Nat) : List (R q) :=
  (List.range (2^n)).map fun i => image setup (R.pair w (2*i)) (R.pair w (2*i+1))

/-- Bind the position bit while keeping both coefficients of a ring element. -/
def project (pos : Fin q) (x y : R q) : R q :=
  R.scale (1 - pos) x + R.scale pos y

/-- The prover's first terminal message, independent of the challenges. -/
def partials (w : Nat → Fin q) (pos : Fin q) (n : Nat) : List (R q) :=
  (List.range (2^n)).map fun i => project pos (R.pair w (2*i)) (R.pair w (2*i+1))

/-- Use the same challenge for the two response columns and both checks
in each block. -/
def weighted (c : Nat → R q) (xs : List (R q)) : R q :=
  (xs.mapIdx fun i x => c i * x).foldr (· + ·) 0

def prove (w : Nat → Fin q) (pos : Fin q) (n : Nat) (c : Nat → R q) : Proof q :=
  let blocks := List.range (2^n)
  ⟨partials w pos n,
    weighted c (blocks.map fun i => R.pair w (2*i)),
    weighted c (blocks.map fun i => R.pair w (2*i+1))⟩

/-- Absolute value of a centered representative, computed over the integers. -/
def magnitude (x : Fin q) : Nat := min x.val (q - x.val)

def inBound (cap : Nat) (p : Proof q) : Bool :=
  decide (magnitude p.z0.re ≤ cap ∧ magnitude p.z0.im ≤ cap ∧
    magnitude p.z1.re ≤ cap ∧ magnitude p.z1.im ≤ cap)

/-- Trace each partial and interpolate the block coordinates. The verifier
checks the length before calling this function. -/
def recover (pack : Fin q) (rs : List (Fin q)) (es : List (R q)) : Fin q :=
  let a := es.toArray
  mle rs fun i => R.trace pack (a[i]?.getD 0)

def verify (setup : Nat → Fin q) (ts : List (R q)) (pack pos : Fin q)
    (rs : List (Fin q)) (v : Fin q) (c : Nat → R q) (cap : Nat) (p : Proof q) : Bool :=
  ts.length == 2^rs.length && p.partials.length == 2^rs.length &&
  inBound cap p &&
  decide (image setup p.z0 p.z1 = weighted c ts) &&
  decide (weighted c p.partials = project pos p.z0 p.z1) &&
  recover pack rs p.partials == v

/-- Characterization for arbitrary statements and proofs. -/
theorem verify_iff (setup : Nat → Fin q) (ts : List (R q)) (pack pos : Fin q)
    (rs : List (Fin q)) (v : Fin q) (c : Nat → R q) (cap : Nat) (p : Proof q) :
    verify setup ts pack pos rs v c cap p = true ↔
    ts.length = 2^rs.length ∧ p.partials.length = 2^rs.length ∧
    magnitude p.z0.re ≤ cap ∧ magnitude p.z0.im ≤ cap ∧
    magnitude p.z1.re ≤ cap ∧ magnitude p.z1.im ≤ cap ∧
    image setup p.z0 p.z1 = weighted c ts ∧
    weighted c p.partials = project pos p.z0 p.z1 ∧
    recover pack rs p.partials = v := by
  simp [verify, inBound, and_assoc]

private theorem weighted_cons (c : Nat → R q) (x : R q) (xs : List (R q)) :
    weighted c (x :: xs) = c 0 * x + weighted (fun i => c (i+1)) xs := by
  simp [weighted, List.mapIdx_cons]

private theorem weighted_linear (f : R q → R q → R q)
    (zero : f 0 0 = 0)
    (step : ∀ r x y u v, f (r*x + u) (r*y + v) = r * f x y + f u v)
    (c x y : Nat → R q) (is : List Nat) :
    f (weighted c (is.map x)) (weighted c (is.map y)) =
    weighted c (is.map fun i => f (x i) (y i)) := by
  induction is generalizing c with
  | nil => simpa [weighted] using zero
  | cons i is ih => simp only [List.map_cons, weighted_cons, step, ih]

/-- Equation (128) for an honest response. -/
theorem image_eq (setup w : Nat → Fin q) (pos : Fin q) (n : Nat) (c : Nat → R q) :
    image setup (prove w pos n c).z0 (prove w pos n c).z1 =
    weighted c (images setup w n) := by
  apply weighted_linear (image setup) _ _ c (fun i => R.pair w (2*i))
    (fun i => R.pair w (2*i+1)) (List.range (2^n))
  · ext <;> simp [image] <;> grind
  · intro r x y u v
    ext <;> simp [image] <;> grind

/-- Equation (129) for an honest response. -/
theorem partials_eq (w : Nat → Fin q) (pos : Fin q) (n : Nat) (c : Nat → R q) :
    weighted c (partials w pos n) = project pos (prove w pos n c).z0 (prove w pos n c).z1 := by
  symm
  apply weighted_linear (project pos) _ _ c (fun i => R.pair w (2*i))
    (fun i => R.pair w (2*i+1)) (List.range (2^n))
  · ext <;> simp [project, R.scale] <;> grind
  · intro r x y u v
    ext <;> simp [project, R.scale] <;> grind

/-- Equation (130). Reordering the packing and position interpolations
recovers the low-bit-first evaluation of the original table. -/
theorem recover_eq (w : Nat → Fin q) (pack pos : Fin q) (rs : List (Fin q)) :
    recover pack rs (partials w pos rs.length) = mle (pack :: pos :: rs) w := by
  simp only [recover, mle]
  apply mle_congr
  intro i hi
  simp [partials, List.getElem?_range hi, R.trace, project, R.scale, R.pair, bindBit, lerp]
  grind

/-- For the honest prover and matching predecessor images, acceptance
requires exactly an admissible response and the correct claimed value. -/
theorem verify_prove_iff (setup w : Nat → Fin q) (pack pos : Fin q) (rs : List (Fin q))
    (v : Fin q) (c : Nat → R q) (cap : Nat) :
    verify setup (images setup w rs.length) pack pos rs v c cap (prove w pos rs.length c) = true ↔
    inBound cap (prove w pos rs.length c) = true ∧ mle (pack :: pos :: rs) w = v := by
  rw [verify_iff, image_eq, ← partials_eq]
  have hp : (prove w pos rs.length c).partials = partials w pos rs.length := rfl
  have hl : (partials w pos rs.length).length = 2^rs.length := by simp [partials]
  simp [images, hp, hl, recover_eq, inBound, and_assoc]

/-- All honest proofs whose responses satisfy the scheduled bound verify
against the actual multilinear evaluation, for any supplied challenges. -/
theorem complete (setup w : Nat → Fin q) (pack pos : Fin q) (rs : List (Fin q))
    (c : Nat → R q) (cap : Nat) (h : inBound cap (prove w pos rs.length c) = true) :
    verify setup (images setup w rs.length) pack pos rs
      (mle (pack :: pos :: rs) w) c cap (prove w pos rs.length c) = true := by
  rw [verify_prove_iff]
  exact ⟨h, rfl⟩

end Cryptix.CertiAkita.Terminal
