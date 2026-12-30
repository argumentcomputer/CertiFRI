import Cryptix.CertiAkita.FoldExtract

/-!
# Extraction from accepted terminal responses

Fix the images and all disclosed partials before the challenge. Two
accepting responses differing at one challenge coordinate recover one
block. A path flipping the coordinates in order recovers a single table
with the specified images, partials and evaluation. The bound applies to
each block multiplied by its challenge difference.
-/

namespace Cryptix.CertiAkita.TerminalExtract

open FoldExtract

structure Statement (q : Nat) where
  setup : Nat → Fin q
  images : List (R q)
  partials : List (R q)
  r : Point q
  v : Fin q
  cap : Nat

variable {q : Nat}

/-- Reuse the sign challenge index and its permutations from the packing
fold. Each terminal block has two positions with one digit each. -/
def Statement.params (st : Statement q) : Params q :=
  ⟨st.setup, st.r.blocks.length, 1, 1, st.cap⟩

abbrev Response (q : Nat) := R q × R q

structure Opening (st : Statement q) where
  source : Fin st.params.count → Response q
  signs : Challenge st.params

variable [NeZero q] (st : Statement q)

/-- Only the two response elements are supplied after the challenge. -/
def check (c : Challenge st.params) (z : Response q) : Bool :=
  Terminal.verify st.setup st.images st.r.pack st.r.pos st.r.blocks st.v
    (coeff st.params c) st.cap ⟨st.partials, z.1, z.2⟩

/-- Determinant of the two public terminal response equations. -/
def determinant : R q :=
  R.scale st.r.pos (R.pair st.setup 0) - R.scale (1-st.r.pos) (R.pair st.setup 1)

private theorem unmix (x y : R q) :
    let t := Terminal.image st.setup x y
    let e := Terminal.project st.r.pos x y
    determinant st * x = R.scale st.r.pos t - R.pair st.setup 1 * e ∧
    determinant st * y = R.pair st.setup 0 * e - R.scale (1-st.r.pos) t := by
  dsimp only [determinant, Terminal.image, Terminal.project]
  constructor <;> ext <;> simp [R.scale] <;> grind only

private theorem one_mul (z : R q) : (⟨1,0⟩ : R q) * z = z := by
  apply R.ext <;> simp only [R.mul_re, R.mul_im] <;> grind only

/-- Under this explicit unit condition the terminal response is unique
for fixed images, partials and challenge, even for a dishonest prover. -/
theorem unique (inv : R q) (h : inv * determinant st = ⟨1,0⟩)
    (c : Challenge st.params) (z z' : Response q)
    (hz : check st c z = true) (hz' : check st c z' = true) : z = z' := by
  unfold check at hz hz'
  obtain ⟨_,_,_,_,_,_,ht,he,_⟩ := (Terminal.verify_iff ..).mp hz
  obtain ⟨_,_,_,_,_,_,ht',he',_⟩ := (Terminal.verify_iff ..).mp hz'
  dsimp only at ht he ht' he'
  have cancel (x y : R q) (e : determinant st * x = determinant st * y) : x = y := by
    have eq := congrArg (inv * ·) e
    simpa only [← R.mul_assoc, h, one_mul] using eq
  have first := unmix st z.1 z.2
  have second := unmix st z'.1 z'.2
  dsimp only at first second
  rw [ht, ← he] at first
  rw [ht', ← he'] at second
  exact Prod.ext (cancel _ _ (first.1.trans second.1.symm))
    (cancel _ _ (first.2.trans second.2.symm))

def recover (half : Fin q) (s : Sign) (z z' : Response q) : Response q :=
  (Sign.inverse half s * (z'.1 - z.1), Sign.inverse half s * (z'.2 - z.2))

def extract (half : Fin q) (c : Fin (st.params.count + 1) → Challenge st.params)
    (z : Fin (st.params.count + 1) → Response q) : Opening st where
  source i := recover half (c i.castSucc i) (z i.castSucc) (z i.succ)
  signs i := c i.castSucc i

private def entry (xs : List (R q)) (j : Nat) := xs[j]?.getD 0

private theorem dot_head (c f : Nat → R q) (n : Nat) :
    R.dot (n+1) c f = c 0 * f 0 + R.dot n (fun j => c (j+1)) (fun j => f (j+1)) := by
  induction n with
  | zero =>
    simp only [R.dot]
    exact R.add_comm _ _
  | succ n ih =>
    rw [R.dot, ih, R.add_assoc, R.dot]

private theorem weighted_dot (c : Nat → R q) (xs : List (R q)) :
    Terminal.weighted c xs = R.dot xs.length c (entry xs) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have hc : Terminal.weighted c (x :: xs) =
        c 0 * x + Terminal.weighted (fun j => c (j+1)) xs := by
      simp [Terminal.weighted, List.mapIdx_cons]
    rw [hc, ih, List.length_cons, dot_head]
    rfl

private theorem weighted_change (xs : List (R q)) (h : xs.length = st.params.count)
    (c : Challenge st.params) (i : Fin st.params.count) :
    Terminal.weighted (coeff st.params (change st.params c i)) xs -
      Terminal.weighted (coeff st.params c) xs = Sign.delta q (c i) * entry xs i.val := by
  let f := fun j : Fin st.params.count => entry xs j.val
  have eq (a : Challenge st.params) : Terminal.weighted (coeff st.params a) xs =
      R.dot st.params.count (coeff st.params a) (extend f) := by
    rw [weighted_dot, h]
    apply R.dot_congr
    intro j hj
    simp [extend, f, hj]
  rw [eq, eq, coeff_change]

private theorem image_sub (d : R q) (z z' : Response q) :
    Terminal.image st.setup (d * (z'.1 - z.1)) (d * (z'.2 - z.2)) =
      d * (Terminal.image st.setup z'.1 z'.2 - Terminal.image st.setup z.1 z.2) := by
  ext <;> simp [Terminal.image] <;> grind only

private theorem project_sub (d : R q) (z z' : Response q) :
    Terminal.project st.r.pos (d * (z'.1 - z.1)) (d * (z'.2 - z.2)) =
      d * (Terminal.project st.r.pos z'.1 z'.2 - Terminal.project st.r.pos z.1 z.2) := by
  ext <;> simp [Terminal.project, R.scale] <;> grind only

private theorem scaled_bound (half : Fin q) (hhalf : half + half = 1) (s : Sign)
    (u v : R q) (hu : Small st.cap u) (hv : Small st.cap v) :
    Small (2 * st.cap) (Sign.delta q s * (Sign.inverse half s * (v-u))) := by
  rw [← R.mul_assoc, R.mul_comm (Sign.delta q s), R.mul_assoc, Sign.cancel half hhalf,
    Small, R.sub_re, R.sub_im]
  obtain ⟨ur, ui⟩ := hu
  obtain ⟨vr, vi⟩ := hv
  constructor <;> apply Nat.le_trans (magnitude_sub _ _) <;> omega

/-- The weak certificate for a pair of positions in a terminal block. -/
def BlockBound (s : Sign) (b : Response q) : Prop :=
  let d := Sign.delta q s
  (∃ inv : R q, inv * d = ⟨1,0⟩) ∧
  Terminal.magnitude d.re + Terminal.magnitude d.im ≤ 2 ∧
  Small (2 * st.cap) (d * b.1) ∧ Small (2 * st.cap) (d * b.2)

/-- The two exact equations and coefficient bounds from any two accepting
terminal proofs that share their pre-challenge data. -/
theorem recover_correct (half : Fin q) (hhalf : half + half = 1)
    (c : Challenge st.params) (i : Fin st.params.count) (z z' : Response q)
    (hz : check st c z = true) (hz' : check st (change st.params c i) z' = true) :
    let b := recover half (c i) z z'
    Terminal.image st.setup b.1 b.2 = st.images[i.val]?.getD 0 ∧
    Terminal.project st.r.pos b.1 b.2 = st.partials[i.val]?.getD 0 ∧
    BlockBound st (c i) b := by
  unfold check at hz hz'
  obtain ⟨ht,he,ar,ai,br,bi,ha,hb,_⟩ := (Terminal.verify_iff ..).mp hz
  obtain ⟨_,_,ar',ai',br',bi',ha',hb',_⟩ := (Terminal.verify_iff ..).mp hz'
  dsimp only [recover] at *
  constructor
  · rw [image_sub st _ z z', ha', ha, weighted_change st st.images ht, Sign.cancel half hhalf]
    rfl
  constructor
  · rw [project_sub st _ z z', ← hb', ← hb, weighted_change st st.partials he,
      Sign.cancel half hhalf]
    rfl
  · exact ⟨⟨_, Sign.inverse_delta half hhalf _⟩, Sign.delta_norm _,
      scaled_bound st half hhalf _ _ _ ⟨ar,ai⟩ ⟨ar',ai'⟩,
      scaled_bound st half hhalf _ _ _ ⟨br,bi⟩ ⟨br',bi'⟩⟩

variable {st}

private def Opening.ringAt (out : Opening st) (j : Nat) : R q :=
  if j % 2 = 0 then extend (fun i => (out.source i).1) (j/2)
  else extend (fun i => (out.source i).2) (j/2)

/-- The table in coefficient, position, block order. Unused indices are zero. -/
def Opening.table (out : Opening st) (k : Nat) : Fin q :=
  let x := out.ringAt (k/2)
  if k % 2 = 0 then x.re else x.im

private theorem table_pair (out : Opening st) (j : Nat) :
    R.pair out.table j = out.ringAt j := by
  simp [R.pair, Opening.table, show 2*j % 2 = 0 by omega, show 2*j / 2 = j by omega,
    show (2*j+1) / 2 = j by omega]

theorem table_block (out : Opening st) (i : Fin st.params.count) :
    R.pair out.table (2*i.val) = (out.source i).1 ∧
    R.pair out.table (2*i.val+1) = (out.source i).2 := by
  rw [table_pair, table_pair]
  simp only [Opening.ringAt, show 2*i.val % 2 = 0 by omega,
    show (2*i.val+1) % 2 ≠ 0 by omega, show 2*i.val / 2 = i.val by omega,
    show (2*i.val+1) / 2 = i.val by omega, ↓reduceIte, extend_get, and_self]

private theorem rebuild {n : Nat} (xs : List (R q)) (hx : xs.length = n)
    (f : Nat → R q) (h : ∀ i : Fin n, f i.val = xs[i.val]?.getD 0) :
    (List.range n).map f = xs := by
  apply List.ext_getElem (by simp [hx])
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, h ⟨i, by omega⟩]
  simp [hi]

variable (st)

/-- One table satisfies both public lists and the original scalar evaluation. -/
def WeakOpening (out : Opening st) : Prop :=
  Terminal.images st.setup out.table st.r.blocks.length = st.images ∧
  Terminal.partials out.table st.r.pos st.r.blocks.length = st.partials ∧
  mle (st.r.pack :: st.r.pos :: st.r.blocks) out.table = st.v ∧
  ∀ i, BlockBound st (out.signs i) (out.source i)

theorem extract_correct (half : Fin q) (hhalf : half + half = 1)
    (c : Fin (st.params.count + 1) → Challenge st.params)
    (z : Fin (st.params.count + 1) → Response q)
    (chain : ∀ i : Fin st.params.count, c i.succ = change st.params (c i.castSucc) i)
    (ok : ∀ k, check st (c k) (z k) = true) :
    WeakOpening st (extract st half c z) := by
  let out := extract st half c z
  have blocks (i : Fin st.params.count) :
      Terminal.image st.setup (out.source i).1 (out.source i).2 = st.images[i.val]?.getD 0 ∧
      Terminal.project st.r.pos (out.source i).1 (out.source i).2 = st.partials[i.val]?.getD 0 ∧
      BlockBound st (out.signs i) (out.source i) := by
    have next := ok i.succ
    rw [chain i] at next
    exact recover_correct st half hhalf _ i _ _ (ok i.castSucc) next
  have valid := ok 0
  unfold check at valid
  obtain ⟨ht,he,_,_,_,_,_,_,hv⟩ := (Terminal.verify_iff ..).mp valid
  have images : Terminal.images st.setup out.table st.r.blocks.length = st.images := by
    apply rebuild st.images ht
    intro i
    rw [(table_block out i).1, (table_block out i).2]
    exact (blocks i).1
  have partials : Terminal.partials out.table st.r.pos st.r.blocks.length = st.partials := by
    apply rebuild st.partials he
    intro i
    rw [(table_block out i).1, (table_block out i).2]
    exact (blocks i).2.1
  refine ⟨images, partials, ?_, fun i => (blocks i).2.2⟩
  change mle _ out.table = _
  rw [← Terminal.recover_eq, partials]
  exact hv

end Cryptix.CertiAkita.TerminalExtract
