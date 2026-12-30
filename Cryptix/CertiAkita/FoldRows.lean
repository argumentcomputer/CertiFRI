import Cryptix.CertiAkita.FoldExtract
import Cryptix.CertiAkita.Relation

/-!
# Exact branch equations from scalar checks on one fixed table

All eight quotient-corrected rows use a common successor table. In
dimension two, a quotient from an arbitrary table may have a nonzero
linear term. Testing the resulting cubic identity at four points recovers
the two native coefficients without assuming an honest quotient. The
ninth row directly checks the evaluation. The two payload chains in this
profile use canonical encodings at each step.

These are deterministic checks on a supplied table. A single verifier
run does not give all four evaluations or establish common-table binding.
-/

namespace Cryptix.CertiAkita.FoldRows

open FoldExtract

variable {q : Nat} [NeZero q]

def points (q : Nat) [NeZero q] : List (Fin q) := [0, 1, -1, 2]

private theorem unlift (half third : Fin q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) (x y u : R q) (k : Fin q)
    (h : ∀ a ∈ points q, R.eval a x - R.eval a y +
      (a*a+1) * (k - R.eval a u) = 0) : x = y := by
  have hz := h 0 (by simp [points])
  have ho := h 1 (by simp [points])
  have hn := h (-1) (by simp [points])
  have ht := h 2 (by simp [points])
  simp only [R.eval] at hz ho hn ht
  have hx : x.re = y.re := by
    have hd : 2 * (x.re - y.re) = 0 := by grind only
    have he : half * (2 * (x.re - y.re)) = 0 := by rw [hd]; grind only
    grind only
  have hy : x.im = y.im := by
    have hd : 3 * (x.im - y.im) = 0 := by grind only
    have he : third * (3 * (x.im - y.im)) = 0 := by rw [hd]; grind only
    grind only
  exact R.ext hx hy

private theorem scan_sub_eval (half third : Fin q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) (n : Nat) (a x : Nat → R q) (y u : R q)
    (h : ∀ t ∈ points q, R.scan t n a x - R.eval t y - (t*t+1)*R.eval t u = 0) :
    R.dot n a x = y := by
  apply unlift half third hhalf hthird _ _ u (R.carry n a x)
  intro t ht
  have e := h t ht
  rw [R.scan_eq] at e
  grind only

private theorem scan_eval (half third : Fin q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) (n : Nat) (a x : Nat → R q) (y u : R q)
    (h : ∀ t ∈ points q, R.scan t n a x - (t*t+1)*R.eval t u = R.eval t y) :
    R.dot n a x = y := by
  apply scan_sub_eval half third hhalf hthird _ _ _ _ u
  intro t ht
  have := h t ht
  grind only

private theorem scan_sub_scan (half third : Fin q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) (n m : Nat)
    (a x b y : Nat → R q) (u : R q)
    (h : ∀ t ∈ points q, R.scan t n a x - R.scan t m b y - (t*t+1)*R.eval t u = 0) :
    R.dot n a x = R.dot m b y := by
  apply unlift half third hhalf hthird _ _ u (R.carry n a x - R.carry m b y)
  intro t ht
  have e := h t ht
  rw [R.scan_eq, R.scan_eq] at e
  grind only

variable (p : Params q)

/-- The entire successor table, with padding, at the schedule's height. -/
abbrev Table := Fin (2^(p.tail+2)) → Fin q

def read (w : Table p) (i : Nat) : Fin q :=
  if h : i < 2^(p.tail+2) then w ⟨i,h⟩ else 0

def paths (w : Table p) : Paths p :=
  ⟨fun i => p.readFour (read p w) (p.width+p.count+i.val),
   fun i => p.readFour (read p w) (p.width+i.val)⟩

def response (w : Table p) : Response p := fun i => p.readFour (read p w) i.val

/-- The logical values for the source and opening images are read from
`w`. Check that every actual B, D, F and H column is its canonical digit. -/
def Canonical (w : Table p) : Prop :=
  (∀ i : Fin (p.count*p.n),
    p.layout.get (read p w) (p.width+p.count+i.val/p.n) (i.val%p.n) =
      p.planes (extend (paths p w).t) i.val) ∧
  (∀ i : Fin (p.count*p.n),
    p.layout.get (read p w) (p.width+i.val/p.n) (i.val%p.n) =
      p.planes (extend (paths p w).e) i.val) ∧
  (∀ k ∈ [4,5,8,9], ∀ i : Fin p.m,
    p.layout.get (read p w) (p.aux+k) i.val = R.bits p.m (p.readBits (read p w) k) i.val)

instance (w : Table p) : Decidable (Canonical p w) := by
  unfold Canonical
  infer_instance

def Checked (st : Statement q) (c : Challenge p) (w : Table p) : Prop :=
  2 < q ∧ p.Covers ∧ st.r.blocks.length = p.vars ∧ Canonical p w ∧
  (∀ j, Small st.cap (response p w j)) ∧
  (∀ i : Fin 9, ∀ a ∈ points q,
    p.row st.r (coeff p c) a i.val (read p w) = Params.target st.cm st.op st.v a i.val)

instance (st : Statement q) (c : Challenge p) (w : Table p) :
    Decidable (Checked p st c w) := by
  unfold Checked
  infer_instance

private theorem payload (half third : Fin q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) (w : Table p) (hw : Canonical p w)
    (xs ds : Nat → R q) (y : R q) (k j : Nat)
    (hk : k ∈ [4,5,8,9]) (hj : j ∈ [4,5,8,9])
    (hd : ∀ i : Fin (p.count*p.n), ds i.val = p.planes xs i.val)
    (u v b : R q)
    (raw : ∀ a ∈ points q,
      R.scan a (p.count*p.n) (R.pair p.setup) ds - R.eval a (p.readBits (read p w) k) -
        (a*a+1)*R.eval a u = 0)
    (mid : ∀ a ∈ points q,
      R.scan a p.m (R.pair p.setup) (p.layout.get (read p w) (p.aux+k)) -
        R.eval a (p.readBits (read p w) j) - (a*a+1)*R.eval a v = 0)
    (top : ∀ a ∈ points q,
      R.scan a p.m (R.pair p.setup) (p.layout.get (read p w) (p.aux+j)) -
        (a*a+1)*R.eval a b = R.eval a y) :
    p.payload xs = y := by
  have hraw : p.raw xs = p.readBits (read p w) k := by
    refine Eq.trans ?_ (scan_sub_eval half third hhalf hthird _ _ _ _ _ raw)
    exact R.dot_congr _ _ (fun i hi => (hd ⟨i,hi⟩).symm)
  have hmid : p.compress (p.readBits (read p w) k) = p.readBits (read p w) j := by
    refine Eq.trans ?_ (scan_sub_eval half third hhalf hthird _ _ _ _ _ mid)
    exact R.dot_congr _ _ (fun i hi => (hw.2.2 k hk ⟨i,hi⟩).symm)
  rw [Params.payload, hraw, hmid]
  refine Eq.trans ?_ (scan_eval half third hhalf hthird _ _ _ _ _ top)
  exact R.dot_congr _ _ (fun i hi => (hw.2.2 j hj ⟨i,hi⟩).symm)

private theorem matrix (st : Statement q) (c : Challenge p) (w : Table p)
    (half third : Fin q) (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (h : ∀ a ∈ points q,
      p.row st.r (coeff p c) a 1 (read p w) = Params.target st.cm st.op st.v a 1) :
    R.dot p.width (R.pair p.setup) (extend (response p w)) =
      R.dot p.count (coeff p c) (extend (paths p w).t) := by
  have hl := scan_sub_scan half third hhalf hthird p.width p.count (R.pair p.setup)
    (p.readFour (read p w)) (coeff p c)
    (fun i => p.readFour (read p w) (p.width+p.count+i))
    (p.readFour (read p w) (p.aux + Params.qPos 1)) h
  refine Eq.trans (R.dot_congr _ _ ?_) (Eq.trans hl (R.dot_congr _ _ ?_))
  · intro i hi
    simp [extend, response, hi]
  · intro i hi
    simp [extend, paths, hi]

private theorem carrier (st : Statement q) (c : Challenge p) (w : Table p)
    (half third : Fin q) (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (h : ∀ a ∈ points q,
      p.row st.r (coeff p c) a 0 (read p w) = Params.target st.cm st.op st.v a 0) :
    Source.project p.n st.r.pos (extend (response p w)) =
      R.dot p.count (coeff p c) (extend (paths p w).e) := by
  have hl := scan_sub_eval half third hhalf hthird p.count (coeff p c)
    (fun i => p.readFour (read p w) (p.width+i))
    (Source.project p.n st.r.pos (p.readFour (read p w)))
    (p.readFour (read p w) (p.aux + Params.qPos 0)) h
  have hz (j : Nat) (hj : j < 2*p.n) :
      extend (response p w) j = p.readFour (read p w) j := by
    simp [extend, response, show j < p.width from hj]
  refine Eq.trans ?_ (Eq.trans hl.symm (R.dot_congr _ _ ?_))
  · rw [Source.project, Source.project, R.decode_congr 4 p.n (fun i hi => hz i (by omega)),
      R.decode_congr 4 p.n (x := fun i => extend (response p w) (i+p.n))
        (y := fun i => p.readFour (read p w) (i+p.n)) (fun i hi => hz _ (by omega))]
  · intro i hi
    simp [extend, paths, hi]

/-- Four scalar challenge values on this same table suffice for every
ring row. The scalar evaluation needs only one branch. -/
theorem branch (st : Statement q) (c : Challenge p) (w : Table p)
    (half third : Fin q) (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (h : Checked p st c w) :
    Branch p st (paths p w) c (response p w) := by
  obtain ⟨hq, hc, hr, hw, hb, rows⟩ := h
  let u := fun i => p.readFour (read p w) (p.aux + Params.qPos i)
  refine ⟨⟨hq, hc, hr, ?_, ?_, ?_⟩,
    matrix p st c w half third hhalf hthird (rows 1),
    carrier p st c w half third hhalf hthird (rows 0), hb⟩
  · exact payload p half third hhalf hthird w hw _
      (fun i => p.layout.get (read p w) (p.width+p.count+i/p.n) (i%p.n))
      st.cm 4 8 (by decide) (by decide) hw.1 (u 2) (u 4) (u 6) (rows 2) (rows 4) (rows 6)
  · exact payload p half third hhalf hthird w hw _
      (fun i => p.layout.get (read p w) (p.width+i/p.n) (i%p.n))
      st.op 5 9 (by decide) (by decide) hw.2.1 (u 3) (u 5) (u 7) (rows 3) (rows 5) (rows 7)
  · have hv : Source.eval st.r (fun i => p.readFour (read p w) (p.width+i)) = st.v :=
      rows 8 0 (by simp [points])
    refine Eq.trans ?_ hv
    apply mle_congr
    intro i hi
    rw [hr] at hi
    simp [paths, extend, show i < p.count from hi]

/-- An accepting family on bounded tables suffices if the two decoded
paths agree at all nodes. No response or exact ring equations are supplied. -/
theorem extract_rows (st : Statement q) (common : Paths p)
    (half third : Fin q) (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (c : Fin (p.count+1) → Challenge p) (w : Fin (p.count+1) → Table p)
    (chain : ∀ i : Fin p.count, c i.succ = change p (c i.castSucc) i)
    (agree : ∀ k, paths p (w k) = common)
    (ok : ∀ k, Checked p st (c k) (w k)) :
    WeakOpening p st common (extract p half c (fun k => response p (w k))) := by
  apply extract_correct p st common half hhalf c _ chain
  intro k
  rw [← agree k]
  exact branch p st _ _ half third hhalf hthird (ok k)

/-! ## Honest tables -/

def honest (f : Nat → Fin q) (r : Point q) (c : Challenge p) : Table p :=
  fun i => p.witness f r (coeff p c) i.val

theorem read_honest (f : Nat → Fin q) (r : Point q) (c : Challenge p) :
    read p (honest p f r c) = p.witness f r (coeff p c) := by
  funext i
  unfold read
  split
  · rfl
  · next h =>
    exact (p.layout.encode_past _ i (Nat.le_trans (p.size_le) (Nat.le_of_not_gt h))).symm

theorem honest_paths (f : Nat → Fin q) (r : Point q) (c : Challenge p) (hc : p.Covers) :
    paths p (honest p f r c) = pathsOf p f r := by
  unfold paths pathsOf
  rw [read_honest]
  congr 1
  · exact funext fun i => p.read_t f r _ hc i.val i.isLt
  · exact funext fun i => p.read_e f r _ hc i.val i.isLt

theorem honest_response (f : Nat → Fin q) (r : Point q) (c : Challenge p) (hc : p.Covers) :
    response p (honest p f r c) = FoldExtract.response p f c := by
  unfold response
  rw [read_honest]
  exact funext fun j => p.read_z f r _ hc j.val j.isLt

theorem honest_canonical (f : Nat → Fin q) (r : Point q) (c : Challenge p) (hc : p.Covers) :
    Canonical p (honest p f r c) := by
  unfold Canonical
  rw [read_honest, honest_paths p f r c hc]
  have inBounds (i : Fin (p.count * p.n)) : i.val / p.n < p.count := by
    have hn : 0 < p.n := Nat.pos_of_ne_zero fun h => by
      have := i.isLt
      simp [h] at this
    exact (Nat.div_lt_iff_lt_mul hn).mpr i.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [p.digits_t _ _ _ _ i.isLt]
    simp [Params.planes, pathsOf, extend, inBounds i]
  · intro i
    rw [p.digits_e _ _ _ _ i.isLt]
    simp [Params.planes, pathsOf, extend, inBounds i]
  · intro k hk i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [p.digits_bits _ _ _ _ hk _ i.isLt, p.read_bits _ _ _ hc _ hk]

/-- The forward direction is constructive for every initial table, point
of the specified arity, and sign challenge. -/
theorem honest_checked (f : Nat → Fin q) (r : Point q) (cap : Nat) (c : Challenge p)
    (hq : 2 < q) (hc : p.Covers) (hr : r.blocks.length = p.vars) (hcap : 2*p.count ≤ cap) :
    Checked p (statement p f r cap) c (honest p f r c) := by
  refine ⟨hq, hc, hr, honest_canonical p f r c hc, ?_, ?_⟩
  · rw [honest_response p f r c hc]
    exact (honest_branch p f r cap c hq hc hr hcap).2.2.2
  · intro i a _
    rw [read_honest]
    exact p.row_correct f r (coeff p c) a hc hr i.val

end Cryptix.CertiAkita.FoldRows
