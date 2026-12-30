import Cryptix.CertiAkita.Commit
import Cryptix.CertiAkita.Terminal

/-!
# One packing fold with a common authenticated pair of paths

The reference profile uses four signed monomials in dimension two.
Two branches differing by a sign flip at a single coordinate determine
the corresponding source block. The extractor needs the exact carrier
and matrix equations of each branch, after the successor checks have been
discharged, and common inner images and partials under the public payloads.
The compressed paths here use the reference profile's canonical digits.
Acceptance at a single evaluation point does not supply these hypotheses.
-/

namespace Cryptix.CertiAkita.FoldExtract

inductive Sign where
  | one | negOne | x | negX
  deriving Repr, DecidableEq

namespace Sign

def flip : Sign → Sign
  | one => negOne
  | negOne => one
  | x => negX
  | negX => x

@[simp] theorem flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl

theorem flip_ne (s : Sign) : s.flip ≠ s := by cases s <;> decide

def toFin : Sign → Fin 4
  | one => 0
  | negOne => 1
  | x => 2
  | negX => 3

def ofFin (i : Fin 4) : Sign :=
  match i.val with
  | 0 => one
  | 1 => negOne
  | 2 => x
  | _ => negX

@[simp] theorem ofFin_toFin (s : Sign) : ofFin (toFin s) = s := by cases s <;> rfl

@[simp] theorem toFin_ofFin (i : Fin 4) : toFin (ofFin i) = i := by
  revert i
  decide

def val (q : Nat) [NeZero q] : Sign → R q
  | one => ⟨1,0⟩
  | negOne => ⟨-1,0⟩
  | x => ⟨0,1⟩
  | negX => ⟨0,-1⟩

def delta (q : Nat) [NeZero q] (s : Sign) : R q := val q s.flip - val q s

/-- For `s = X`, the difference is `-2X` and its inverse is `X/2`. -/
def inverse {q : Nat} [NeZero q] (half : Fin q) : Sign → R q
  | one => ⟨-half,0⟩
  | negOne => ⟨half,0⟩
  | x => ⟨0,half⟩
  | negX => ⟨0,-half⟩

theorem inverse_delta {q : Nat} [NeZero q] (half : Fin q) (hhalf : half + half = 1)
    (s : Sign) : inverse half s * delta q s = ⟨1,0⟩ := by
  cases s <;> ext <;> simp only [inverse, delta, flip, val, R.mul_re, R.mul_im,
    R.sub_re, R.sub_im] <;> grind only

end Sign

variable {q : Nat} (p : Params q)

abbrev Challenge := Fin p.count → Sign
abbrev Response := Fin p.width → R q

def change (c : Challenge p) (i : Fin p.count) : Challenge p :=
  fun j => if j = i then (c j).flip else c j

theorem change_apply (c : Challenge p) (i j : Fin p.count) :
    change p c i j = if j = i then (c j).flip else c j := rfl

@[simp] theorem change_same (c : Challenge p) (i : Fin p.count) :
    change p c i i = (c i).flip := by simp [change]

theorem change_other (c : Challenge p) (i j : Fin p.count) (h : j ≠ i) :
    change p c i j = c j := by simp [change, h]

@[simp] theorem change_change (c : Challenge p) (i : Fin p.count) :
    change p (change p c i) i = c := by
  funext j
  by_cases h : j = i <;> simp [change, h]

structure Statement (q : Nat) where
  cm : R q
  op : R q
  r : Point q
  v : Fin q
  /-- The response bound for this packing fold, separate from the terminal cap. -/
  cap : Nat

structure Paths (p : Params q) where
  t : Fin p.count → R q
  e : Fin p.count → R q

structure Opening (p : Params q) where
  source : Fin p.count → Response p
  signs : Challenge p

variable [NeZero q]

def extend {n : Nat} (f : Fin n → R q) (i : Nat) : R q :=
  if h : i < n then f ⟨i,h⟩ else 0

@[simp] theorem extend_get {n : Nat} (f : Fin n → R q) (i : Fin n) :
    extend f i.val = f i := by simp [extend]

def coeff (c : Challenge p) : Nat → R q := extend (fun i => Sign.val q (c i))

def Small (cap : Nat) (a : R q) : Prop :=
  Terminal.magnitude a.re ≤ cap ∧ Terminal.magnitude a.im ≤ cap

instance (cap : Nat) (a : R q) : Decidable (Small cap a) := by
  unfold Small
  infer_instance

def PathOK (st : Statement q) (paths : Paths p) : Prop :=
  2 < q ∧ p.Covers ∧ st.r.blocks.length = p.vars ∧
  p.payload (extend paths.t) = st.cm ∧ p.payload (extend paths.e) = st.op ∧
  Source.eval st.r (extend paths.e) = st.v

instance (st : Statement q) (paths : Paths p) : Decidable (PathOK p st paths) := by
  unfold PathOK
  infer_instance

/-- Exact, pre-ring-switching rows of one challenge branch. -/
def Branch (st : Statement q) (paths : Paths p) (c : Challenge p) (z : Response p) : Prop :=
  PathOK p st paths ∧
  R.dot p.width (R.pair p.setup) (extend z) = R.dot p.count (coeff p c) (extend paths.t) ∧
  Source.project p.n st.r.pos (extend z) = R.dot p.count (coeff p c) (extend paths.e) ∧
  ∀ j, Small st.cap (z j)

instance (st : Statement q) (paths : Paths p) (c : Challenge p) (z : Response p) :
    Decidable (Branch p st paths c z) := by
  unfold Branch
  infer_instance

/-- A weak opening bounds the source after multiplying by a small unit.
The source digits themselves need not be canonical. -/
def WeakOpening (st : Statement q) (paths : Paths p) (out : Opening p) : Prop :=
  PathOK p st paths ∧ ∀ i : Fin p.count,
    R.dot p.width (R.pair p.setup) (extend (out.source i)) = paths.t i ∧
    Source.project p.n st.r.pos (extend (out.source i)) = paths.e i ∧
    let d := Sign.delta q (out.signs i)
    (∃ inv : R q, inv * d = ⟨1,0⟩) ∧
    Terminal.magnitude d.re + Terminal.magnitude d.im ≤ 2 ∧
    ∀ j, Small (2 * st.cap) (d * out.source i j)

def recover (half : Fin q) (s : Sign) (z z' : Response p) : Response p :=
  fun j => Sign.inverse half s * (z' j - z j)

/-- A path of consecutive sibling pairs needs one more branch than the
number of coordinates. Coordinate i is flipped between step i and i+1. -/
def extract (half : Fin q) (c : Fin (p.count+1) → Challenge p)
    (z : Fin (p.count+1) → Response p) : Opening p where
  source i := recover p half (c i.castSucc i) (z i.castSucc) (z i.succ)
  signs i := c i.castSucc i

/-! ## Coefficient bounds and units -/

open Terminal (magnitude)

omit [NeZero q] in
theorem magnitude_sub (a b : Fin q) : magnitude (a - b) ≤ magnitude a + magnitude b := by
  unfold magnitude
  by_cases h : b ≤ a
  · rw [Fin.sub_val_of_le h]
    omega
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (show q - b.val + a.val < q by omega)]
    omega

private theorem magnitude_one : magnitude (1 : Fin q) ≤ 1 := by
  change min (1 % q) _ ≤ 1
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.mod_le _ _)

private theorem magnitude_neg (a : Fin q) : magnitude (-a) = magnitude a := by
  unfold magnitude
  rw [Fin.val_neg]
  split
  · subst a
    simp
  · omega

theorem Sign.delta_norm (s : Sign) :
    magnitude (Sign.delta q s).re + magnitude (Sign.delta q s).im ≤ 2 := by
  have hr := magnitude_sub (Sign.val q s.flip).re (Sign.val q s).re
  have hi := magnitude_sub (Sign.val q s.flip).im (Sign.val q s).im
  have h0 : magnitude (0 : Fin q) = 0 := rfl
  have h1 : magnitude (1 : Fin q) ≤ 1 := magnitude_one
  unfold delta
  rw [R.sub_re, R.sub_im]
  cases s <;> simp only [flip, val, magnitude_neg, h0] at hr hi ⊢ <;> omega

theorem Sign.cancel (half : Fin q) (hhalf : half + half = 1) (s : Sign) (a : R q) :
    Sign.inverse half s * (Sign.delta q s * a) = a := by
  rw [← R.mul_assoc, Sign.inverse_delta half hhalf s]
  ext <;> simp <;> grind only

theorem recover_scaled (half : Fin q) (hhalf : half + half = 1)
    (s : Sign) (z z' : Response p) (j : Fin p.width) :
    Sign.delta q s * recover p half s z z' j = z' j - z j := by
  rw [recover, ← R.mul_assoc, R.mul_comm (Sign.delta q s), R.mul_assoc, Sign.cancel half hhalf]

theorem recover_bound (half : Fin q) (hhalf : half + half = 1)
    (s : Sign) (z z' : Response p) (cap : Nat)
    (hz : ∀ j, Small cap (z j)) (hz' : ∀ j, Small cap (z' j)) (j : Fin p.width) :
    Small (2 * cap) (Sign.delta q s * recover p half s z z' j) := by
  rw [recover_scaled p half hhalf, Small, R.sub_re, R.sub_im]
  obtain ⟨hr, hi⟩ := hz j
  obtain ⟨hr', hi'⟩ := hz' j
  constructor <;> apply Nat.le_trans (magnitude_sub _ _) <;> omega

/-! ## Linear equations on a pair of exact branches -/

private theorem dot_same (a b x : Nat → R q) (n : Nat)
    (same : ∀ i, i < n → b i = a i) : R.dot n b x = R.dot n a x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R.dot, R.dot, ih (fun i hi => same i (by omega)), same n (by omega)]

private theorem dot_change (a b x : Nat → R q) (i n : Nat) (hi : i < n)
    (same : ∀ k, k < n → k ≠ i → b k = a k) :
    R.dot n b x - R.dot n a x = (b i - a i) * x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [R.dot, R.dot]
    by_cases h : n = i
    · subst i
      rw [dot_same a b x n (fun k hk => same k (by omega) (by omega))]
      ext <;> simp <;> grind only
    · rw [same n (by omega) h, ← ih (by omega) (fun k hk => same k (by omega))]
      ext <;> simp <;> grind only

private theorem changed_sum (c : Challenge p) (i : Fin p.count) (f : Nat → R q) :
    R.dot p.count (coeff p (change p c i)) f -
      R.dot p.count (coeff p c) f = Sign.delta q (c i) * f i.val := by
  rw [dot_change _ _ _ i.val p.count i.isLt]
  · simp only [coeff, extend_get, change_same, Sign.delta]
  · intro k hk hi
    have hki : (⟨k,hk⟩ : Fin p.count) ≠ i := fun h => hi (congrArg Fin.val h)
    simp only [coeff, extend, hk, ↓reduceDIte, change_other _ _ _ _ hki]

theorem coeff_change (c : Challenge p) (i : Fin p.count) (f : Fin p.count → R q) :
    R.dot p.count (coeff p (change p c i)) (extend f) -
      R.dot p.count (coeff p c) (extend f) = Sign.delta q (c i) * f i := by
  rw [changed_sum, extend_get]

private theorem dot_sub (a : Nat → R q) (d : R q) (x y : Nat → R q) (n : Nat) :
    R.dot n a (fun j => d * (x j - y j)) = d * (R.dot n a x - R.dot n a y) := by
  induction n with
  | zero => apply R.ext <;> simp [R.dot] <;> grind only
  | succ n ih =>
    rw [R.dot, ih, R.dot, R.dot]
    apply R.ext <;> simp <;> grind only

private theorem decode_sub (d : R q) (x y : Nat → R q) (n : Nat) :
    R.decode 4 n (fun j => d * (x j - y j)) = d * (R.decode 4 n x - R.decode 4 n y) := by
  induction n generalizing x y with
  | zero => apply R.ext <;> simp [R.decode, Gadget.decode] <;> grind only
  | succ n ih =>
    rw [R.decode_succ, ih (fun j => x (j+1)) (fun j => y (j+1)), R.decode_succ, R.decode_succ]
    clear ih
    apply R.ext <;> simp [R.scale] <;> grind only

private theorem project_sub (d : R q) (x y : Nat → R q) (n : Nat) (pos : Fin q) :
    Source.project n pos (fun j => d * (x j - y j)) =
      d * (Source.project n pos x - Source.project n pos y) := by
  simp only [Source.project]
  rw [decode_sub, decode_sub d (fun j => x (j+n)) (fun j => y (j+n))]
  apply R.ext <;> simp [R.scale] <;> grind only

private theorem extend_recover (half : Fin q) (s : Sign) (z z' : Response p) :
    extend (recover p half s z z') =
      fun j => Sign.inverse half s * (extend z' j - extend z j) := by
  funext j
  by_cases h : j < p.width
  · simp [extend, h, recover]
  · apply R.ext <;> simp [extend, h] <;> grind only

/-- Two neighboring branches give both equations for the same extracted block.
The inverse is applied in the ring before either scalar evaluation. -/
theorem recover_correct (st : Statement q) (paths : Paths p) (half : Fin q)
    (hhalf : half + half = 1) (c : Challenge p) (i : Fin p.count)
    (z z' : Response p) (hz : Branch p st paths c z)
    (hz' : Branch p st paths (change p c i) z') :
    let s := extend (recover p half (c i) z z')
    R.dot p.width (R.pair p.setup) s = paths.t i ∧
    Source.project p.n st.r.pos s = paths.e i := by
  dsimp only
  rw [extend_recover, dot_sub, project_sub, hz'.2.1, hz.2.1, hz'.2.2.1, hz.2.2.1,
    coeff_change, coeff_change, Sign.cancel half hhalf, Sign.cancel half hhalf]
  exact ⟨rfl,rfl⟩

/-- Deterministic extraction on a chain through every sign coordinate.
The exact branch hypothesis uses the same authenticated paths at all
nodes. The result is a weak opening under the original public payloads. -/
theorem extract_correct (st : Statement q) (paths : Paths p)
    (half : Fin q) (hhalf : half + half = 1)
    (c : Fin (p.count+1) → Challenge p) (z : Fin (p.count+1) → Response p)
    (chain : ∀ i : Fin p.count, c i.succ = change p (c i.castSucc) i)
    (ok : ∀ k, Branch p st paths (c k) (z k)) :
    WeakOpening p st paths (extract p half c z) := by
  refine ⟨(ok 0).1, ?_⟩
  intro i
  have first := ok i.castSucc
  have second := ok i.succ
  rw [chain i] at second
  obtain ⟨ht,he⟩ := recover_correct p st paths half hhalf _ i _ _ first second
  exact ⟨ht, he, ⟨_, Sign.inverse_delta half hhalf _⟩, Sign.delta_norm _,
    recover_bound p half hhalf _ _ _ st.cap first.2.2.2 second.2.2.2⟩

/-! ## The decoded grid of a weak opening -/

private theorem payload_congr (f g : Nat → R q) (h : ∀ i, i < p.count → f i = g i) :
    p.payload f = p.payload g := by
  have raw : p.raw f = p.raw g := by
    apply R.dot_congr
    intro i hi
    have hn : 0 < p.n := Nat.pos_of_ne_zero (fun e => by simp [e] at hi)
    simp only [Params.planes, h (i / p.n) ((Nat.div_lt_iff_lt_mul hn).mpr hi)]
  rw [Params.payload, Params.payload, raw]

namespace Opening

variable {p}

def block (out : Opening p) (i : Nat) : Nat → R q :=
  if hi : i < p.count then extend (out.source ⟨i,hi⟩) else fun _ => 0

private def word (out : Opening p) (k : Nat) : R q :=
  if k % 2 = 0 then R.decode 4 p.n (out.block (k/2))
  else R.decode 4 p.n (fun j => out.block (k/2) (j+p.n))

/-- Low-bit-first grid. The first bit selects a ring coefficient, the
second selects a position, and all higher bits select the block. -/
def table (out : Opening p) (k : Nat) : Fin q :=
  if k % 2 = 0 then (out.word (k/2)).re else (out.word (k/2)).im

private theorem pair_word (out : Opening p) (i : Nat) :
    R.pair out.table i = out.word i := by
  apply R.ext <;> simp [R.pair, table, show 2*i % 2 = 0 by omega,
    show 2*i / 2 = i by omega, show (2*i+1)/2 = i by omega]

private theorem trace_table (out : Opening p) (r : Point q) (i : Nat) :
    bindBit r.pos (bindBit r.pack out.table) i =
      R.trace r.pack (Source.project p.n r.pos (out.block i)) := by
  have swap (w : Nat → Fin q) :
      bindBit r.pos (bindBit r.pack w) i = R.trace r.pack
        (R.scale (1-r.pos) (R.pair w (2*i)) + R.scale r.pos (R.pair w (2*i+1))) := by
    simp only [R.pair, bindBit, R.trace, R.add_re, R.add_im, R.scale, lerp]
    grind only
  rw [swap, pair_word, pair_word]
  simp [word, Source.project, show 2*i % 2 = 0 by omega,
    show 2*i / 2 = i by omega, show (2*i+1)/2 = i by omega]

end Opening

/-- Both compressed payloads authenticate images of the extracted blocks.
No re-encoding of their source digits is needed. -/
theorem weak_payloads (st : Statement q) (paths : Paths p) (out : Opening p)
    (h : WeakOpening p st paths out) :
    p.payload (fun i => R.dot p.width (R.pair p.setup) (out.block i)) = st.cm ∧
    p.payload (fun i => Source.project p.n st.r.pos (out.block i)) = st.op := by
  obtain ⟨_, _, _, ht, he, _⟩ := h.1
  constructor
  · refine Eq.trans (payload_congr p _ _ ?_) ht
    intro i hi
    simpa [Opening.block, extend, hi] using (h.2 ⟨i,hi⟩).1
  · refine Eq.trans (payload_congr p _ _ ?_) he
    intro i hi
    simpa [Opening.block, extend, hi] using (h.2 ⟨i,hi⟩).2.1

/-- The decoded grid evaluates at the public point to the claimed scalar. -/
theorem weak_value (st : Statement q) (paths : Paths p) (out : Opening p)
    (h : WeakOpening p st paths out) : Params.value out.table st.r = st.v := by
  obtain ⟨_, _, hr, _, _, hv⟩ := h.1
  rw [← hv, Params.value, mle, mle, Source.eval]
  apply mle_congr
  intro i hi
  rw [hr] at hi
  rw [Opening.trace_table]
  apply congrArg (R.trace st.r.pack)
  simpa [Opening.block, extend, hi, Params.count] using (h.2 ⟨i,hi⟩).2.1

/-! ## Honest branch construction -/

def statement (f : Nat → Fin q) (r : Point q) (cap : Nat) : Statement q :=
  ⟨p.commit f, p.opening f r, r, Params.value f r, cap⟩

def pathsOf (f : Nat → Fin q) (r : Point q) : Paths p :=
  ⟨fun i => p.inner f i.val, fun i => p.partials f r i.val⟩

def response (f : Nat → Fin q) (c : Challenge p) : Response p :=
  fun j => p.response f (coeff p c) j.val

private theorem magnitude_add (a b : Fin q) : magnitude (a+b) ≤ magnitude a + magnitude b := by
  have e : a+b = a - (-b) := by grind only
  rw [e, ← magnitude_neg b]
  exact magnitude_sub _ _

private theorem small_add {x y : R q} {a b : Nat} (hx : Small a x) (hy : Small b y) :
    Small (a+b) (x+y) :=
  ⟨Nat.le_trans (magnitude_add _ _) (Nat.add_le_add hx.1 hy.1),
   Nat.le_trans (magnitude_add _ _) (Nat.add_le_add hx.2 hy.2)⟩

private theorem small_mul (s : Sign) {x : R q} (hx : Small 2 x) :
    Small 2 (Sign.val q s * x) := by
  have e1 : Sign.val q .one * x = x := by apply R.ext <;> simp [Sign.val] <;> grind only
  have e2 : Sign.val q .negOne * x = ⟨-x.re,-x.im⟩ := by
    apply R.ext <;> simp [Sign.val] <;> grind only
  have e3 : Sign.val q .x * x = ⟨-x.im,x.re⟩ := by
    apply R.ext <;> simp [Sign.val] <;> grind only
  have e4 : Sign.val q .negX * x = ⟨x.im,-x.re⟩ := by
    apply R.ext <;> simp [Sign.val] <;> grind only
  cases s <;> simp only [e1,e2,e3,e4,Small,magnitude_neg] <;>
    first | exact hx | exact And.intro hx.2 hx.1

private theorem small_digit (n i : Nat) (x : Fin q) : magnitude (Gadget.base4 n x i) ≤ 2 := by
  have hm : magnitude (1 : Fin q) ≤ 1 := magnitude_one
  have htwo : magnitude (2 : Fin q) ≤ 2 := by
    rw [show (2 : Fin q) = 1+1 by grind only]
    exact Nat.le_trans (magnitude_add _ _) (Nat.add_le_add hm hm)
  rcases Gadget.base4_mem n x i with h | h | h | h
  · rw [h, magnitude_neg]; exact htwo
  · rw [h, magnitude_neg]; omega
  · rw [h]; exact Nat.zero_le 2
  · rw [h]; omega

private theorem small_block (f : Nat → Fin q) (i j : Nat) : Small 2 (Source.block p.n f i j) := by
  unfold Source.block
  split <;> exact ⟨small_digit _ _ _, small_digit _ _ _⟩

theorem response_bound (f : Nat → Fin q) (c : Challenge p) (j : Fin p.width) :
    Small (2 * p.count) (response p f c j) := by
  suffices ∀ n, n ≤ p.count →
      Small (2*n) (R.dot n (coeff p c) (fun i => Source.block p.n f i j.val)) from
    this p.count (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ n ih =>
    intro hn
    rw [R.dot, Nat.mul_succ]
    apply small_add (ih (by omega))
    have h : n < p.count := hn
    rw [coeff, extend, dite_eq_left h]
    exact small_mul _ (small_block _ _ _ _)

private theorem project_congr (pos : Fin q) (x y : Nat → R q)
    (h : ∀ j, j < p.width → x j = y j) :
    Source.project p.n pos x = Source.project p.n pos y := by
  unfold Params.width at h
  rw [Source.project, Source.project, R.decode_congr 4 p.n (fun i hi => h i (by omega)),
    R.decode_congr 4 p.n (x := fun j => x (j+p.n)) (y := fun j => y (j+p.n))
      (fun i hi => h _ (by omega))]

/-- Every signed-monomial branch of an honest table satisfies the exact
relation when two units of response capacity are reserved per block. -/
theorem honest_branch (f : Nat → Fin q) (r : Point q) (cap : Nat) (c : Challenge p)
    (hq : 2 < q) (hc : p.Covers) (hr : r.blocks.length = p.vars) (hcap : 2*p.count ≤ cap) :
    Branch p (statement p f r cap) (pathsOf p f r) c (response p f c) := by
  have ht : ∀ i, i < p.count → extend (pathsOf p f r).t i = p.inner f i := by
    intro i hi
    simp [extend, pathsOf, hi]
  have he : ∀ i, i < p.count → extend (pathsOf p f r).e i = p.partials f r i := by
    intro i hi
    simp [extend, pathsOf, hi]
  have hz : ∀ j, j < p.width → extend (response p f c) j = p.response f (coeff p c) j := by
    intro j hj
    simp [extend, response, hj]
  refine ⟨⟨hq,hc,hr,payload_congr p _ _ ht,payload_congr p _ _ he,?_⟩, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (p.scalar hc f r)
    apply mle_congr
    intro i hi
    change i < 2 ^ r.blocks.length at hi
    rw [hr] at hi
    exact congrArg (R.trace r.pack) (he i hi)
  · rw [R.dot_congr p.width _ hz, R.dot_congr p.count _ ht, p.consistency]
  · rw [project_congr p _ _ _ hz, R.dot_congr p.count _ he]
    exact (p.carrier f r (coeff p c)).symm
  · intro j
    have hj := response_bound p f c j
    exact ⟨Nat.le_trans hj.1 hcap, Nat.le_trans hj.2 hcap⟩

/-- Extraction on an honest chain returns the original committed digits,
including their order within each block. -/
theorem extract_honest (f : Nat → Fin q) (half : Fin q) (hhalf : half + half = 1)
    (c : Fin (p.count+1) → Challenge p)
    (chain : ∀ i : Fin p.count, c i.succ = change p (c i.castSucc) i)
    (i : Fin p.count) (j : Fin p.width) :
    (extract p half c (fun k => response p f (c k))).source i j = Source.block p.n f i.val j.val := by
  simp only [extract, recover, response, chain, Params.response, changed_sum, Sign.cancel half hhalf]

end Cryptix.CertiAkita.FoldExtract
