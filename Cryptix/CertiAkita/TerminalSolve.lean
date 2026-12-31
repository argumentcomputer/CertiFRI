import Cryptix.CertiAkita.TerminalExtract

/-!
# Straight-line extraction from a full terminal disclosure

At a unit determinant the public image and partial determine both ring
elements of a block. Check the supplied inverse and half, solve the two
linear equations, and validate the recovered coefficients. The canonical
difference sign is `negOne`, whose delta doubles both coefficients.
The other three choices give signed permutations of those coefficients.
-/

namespace Cryptix.CertiAkita.TerminalExtract

open FoldExtract

variable {q : Nat} [NeZero q] (st : Statement q)

/-- Apply the inverse determinant to the two adjugate projections. -/
def solvePair (inv t e : R q) : Response q :=
  (inv * (R.scale st.r.pos t - R.pair st.setup 1 * e),
   inv * (R.pair st.setup 0 * e - R.scale (1-st.r.pos) t))

private def BlockOK (t e : R q) (b : Response q) : Prop :=
  Terminal.image st.setup b.1 b.2 = t ∧
  Terminal.project st.r.pos b.1 b.2 = e ∧
  Small (2 * st.cap) (b.1 + b.1) ∧ Small (2 * st.cap) (b.2 + b.2)

private instance (t e : R q) (b : Response q) : Decidable (BlockOK st t e b) := by
  unfold BlockOK
  infer_instance

/-- Index the two disclosures once and store each solution alongside its check. -/
private def checked (inv : R q) : Vector (Response q × Bool) st.params.count :=
  let ts := st.images.toArray
  let es := st.partials.toArray
  Vector.ofFn fun i =>
    let t := ts[i.val]?.getD 0
    let e := es[i.val]?.getD 0
    let b := solvePair st inv t e
    (b, decide (BlockOK st t e b))

private def assemble (xs : Vector (Response q × Bool) st.params.count) : Opening st :=
  ⟨fun i => xs[i.val].1, fun _ => .negOne⟩

/-- Reject malformed disclosures, incorrect inverse hints and out-of-bound
solutions. The returned opening retains the checked blocks for direct lookup. -/
def solve? (half : Fin q) (inv : R q) : Option (Opening st) :=
  if half + half = 1 ∧ inv * determinant st = ⟨1,0⟩ ∧
      st.images.length = st.params.count ∧ st.partials.length = st.params.count ∧
      Terminal.recover st.r.pack st.r.blocks st.partials = st.v then
    let xs := checked st inv
    if xs.all Prod.snd then some (assemble st xs) else none
  else none

theorem solvePair_correct (inv : R q) (hu : inv * determinant st = ⟨1,0⟩) (b : Response q) :
    solvePair st inv (Terminal.image st.setup b.1 b.2) (Terminal.project st.r.pos b.1 b.2) = b := by
  have cancel (x : R q) : inv * (determinant st * x) = x := by
    rw [← R.mul_assoc, hu]
    apply R.ext <;> simp only [R.mul_re, R.mul_im] <;> grind only
  apply Prod.ext
  · refine Eq.trans (congrArg (inv * ·) ?_) (cancel b.1)
    apply R.ext <;> simp [determinant, Terminal.image, Terminal.project, R.scale] <;> grind only
  · refine Eq.trans (congrArg (inv * ·) ?_) (cancel b.2)
    apply R.ext <;> simp [determinant, Terminal.image, Terminal.project, R.scale] <;> grind only

private theorem mag_neg (x : Fin q) : Terminal.magnitude (-x) = Terminal.magnitude x := by
  unfold Terminal.magnitude
  rw [Fin.val_neg]
  split
  · subst x
    simp
  · omega

/-- All four sign choices impose exactly the same centered coefficient bound. -/
theorem delta_small_iff (cap : Nat) (s : Sign) (x : R q) :
    Small cap (Sign.delta q s * x) ↔ Small cap (x+x) := by
  have rotate : Sign.delta q s * x =
      match s with
      | .one => ⟨-(x.re+x.re), -(x.im+x.im)⟩
      | .negOne => x+x
      | .x => ⟨x.im+x.im, -(x.re+x.re)⟩
      | .negX => ⟨-(x.im+x.im), x.re+x.re⟩ := by
    cases s <;> apply R.ext <;> simp [Sign.delta, Sign.flip, Sign.val] <;> grind only
  rw [rotate]
  cases s <;> simp only [Small, R.add_re, R.add_im, mag_neg] <;> exact and_comm

private theorem all_checked (inv : R q) :
    (checked st inv).all Prod.snd = true ↔
      ∀ i : Fin st.params.count, BlockOK st (st.images[i.val]?.getD 0)
        (st.partials[i.val]?.getD 0) ((assemble st (checked st inv)).source i) := by
  rw [Vector.all_eq_true, Fin.forall_iff]
  simp only [assemble, checked, Vector.getElem_ofFn, List.getElem?_toArray, decide_eq_true_eq]

private theorem weak_blocks (o : Opening st) (h : WeakOpening st o) (i : Fin st.params.count) :
    BlockOK st (st.images[i.val]?.getD 0) (st.partials[i.val]?.getD 0) (o.source i) := by
  have hi : i.val < 2^st.r.blocks.length := i.isLt
  have ⟨_, _, hx, hy⟩ := h.2.2.2 i
  refine ⟨?_, ?_, (delta_small_iff ..).mp hx, (delta_small_iff ..).mp hy⟩
  · rw [← h.1]
    simp [Terminal.images, List.getElem?_range hi, (table_block o i).1, (table_block o i).2]
  · rw [← h.2.1]
    simp [Terminal.partials, List.getElem?_range hi, (table_block o i).1, (table_block o i).2]

private theorem recover_source (inv : R q) (hu : inv * determinant st = ⟨1,0⟩)
    (o : Opening st) (h : WeakOpening st o) :
    (assemble st (checked st inv)).source = o.source := by
  funext i
  have valid := weak_blocks st o h i
  simp only [assemble, checked, Vector.getElem_ofFn, List.getElem?_toArray]
  rw [← valid.1, ← valid.2.1]
  exact solvePair_correct st inv hu _

private theorem rebuild_rows {n : Nat} (xs : List (R q)) (len : xs.length = n)
    (f : Nat → R q) (h : ∀ i : Fin n, f i.val = xs[i.val]?.getD 0) :
    (List.range n).map f = xs := by
  apply List.ext_getElem (by simp [len])
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, h ⟨i, by omega⟩]
  simp [hi]

/-- Every successful result satisfies the full weak opening relation.
No correctness hypothesis on either supplied hint is required. -/
theorem solve_sound (half : Fin q) (inv : R q) {o : Opening st} :
    solve? st half inv = some o → WeakOpening st o := by
  intro h
  unfold solve? at h
  split at h <;> try contradiction
  next gate =>
    dsimp only at h
    split at h <;> try contradiction
    next ok =>
      cases h
      let out := assemble st (checked st inv)
      obtain ⟨hh, _, ht, he, hv⟩ := gate
      have valid := (all_checked st inv).mp ok
      have images : Terminal.images st.setup out.table st.r.blocks.length = st.images := by
        apply rebuild_rows st.images ht
        intro i
        rw [(table_block out i).1, (table_block out i).2]
        exact (valid i).1
      have partials : Terminal.partials out.table st.r.pos st.r.blocks.length = st.partials := by
        apply rebuild_rows st.partials he
        intro i
        rw [(table_block out i).1, (table_block out i).2]
        exact (valid i).2.1
      refine ⟨images, partials, ?_, ?_⟩
      · change mle _ out.table = _
        rw [← Terminal.recover_eq, partials]
        exact hv
      · intro i
        exact ⟨⟨_, Sign.inverse_delta half hh _⟩, Sign.delta_norm _,
          (delta_small_iff ..).mpr (valid i).2.2.1, (delta_small_iff ..).mpr (valid i).2.2.2⟩

/-- On the unit branch, the existence of any weak opening suffices. -/
theorem solve_complete (half : Fin q) (inv : R q) (hh : half + half = 1)
    (hu : inv * determinant st = ⟨1,0⟩) (h : ∃ o, WeakOpening st o) :
    (solve? st half inv).isSome = true := by
  obtain ⟨o, ho⟩ := h
  have ht : st.images.length = st.params.count := by
    rw [← ho.1]
    simp [Terminal.images, Statement.params, Params.count]
  have he : st.partials.length = st.params.count := by
    rw [← ho.2.1]
    simp [Terminal.partials, Statement.params, Params.count]
  have hv : Terminal.recover st.r.pack st.r.blocks st.partials = st.v := by
    rw [← ho.2.1, Terminal.recover_eq]
    exact ho.2.2.1
  have ok : (checked st inv).all Prod.snd = true := by
    rw [all_checked, recover_source st inv hu o ho]
    exact weak_blocks st o ho
  simp only [solve?, hh, hu, ht, he, hv, ok, and_self, ↓reduceIte, Option.isSome_some]

/-- Sign choices may vary between openings, but their source blocks coincide. -/
theorem solve_source_eq (half : Fin q) (inv : R q) (hu : inv * determinant st = ⟨1,0⟩)
    {o candidate : Opening st} (hs : solve? st half inv = some o) (hc : WeakOpening st candidate) :
    o.source = candidate.source :=
  (recover_source st inv hu o (solve_sound st half inv hs)).symm.trans
    (recover_source st inv hu candidate hc)

end Cryptix.CertiAkita.TerminalExtract
