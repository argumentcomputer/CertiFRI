import Cryptix.CertiAkita.FoldExtract

/-!
# Recovering a disclosed root opening from pairs of checked responses

Each coordinate may use a different pair of slots. The two challenges
must agree everywhere except for a sign flip at that coordinate. Search
only the supplied slots in order, retaining the first matching pair per
coordinate. The caller checks the responses against common paths.
-/

namespace Cryptix.CertiAkita.RootBatch

open FoldExtract

variable {q : Nat} (p : Params q) {k : Nat}

def Covered (cs : Fin k → Challenge p) : Prop :=
  ∀ i : Fin p.count, ∃ a b : Fin k, cs b = change p (cs a) i

/-- Compute each challenge coordinate once before scanning for matching slots. -/
private def cache (cs : Fin k → Challenge p) : Vector (Vector Sign p.count) k :=
  Vector.ofFn fun a => Vector.ofFn (cs a)

private def lookup (rows : Vector (Vector Sign p.count) k) (a : Fin k) (i : Fin p.count) :=
  rows[a.val][i.val]

private theorem cache_eq (cs : Fin k → Challenge p) : lookup p (cache p cs) = cs := by
  funext a i
  simp [lookup, cache]

/-- Nested short-circuit scans share their index lists. Test the changed
coordinate first so a mismatch can skip comparison of the entire row. -/
private def findPair? (slots : List (Fin k)) (coords : List (Fin p.count))
    (cs : Fin k → Challenge p) (i : Fin p.count) : Option (Fin k × Fin k) :=
  slots.findSome? fun a =>
    (slots.find? fun b =>
      decide (cs b i = (cs a i).flip) &&
      coords.all (fun j => decide (cs b j = change p (cs a) i j))).map (fun b => (a,b))

private def pairs (cs : Fin k → Challenge p) : Vector (Option (Fin k × Fin k)) p.count :=
  let slots := List.finRange k
  let coords := List.finRange p.count
  let rows := cache p cs
  Vector.ofFn (findPair? p slots coords (lookup p rows))

private theorem pair_iff (cs : Fin k → Challenge p) (i : Fin p.count) :
    (pairs p cs)[i.val].isSome = true ↔ ∃ a b : Fin k, cs b = change p (cs a) i := by
  simp only [pairs, cache_eq, Vector.getElem_ofFn, findPair?, List.isSome_findSome?,
    List.any_eq_true, List.mem_finRange, true_and, Option.isSome_map, List.find?_isSome,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, forall_const]
  constructor
  · rintro ⟨a,b,_,h⟩
    exact ⟨a,b,funext h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,by rw [h, change_same],congrFun h⟩

private theorem pair_correct (cs : Fin k → Challenge p) (i : Fin p.count)
    {ab : Fin k × Fin k} (h : (pairs p cs)[i.val] = some ab) :
    cs ab.2 = change p (cs ab.1) i := by
  simp only [pairs, cache_eq, Vector.getElem_ofFn, findPair?] at h
  obtain ⟨_,a,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp found
  have checked := List.find?_some hb
  have all := (Bool.and_eq_true_iff.mp checked).2
  exact funext fun j => of_decide_eq_true (List.all_eq_true.mp all j (List.mem_finRange j))

variable [NeZero q]

private def assemble (half : Fin q) (cs : Fin k → Challenge p) (zs : Fin k → Response p)
    (ab : Fin p.count → Fin k × Fin k) : FoldExtract.Opening p :=
  let blocks := Vector.ofFn fun i : Fin p.count =>
    let (a,b) := ab i
    let s := cs a i
    (s, recover p half s (zs a) (zs b))
  ⟨fun i => blocks[i.val].2, fun i => blocks[i.val].1⟩

/-- Only coverage is tested here. Soundness additionally requires checked
branches and a valid half. No default slot or common anchor is needed. -/
def recover? (half : Fin q) (cs : Fin k → Challenge p) (zs : Fin k → Response p) :
    Option (FoldExtract.Opening p) :=
  let selected := pairs p cs
  if h : selected.all Option.isSome = true then
    some (assemble p half cs zs fun i => selected[i.val].get (Vector.all_eq_true.mp h i.val i.isLt))
  else none

theorem recover_isSome (half : Fin q) (cs : Fin k → Challenge p) (zs : Fin k → Response p) :
    (recover? p half cs zs).isSome = true ↔ Covered p cs := by
  have all : (pairs p cs).all Option.isSome = true ↔ Covered p cs := by
    rw [Vector.all_eq_true, Covered, Fin.forall_iff]
    exact forall_congr' fun i => forall_congr' fun hi => pair_iff p cs ⟨i,hi⟩
  unfold recover?
  dsimp only
  split
  · next h => exact iff_of_true rfl (all.mp h)
  · next h => exact iff_of_false (by simp) (fun hc => h (all.mpr hc))

private theorem selected (half : Fin q) (cs : Fin k → Challenge p) (zs : Fin k → Response p)
    {out : FoldExtract.Opening p} (h : recover? p half cs zs = some out) (i : Fin p.count) :
    ∃ a b : Fin k, cs b = change p (cs a) i ∧ out.signs i = cs a i ∧
      out.source i = recover p half (cs a i) (zs a) (zs b) := by
  unfold recover? at h
  dsimp only at h
  split at h <;> try contradiction
  next all =>
    cases h
    have hi := Vector.all_eq_true.mp all i.val i.isLt
    have e := pair_correct p cs i (Option.some_get hi).symm
    exact ⟨_, _, e, by simp [assemble], by simp [assemble]⟩

/-- All recovered blocks authenticate to the same paths and obey the
scaled bounds inherited from their own two accepted responses. -/
theorem recover_sound (st : Statement q) (paths : Paths p) (half : Fin q)
    (cs : Fin k → Challenge p) (zs : Fin k → Response p) (hh : half+half = 1)
    (good : ∀ i, Branch p st paths (cs i) (zs i))
    {out : FoldExtract.Opening p} (h : recover? p half cs zs = some out) :
    WeakOpening p st paths out := by
  obtain ⟨a,_,_⟩ := selected p half cs zs h ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩
  refine ⟨(good a).1, ?_⟩
  intro i
  obtain ⟨u,v,pair,sgn,src⟩ := selected p half cs zs h i
  have first := good u
  have second := good v
  rw [pair] at second
  rw [src, sgn]
  obtain ⟨ht,he⟩ := recover_correct p st paths half hh _ i _ _ first second
  exact ⟨ht, he, ⟨_, Sign.inverse_delta half hh _⟩, Sign.delta_norm _,
    recover_bound p half hh _ _ _ st.cap first.2.2.2 second.2.2.2⟩

private theorem honest_change (f : Nat → Fin q) (c : Challenge p)
    (i : Fin p.count) (j : Fin p.width) :
    response p f (change p c i) j - response p f c j =
      Sign.delta q (c i) * Source.block p.n f i.val j.val := by
  let g := fun a : Fin p.count => Source.block p.n f a.val j.val
  have eq (d : Challenge p) : response p f d j = R.dot p.count (coeff p d) (extend g) := by
    apply R.dot_congr
    intro a ha
    simp [extend, ha, g]
  rw [eq, eq, coeff_change]

/-- The source on honest responses is the original table of source digits. -/
theorem recover_honest (f : Nat → Fin q) (half : Fin q) (cs : Fin k → Challenge p)
    (hh : half+half = 1) {out : FoldExtract.Opening p}
    (h : recover? p half cs (fun a => response p f (cs a)) = some out)
    (i : Fin p.count) (j : Fin p.width) : out.source i j = Source.block p.n f i.val j.val := by
  obtain ⟨a,b,pair,_,src⟩ := selected p half cs _ h i
  rw [src, recover, pair, honest_change, Sign.cancel half hh]

end Cryptix.CertiAkita.RootBatch
