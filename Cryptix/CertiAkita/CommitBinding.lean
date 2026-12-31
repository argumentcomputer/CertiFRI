import Cryptix.CertiAkita.Fp128Correct

/-!
# Binding reduction for the 14-variable public commitment

Compare two evaluations of the executable commitment under one setup.
If distinct inputs have equal commitments, identify the first layer
whose complete output agrees. At this layer the actual bounded digit
arrays of a matrix application differ and their images agree. No bound
on the likelihood of this event is assumed.
-/

namespace Cryptix.CertiAkita.Fp128.CommitBinding

abbrev Setup := Vector F 65536
abbrev Grid := Vector F 16384
abbrev Blocks := Vector (Vector F 512) 8

inductive Stage where
  | a | b | first | last
  deriving Repr, DecidableEq, BEq

/-- All eight A products, kept in the order in which B consumes them. -/
def blocks (s : Setup) (x : Grid) : Blocks := Vector.ofFn (inner s x)

/-- Stack the B products in the bit-plane compression input order. -/
def stack (s : Setup) (u : Blocks) : Vector F 512 :=
  stackSlices (fun i => outer s (u.get i))

def first (s : Setup) (v : Vector F 512) : Vector F 32 :=
  compress (n := 2048) s v (by decide) (by decide) (by decide)

def last (s : Setup) (w : Vector F 32) : Vector F 16 :=
  compress (n := 256) s w (by decide) (by decide) (by decide)

theorem commit_eq (s : Setup) (x : Grid) :
    commit s x = last s (first s (stack s (blocks s x))) := by
  simp only [commit, last, first, stack, stackSlices, blocks, get_ofFn]

variable {n d : Nat}

/-- The radix 2m digit alphabet is the image of [0,2m) translated by -m.
For m = 1 this is precisely the negative binary alphabet. -/
def Bounded (m : Nat) (x : Fin n → Poly q d) : Prop :=
  ∀ j k, ∃ u, u < 2*m ∧ x j k = Fin.ofNat q u - Fin.ofNat q m

/-- Images here use ordinary polynomial arithmetic on the same public
setup prefix as the packed implementation. -/
def Mismatch (s : Setup) (m : Nat) (x y : Fin n → Poly q d) : Prop :=
  x ≠ y ∧ Bounded m x ∧ Bounded m y ∧
    directImage (Poly.read s.get) x = directImage (Poly.read s.get) y

/-- Name the actual matrix operands, including the slice for A and B.
The four views overlap in their shared setup stream. -/
def AtMap (s : Setup) (x y : Grid) : Stage → Prop
  | .a => ∃ i, Mismatch s 512 (innerDigits x i) (innerDigits y i)
  | .b => ∃ i, Mismatch s 4
      (outerDigits ((blocks s x).get i)) (outerDigits ((blocks s y).get i))
  | .first => Mismatch (n := 2048) (d := 32) s 1
      (compressionDigits (stack s (blocks s x)) (by decide))
      (compressionDigits (stack s (blocks s y)) (by decide))
  | .last => Mismatch (n := 256) (d := 16) s 1
      (compressionDigits (first s (stack s (blocks s x))) (by decide))
      (compressionDigits (first s (stack s (blocks s y))) (by decide))

/-- Identify the first complete layer on which the outputs agree.
Identical grids and different commitments both give no result. -/
def select (s : Setup) (x y : Grid) : Option Stage :=
  if x = y then none else
  let ax := blocks s x
  let ay := blocks s y
  if ax = ay then some .a else
  let bx := stack s ax
  let by' := stack s ay
  if bx = by' then some .b else
  let ux := first s bx
  let uy := first s by'
  if ux = uy then some .first else
  if last s ux = last s uy then some .last else none

private theorem different {α : Type} {x y : Fin n → α} (ne : x ≠ y) : ∃ i, x i ≠ y i := by
  apply Classical.byContradiction
  intro h
  exact ne (funext fun i => Classical.byContradiction fun hi => h ⟨i,hi⟩)

theorem inner_injective (x y : Grid) (eq : innerDigits x = innerDigits y) : x = y := by
  apply Vector.ext
  intro j hj
  let i : Fin 8 := ⟨j / 2048, by omega⟩
  let p : Fin 4 := ⟨j / 512 % 4, by omega⟩
  let k : Fin 512 := ⟨j % 512, by omega⟩
  have he := innerDigits_recompose x i p k
  rw [eq, innerDigits_recompose] at he
  have hi : (i.val*4 + p.val)*512 + k.val = j := by dsimp [i,p,k]; omega
  change x.get ⟨j,hj⟩ = y.get ⟨j,hj⟩
  simpa only [hi] using he.symm

theorem outer_injective (x y : Vector F 512) (eq : outerDigits x = outerDigits y) :
    x = y := by
  apply Vector.ext
  intro j hj
  have he := outerDigits_recompose x ⟨j/64,by omega⟩ ⟨j%64,by omega⟩
  rw [eq, outerDigits_recompose] at he
  change x.get ⟨j,hj⟩ = y.get ⟨j,hj⟩
  simpa only [Nat.div_add_mod'] using he.symm

theorem compression_injective {l : Nat} (x y : Vector F l) (live : 0 < l)
    (shape : n*d = 128*l)
    (eq : compressionDigits (n := n) (d := d) x live = compressionDigits y live) :
    x = y := by
  apply Vector.ext
  intro i hi
  have he := compressionDigits_recompose x live shape ⟨i,hi⟩
  rw [eq, compressionDigits_recompose] at he
  exact he.symm

theorem inner_bounded (x : Grid) (i : Fin 8) : Bounded 512 (innerDigits x i) :=
  fun _ _ => Gadget.balanced_mem 512 13 _ _ (by decide)

theorem outer_bounded (x : Vector F 512) : Bounded 4 (outerDigits x) :=
  fun _ _ => Gadget.balanced_mem 4 43 _ _ (by decide)

theorem compression_bounded {l : Nat} (x : Vector F l) (live : 0 < l) :
    Bounded 1 (compressionDigits (n := n) (d := d) x live) := by
  intro i k
  have h : compressionDigits (n := n) (d := d) x live i k = -1 ∨
      compressionDigits (n := n) (d := d) x live i k = 0 := Gadget.binary_mem 128 _ _
  rcases h with h | h
  · exact ⟨0, by decide, h.trans (by decide)⟩
  · exact ⟨1, by decide, h.trans (by decide)⟩

private theorem read_setup (s : Setup) (i : Fin 65536) :
    Poly.read s.get i.val = s.get i := by simp [Poly.read]

theorem at_a (s : Setup) (x y : Grid) (ne : x ≠ y) (eq : blocks s x = blocks s y) :
    AtMap s x y .a := by
  obtain ⟨i,hi⟩ := different (fun h => ne (inner_injective x y h))
  refine ⟨i,hi,inner_bounded x i,inner_bounded y i,?_⟩
  rw [← inner_correct s _ (read_setup s), ← inner_correct s _ (read_setup s)]
  simpa only [blocks, get_ofFn] using congrArg (fun z => z.get i) eq

private theorem stack_get (s : Setup) (v : Blocks) (i : Fin 8) (k : Fin 64) :
    (stack s v).get ⟨i.val*64+k.val, by omega⟩ = (outer s (v.get i)).get k :=
  stackSlices_at (fun j => outer s (v.get j)) i k

theorem at_b (s : Setup) (x y : Grid) (ne : blocks s x ≠ blocks s y)
    (eq : stack s (blocks s x) = stack s (blocks s y)) : AtMap s x y .b := by
  have diff : ∃ i, (blocks s x).get i ≠ (blocks s y).get i := by
    apply different
    intro h
    apply ne
    apply Vector.ext
    intro j hj
    exact congrFun h ⟨j,hj⟩
  obtain ⟨i,hi⟩ := diff
  refine ⟨i,fun e => hi (outer_injective _ _ e),outer_bounded _,outer_bounded _,?_⟩
  rw [← outer_correct s _ (read_setup s), ← outer_correct s _ (read_setup s)]
  apply Vector.ext
  intro k hk
  have e := congrArg (fun z => z.get ⟨i.val*64 + k, by omega⟩) eq
  rw [stack_get s (blocks s x) i ⟨k,hk⟩, stack_get s (blocks s y) i ⟨k,hk⟩] at e
  exact e

private theorem compression_mismatch {l : Nat} (s : Setup) (x y : Vector F l)
    (live : 0 < l) (shape : n*d = 128*l) (cap : n*d ≤ 65536)
    (ne : x ≠ y) (eq : compress s x live shape cap = compress s y live shape cap) :
    Mismatch (n := n) (d := d) s 1 (compressionDigits x live) (compressionDigits y live) := by
  refine ⟨fun h => ne (compression_injective x y live shape h),
    compression_bounded x live,compression_bounded y live,?_⟩
  simpa only [compress_correct s _ (read_setup s)] using eq

theorem at_first (s : Setup) (x y : Grid) (ne : stack s (blocks s x) ≠ stack s (blocks s y))
    (eq : first s (stack s (blocks s x)) = first s (stack s (blocks s y))) :
    AtMap s x y .first :=
  compression_mismatch (n := 2048) (d := 32) s _ _ (by decide) (by decide) (by decide) ne eq

theorem at_last (s : Setup) (x y : Grid)
    (ne : first s (stack s (blocks s x)) ≠ first s (stack s (blocks s y)))
    (eq : commit s x = commit s y) : AtMap s x y .last := by
  rw [commit_eq, commit_eq] at eq
  exact compression_mismatch (n := 256) (d := 16) s _ _ (by decide) (by decide)
    (by decide) ne eq

theorem select_iff (s : Setup) (x y : Grid) :
    (∃ stage, select s x y = some stage) ↔ x ≠ y ∧ commit s x = commit s y := by
  rw [commit_eq, commit_eq]
  dsimp only [select]
  split
  · next h => simp [h]
  · next ne =>
    split
    · next h => simp [ne,h]
    · split
      · next h => simp [ne,h]
      · split
        · next h => simp [ne,h]
        · split
          · next h => simp [ne,h]
          · next h => simp [ne,h]

theorem select_map (s : Setup) (x y : Grid) (stage : Stage) (sel : select s x y = some stage) :
    AtMap s x y stage := by
  have ⟨ne,eq⟩ := (select_iff s x y).mp ⟨stage,sel⟩
  simp only [select, ite_eq_right ne] at sel
  split at sel
  · next h => cases sel; exact at_a s x y ne h
  · next ha =>
    split at sel
    · next h => cases sel; exact at_b s x y ha h
    · next hb =>
      split at sel
      · next h => cases sel; exact at_first s x y hb h
      · next hu =>
        split at sel
        · cases sel; exact at_last s x y hu eq
        · cases sel

theorem commit_maps (s : Setup) (x y : Grid) (ne : x ≠ y) (eq : commit s x = commit s y) :
    ∃ stage, select s x y = some stage ∧ AtMap s x y stage := by
  obtain ⟨stage,h⟩ := (select_iff s x y).mpr ⟨ne,eq⟩
  exact ⟨stage,h,select_map s x y stage h⟩

end Cryptix.CertiAkita.Fp128.CommitBinding
