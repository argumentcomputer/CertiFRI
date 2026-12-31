import CryptixProofs.CertiAkita.OuterGkr

/-!
# The functional GKR root and the full-table LogUp verifier

At each four-way layer, the two least significant index bits select
the child within its group. An odd depth ends at a binary root.
Only values inside the declared cube affect the functional root.
The verifier separately checks that the supplied array has exactly
the declared size and that the boundary is defined.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp

def root : Nat → (Nat → Node) → Node
  | 0, f => f 0
  | 1, f => parent .two f 0
  | d+2, f => root d (parent .four f)

def leaves (ctx : Context) (groups : Array (List Entry)) : Nat → Node :=
  lookup (groups.map (group ctx.alpha ctx.beta))

theorem root_congr (bits : Nat) (f g : Nat → Node) (h : ∀ i < 2^bits, f i = g i) :
    root bits f = root bits g := by
  induction bits using layerWidths.induct generalizing f g with
  | case1 => exact h 0 (by decide)
  | case2 =>
    change binary (f 0) (f 1) = binary (g 0) (g 1)
    rw [h 0 (by decide), h 1 (by decide)]
  | case3 d ih =>
    rw [root, root]
    apply ih
    intro i hi
    rw [Nat.pow_succ, Nat.pow_succ] at h
    simp only [parent, h _ (show 4*i < 2^d * 2 * 2 by omega),
      h _ (show 4*i+1 < 2^d * 2 * 2 by omega),
      h _ (show 4*i+2 < 2^d * 2 * 2 by omega),
      h _ (show 4*i+3 < 2^d * 2 * 2 by omega)]

private theorem lookup_at {n : Nat} (xs : Vector Node n) (i : Nat) (hi : i < n) :
    lookup xs.toArray i = xs[i] := by
  rw [lookup, Array.getD, dite_eq_left (by simpa using hi : i < xs.toArray.size)]
  rfl

private theorem parent_layer (d : Nat) (xs : Vector Node (2^(d+2))) (i : Nat) (hi : i < 2^d) :
    parent .four (lookup xs.toArray) i = lookup (layer d xs).toArray i := by
  have child_eq (j : Fin 4) :
      xs.get (child d ⟨i,hi⟩ j) = lookup xs.toArray (4*i+j.val) := by
    exact (lookup_at xs _ (child d ⟨i,hi⟩ j).isLt).symm
  rw [lookup_at _ _ hi, layer, Vector.getElem_ofFn]
  simp only [child_eq]
  rfl

/-- The functional computation agrees with the executable tree at every depth. -/
theorem root_build (bits : Nat) (xs : Vector Node (2^bits)) :
    root bits (lookup xs.toArray) = (OuterLogUp.build bits xs).root := by
  induction bits, xs using OuterLogUp.build.induct with
  | case1 xs => exact lookup_at xs 0 (by decide)
  | case2 xs =>
    change binary (lookup xs.toArray 0) (lookup xs.toArray 1) = binary xs[0] xs[1]
    rw [lookup_at xs 0 (by decide), lookup_at xs 1 (by decide)]
  | case3 d xs ih =>
    rw [root, OuterLogUp.build]
    exact (root_congr d _ _ (parent_layer d xs)).trans ih

variable (ctx : Context) (bits : Nat) (groups : Array (List Entry)) (den : Ext)

/-- The same groups determine both sides. In particular, zero denominators
cannot be accepted through the default value of an out-of-range lookup. -/
theorem logup_iff :
    OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true ↔
      groups.size = 2^bits ∧
      boundary? ctx.alpha ctx.beta ctx.publicEntries den = some (root bits (leaves ctx groups)) := by
  by_cases size : groups.size = 2^bits
  · let xs : Vector Node (2^bits) := ⟨groups.map (group ctx.alpha ctx.beta), by simp [size]⟩
    let t := OuterLogUp.build bits xs
    have same : root bits (leaves ctx groups) = t.root := root_build bits xs
    rw [and_iff_right size, same, OuterLogUp.verify, OuterLogUp.prove?, dite_eq_left size]
    change (if t.root.den = 0 then none else some t).any
      (fun tree => checkRoot ctx.alpha ctx.beta ctx.publicEntries den tree.root) = true ↔ _
    by_cases pole : t.root.den = 0
    · rw [ite_eq_left pole]
      refine iff_of_false (by simp) fun h => ?_
      have ok : checkRoot ctx.alpha ctx.beta ctx.publicEntries den t.root = true :=
        decide_eq_true h
      exact ((checkRoot_iff ..).mp ok).2.1 pole
    · rw [ite_eq_right pole, Option.any_some, checkRoot, decide_eq_true_iff]
  · simp [OuterLogUp.verify, OuterLogUp.prove?, size]

theorem reject_size (size : groups.size ≠ 2^bits) :
    OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = false := by
  rw [Bool.eq_false_iff, ne_eq, logup_iff]
  exact fun h => size h.1

theorem reject_boundary (hb : boundary? ctx.alpha ctx.beta ctx.publicEntries den = none) :
    OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = false := by
  rw [Bool.eq_false_iff, ne_eq, logup_iff, hb]
  simp

/-- A pole in the committed table causes rejection even when the public
boundary is defined. This includes all supplied entries of the table. -/
theorem reject_pole (h : ¬Clear ctx.alpha ctx.beta groups.toList.flatten) :
    OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = false := by
  rw [Bool.eq_false_iff]
  exact fun accepted => h ((OuterLogUp.verify_iff ..).mp accepted).2.1

/-- For a well-sized table and a defined public boundary, rejection is
exactly disagreement with the root for those groups and that denominator. -/
theorem reject_iff (node : Node) (size : groups.size = 2^bits)
    (hb : boundary? ctx.alpha ctx.beta ctx.publicEntries den = some node) :
    OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = false ↔
      node ≠ root bits (leaves ctx groups) := by
  rw [Bool.eq_false_iff, ne_eq, logup_iff, and_iff_right size, hb, Option.some.injEq]

end Cryptix.CertiAkita.OuterGkr.V2
