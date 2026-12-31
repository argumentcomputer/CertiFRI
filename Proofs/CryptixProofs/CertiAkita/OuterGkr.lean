import Cryptix.CertiAkita.OuterGkrProver
import CryptixProofs.CertiAkita.OuterDense
import CryptixProofs.CertiAkita.OuterLogUp

/-!
# Algebra of the transparent outer GKR layers

The equality kernel and each child column are affine in every coordinate.
Fractional addition has degree two or four, so each honest univariate
sum has degree at most three or five. Folding the transmitted children
at the new low bits evaluates their full multilinear table.
-/

namespace Cryptix.CertiAkita.OuterGkr

open Fp128 OuterLogUp Polynomial

private theorem commute (x y : Ext) (a b c d : Node) :
    foldPair y (foldPair x a b) (foldPair x c d) =
      foldPair x (foldPair y a c) (foldPair y b d) := by
  unfold foldPair
  dsimp only
  congr 1 <;> ring

theorem evaluate_fold (u : List Ext) (x : Ext) (f g : ℕ → Node) :
    evaluate u (fun i => foldPair x (f i) (g i)) =
      foldPair x (evaluate u f) (evaluate u g) := by
  induction u generalizing f g with
  | nil => rfl
  | cons y u ih =>
    simp only [evaluate]
    rw [← ih]
    apply congrArg (evaluate u)
    funext i
    exact commute _ _ _ _ _ _

@[simp] theorem fold_zero (x y : Node) : foldPair 0 x y = x := by simp [foldPair]
@[simp] theorem fold_one (x y : Node) : foldPair 1 x y = y := by simp [foldPair]

private theorem affine (pre post : List Ext) (f : ℕ → Node) (r : Ext) :
    evaluate (pre ++ r :: post) f =
      foldPair r (evaluate (pre ++ 0 :: post) f) (evaluate (pre ++ 1 :: post) f) := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append, evaluate, fold_zero, fold_one]
    exact evaluate_fold _ _ _ _
  | cons a pre ih =>
    simp only [List.cons_append, evaluate]
    exact ih _

/-- The full table uses adjacent children in the first coordinate.
For a quad, the second new bit interpolates the two resulting pairs. -/
theorem descend_eval (out : OuterRound.Result) (f : ℕ → Node) (fan : Fan) (next : State)
    (h : descend? out (atChildren fan out.point f) = some next) :
    next.node = evaluate next.point f := by
  cases fan with
  | two =>
    obtain ⟨x,_,rfl⟩ := (descend_two_iff ..).mp h
    exact (evaluate_fold out.point x _ _).symm
  | four =>
    obtain ⟨x,y,_,_,rfl⟩ := (descend_four_iff ..).mp h
    dsimp only [foldQuad, evaluate]
    rw [← evaluate_fold, ← evaluate_fold, ← evaluate_fold]
    apply congrArg (evaluate out.point)
    funext i
    rw [show 2*(2*i) = 4*i by omega, show 2*(2*i+1) = 4*i+2 by omega]

theorem proveLayer_eval {fan : Fan} {n tries : ℕ} {s : State} {table : Array Node}
    {packet : ByteArray} {next : State}
    (h : proveLayer? fan n tries s table = some (packet,next)) :
    next.node = evaluate next.point (lookup table) := by
  obtain ⟨_,_,out,_,hd⟩ := proveLayer_sound h
  exact descend_eval out _ _ _ hd

private theorem last_table (bits : ℕ) (xs : Vector Node (2^bits)) (pos : 0 < bits) :
    (build bits xs).children[(bits-1)/2]? = some xs.toArray := by
  cases bits with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rfl
    | succ d =>
      have len := congrArg List.length (build_widths d (layer d xs))
      rw [List.length_map, Array.length_toList, layerCount] at len
      rw [build]
      dsimp only
      change ((build d (layer d xs)).children.push xs.toArray)[(d+1)/2]? = _
      rw [← len, Array.getElem?_push_size]

private theorem last_eval {s : State} {levels : Array (Array Node)} {tries bits : ℕ}
    {bytes : ByteArray} {out : State} {table : Array Node}
    (h : emit? s levels tries bits = some (bytes,out)) (pos : 0 < bits)
    (last : levels[(bits-1)/2]? = some table) :
    out.node = evaluate out.point (lookup table) := by
  cases bits with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      change levels[0]? = some table at last
      rw [emit?, last] at h
      simp only [bind, Option.bind_some] at h
      obtain ⟨⟨packet,next⟩,ok,he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact proveLayer_eval ok
    | succ d =>
      change levels[(d+1)/2]? = some table at last
      rw [emit?, last] at h
      obtain ⟨⟨prior,prev⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [bind, Option.bind_some] at h
      obtain ⟨⟨packet,next⟩,ok,he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact proveLayer_eval ok

private theorem final_eval {bits tries : ℕ} {xs : Vector Node (2^bits)}
    {s out : State} {proof : ByteArray} (empty : s.point = [])
    (root : s.node = (build bits xs).root)
    (emit : emit? s (build bits xs).children tries bits = some (proof,out)) :
    out.node = evaluate out.point (lookup xs.toArray) := by
  by_cases hz : bits = 0
  · subst bits
    rw [emit?, Option.some.injEq, Prod.mk.injEq] at emit
    obtain ⟨_,rfl⟩ := emit
    have h : 0 < xs.toArray.size := by simp
    rw [empty, evaluate, lookup, Array.getD, dite_eq_left h, root, build]
    rfl
  · have pos := Nat.pos_of_ne_zero hz
    exact last_eval emit pos (last_table bits xs pos)

/-- An emitted proof replays to the exact multilinear evaluation of
the supplied leaf table. Its leading denominator passes the full-table
LogUp check. No such table is assumed to accompany an arbitrary proof. -/
theorem prove_correct {ctx : Context} {bits tries : ℕ} {groups : Array (List Entry)}
    {proof : ByteArray} {out : State}
    (h : OuterGkr.prove? ctx bits tries groups = some (proof,out)) :
    replay? ctx bits proof = some out ∧ out.point.length = bits ∧
    out.node = evaluate out.point (lookup (groups.map (group ctx.alpha ctx.beta))) ∧
    ∃ den, proof.extract 0 32 = Ext.encode den ∧
      OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true := by
  have replay := prove_replay h
  refine ⟨replay, replay_length replay, ?_⟩
  unfold OuterGkr.prove? at h
  split at h
  · next depth =>
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hr =>
      have header := (emit_sound h).2.1
      rw [start?, ite_eq_left depth] at hs
      obtain ⟨node,hb,rfl⟩ := Option.map_eq_some_iff.mp hs
      change node = t.root at hr
      subst node
      refine ⟨?_, t.root.den, header, ?_⟩
      · unfold OuterLogUp.prove? at ht
        split at ht
        · dsimp only at ht
          split at ht
          · cases ht
          · cases ht
            exact final_eval (empty := rfl) (root := rfl) h
        · cases ht
      · rw [OuterLogUp.verify, ht, Option.any_some, checkRoot, decide_eq_true_iff]
        exact hb
    · cases h
  · cases h

/-! ## Sum of the honest layer over the Boolean cube -/

private def rowChildren (fan : Fan) (u : List Ext) (rows : ℕ → ℕ → Node) : Children :=
  let col := fun j => evaluate u (fun i => rows i j)
  match fan with
  | .two => .two (col 0) (col 1)
  | .four => .four (col 0) (col 1) (col 2) (col 3)

private def rowParent (fan : Fan) (row : ℕ → Node) : Node :=
  match fan with
  | .two => binary (row 0) (row 1)
  | .four => quad (row 0) (row 1) (row 2) (row 3)

private def rowFunction (fan : Fan) (r : List Ext) (lam : Ext) (rows : ℕ → ℕ → Node)
    (u : List Ext) : Ext :=
  equality r u * (rowChildren fan u rows).gate lam

private theorem cube_head (x c : Ext) (f g : List Ext → Ext)
    (h : ∀ u, f (x :: u) = c * g u) (n : ℕ) (pre : List Ext) :
    OuterRound.cube f n (x :: pre) = c * OuterRound.cube g n pre := by
  induction n generalizing pre with
  | zero => exact h pre
  | succ n ih => simp only [OuterRound.cube, List.cons_append, ih, mul_add]

private theorem row_sum (fan : Fan) (r : List Ext) (lam : Ext) (rows : ℕ → ℕ → Node) :
    OuterRound.cube (rowFunction fan r lam rows) r.length [] =
      mix lam (evaluate r (fun i => rowParent fan (rows i))) := by
  induction r generalizing rows with
  | nil =>
    cases fan <;> simp [OuterRound.cube, rowFunction, equality, rowChildren, Children.gate,
      evaluate, rowParent, gate2, gate4]
  | cons t ts ih =>
    let f := rowFunction fan (t :: ts) lam rows
    have low (u : List Ext) : f (0 :: u) =
        (1-t) * rowFunction fan ts lam (fun i => rows (2*i)) u := by
      cases fan <;> simp [f, rowFunction, equality, rowChildren, evaluate, mul_assoc]
    have high (u : List Ext) : f (1 :: u) =
        t * rowFunction fan ts lam (fun i => rows (2*i+1)) u := by
      cases fan <;> simp [f, rowFunction, equality, rowChildren, evaluate, mul_assoc]
    rw [List.length_cons, OuterRound.cube, List.nil_append, List.nil_append,
      cube_head _ _ _ _ low, cube_head _ _ _ _ high, ih, ih, evaluate, evaluate_fold]
    simp only [mix, foldPair]
    ring

/-- The parent table is obtained by actual pointwise gate evaluation
on adjacent children, before any interpolation. -/
def parent (fan : Fan) (f : ℕ → Node) (i : ℕ) : Node :=
  match fan with
  | .two => binary (f (2*i)) (f (2*i+1))
  | .four => quad (f (4*i)) (f (4*i+1)) (f (4*i+2)) (f (4*i+3))

/-- The initial sum-check target is the honest sum of the weighted
child gates when the incoming node equals the parent interpolation. -/
theorem summand_sum (fan : Fan) (r : List Ext) (lam : Ext) (f : ℕ → Node) :
    OuterRound.cube (summand fan r lam f) r.length [] =
      mix lam (evaluate r (parent fan f)) := by
  cases fan with
  | two => exact row_sum .two r lam (fun i j => f (2*i+j))
  | four => exact row_sum .four r lam (fun i j => f (4*i+j))

/-! ## Univariate degree of one round -/

/-- The function admits a univariate polynomial of degree at most `d`. -/
def D (d : ℕ) (f : Ext → Ext) : Prop :=
  ∃ p : Polynomial Ext, p.natDegree ≤ d ∧ ∀ x, p.eval x = f x

namespace D

variable {d e : ℕ} {f g : Ext → Ext}

theorem const (c : Ext) : D d (fun _ => c) :=
  ⟨C c, by simp, fun _ => eval_C⟩

theorem add (hf : D d f) (hg : D d g) : D d (fun x => f x + g x) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q, (natDegree_add_le ..).trans (max_le hp hq),
    fun x => by rw [eval_add, ep, eq]⟩

theorem mul (hf : D d f) (hg : D e g) : D (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun x => by rw [eval_mul, ep, eq]⟩

theorem left (c : Ext) (hf : D d f) : D d (fun x => c * f x) := by
  simpa only [zero_add] using (const (d := 0) c).mul hf

theorem right (hf : D d f) (c : Ext) : D d (fun x => f x * c) :=
  hf.mul (const (d := 0) c)

theorem blend (a b : Ext) : D 1 (fun x => (1-x)*a + x*b) := by
  refine ⟨C a + X * C (b-a), ?_, ?_⟩
  · exact (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans
      (by simp)))
  · intro x
    rw [eval_add, eval_C, eval_mul, eval_X, eval_C]
    ring

end D

theorem eq_degree (r pre post : List Ext) :
    D 1 (fun x => equality r (pre ++ x :: post)) := by
  induction pre generalizing r with
  | nil =>
    cases r with
    | nil => exact D.const 0
    | cons u us =>
      simp only [List.nil_append, equality]
      have h := (D.blend (1-u) u).right (equality us post)
      simpa only [mul_comm (1-u), mul_comm u] using h
  | cons t pre ih =>
    cases r with
    | nil => exact D.const 0
    | cons u us => exact D.left _ (ih us)

private def ND (d : ℕ) (f : Ext → Node) :=
  D d (fun r => (f r).num) ∧ D d (fun r => (f r).den)

private theorem eval_degree (pre post : List Ext) (f : ℕ → Node) :
    ND 1 (fun r => evaluate (pre ++ r :: post) f) := by
  rw [funext (affine pre post f)]
  exact ⟨D.blend _ _, D.blend _ _⟩

private theorem ND.binary {d e : ℕ} {f g : Ext → Node} (hf : ND d f) (hg : ND e g) :
    ND (d+e) (fun x => OuterLogUp.binary (f x) (g x)) := by
  have h : D (d+e) (fun x => (g x).num * (f x).den) := by
    rw [Nat.add_comm]
    exact hg.1.mul hf.2
  exact ⟨(hf.1.mul hg.2).add h, hf.2.mul hg.2⟩

private theorem ND.mix {d : ℕ} {f : Ext → Node} (hf : ND d f) (lam : Ext) :
    D d (fun x => OuterLogUp.mix lam (f x)) :=
  hf.1.add (D.left lam hf.2)

private theorem summand_degree (fan : Fan) (r pre post : List Ext) (lam : Ext)
    (f : ℕ → Node) : D fan.stage.degree (fun x => summand fan r lam f (pre ++ x :: post)) := by
  have he := eq_degree r pre post
  let lane := fun n k => eval_degree pre post (fun i => f (n*i+k))
  cases fan with
  | two => exact he.mul (((lane 2 0).binary (lane 2 1)).mix lam)
  | four =>
    exact he.mul ((((lane 4 0).binary (lane 4 1)).binary
      ((lane 4 2).binary (lane 4 3))).mix lam)

private theorem partial_degree (fan : Fan) (r pre post : List Ext) (lam : Ext)
    (f : ℕ → Node) (j : ℕ) :
    D fan.stage.degree (fun x => OuterRound.cube (summand fan r lam f) j (pre ++ x :: post)) := by
  induction j generalizing post with
  | zero => exact summand_degree _ _ _ _ _ _
  | succ j ih =>
    simp only [OuterRound.cube, List.append_assoc, List.cons_append]
    exact (ih (post ++ [0])).add (ih (post ++ [1]))

/-- The actual dense prover's summand satisfies the degree hypothesis
of the outer chain at every partial point and in every round. -/
theorem lowDegree (fan : Fan) (r : List Ext) (lam : Ext) (f : ℕ → Node) :
    OuterRound.LowDegree fan.stage r.length (summand fan r lam f) := by
  intro xs j _
  exact partial_degree fan r xs [] lam f j

/-- Replaying an honest layer's interpolation message advances the
partial sum for every challenge. -/
theorem advance (fan : Fan) (r : List Ext) (lam : Ext) (f : ℕ → Node)
    (past : List Ext) (j : ℕ) (h : past.length + (j+1) = r.length) (x : Ext) :
    let g := summand fan r lam f
    let current := OuterRound.cube g (j+1) past
    (OuterRound.denseMessage fan.stage r.length g past current).next current x =
      OuterRound.cube g j (past ++ [x]) :=
  OuterRound.denseMessage_next fan.stage r.length _ past j h (lowDegree fan r lam f) x

/-- The optimized callback has the same honest polynomial recurrence. -/
theorem fast_advance (fan : Fan) (r : List Ext) (lam : Ext) (f : ℕ → Node)
    (past : List Ext) (j : ℕ) (h : past.length + (j+1) = r.length) (x : Ext) :
    let g := summand fan r lam f
    let current := OuterRound.cube g (j+1) past
    (fastMessage fan r.length r lam f past current).next current x =
      OuterRound.cube g j (past ++ [x]) := by
  rw [fastMessage_eq]
  exact advance fan r lam f past j h x

/-! ## Child-column lookups by the optimized evaluator -/

namespace Cost

/-- High bits select the base index of the remaining subtree before
any arithmetic on children. The suffix here is given high bit first. -/
theorem skip_suffix (suffix : List Bool) (u : List Ext) (f : ℕ → Node) (i : ℕ) :
    subtree (suffix.map (fun b => if b then (1 : Ext) else 0) ++ u) f i =
      subtree u f (suffix.foldl (fun j b => 2*j + b.toNat) i) := by
  induction suffix generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [subtree, ih]

/-- Count calls to the column function in `subtree`, with the same
zero and one branches as the executable evaluator. -/
def reads : List Ext → ℕ
  | [] => 1
  | x :: xs => if x = 0 then reads xs else if x = 1 then reads xs else 2 * reads xs

/-- Add the column reads over the Boolean suffixes visited by `cube`. -/
def cubeReads : ℕ → List Ext → ℕ
  | 0, xs => reads xs.reverse
  | j+1, xs => cubeReads j (xs ++ [0]) + cubeReads j (xs ++ [1])

theorem reads_le (xs : List Ext) : reads xs ≤ 2^xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [reads, List.length_cons, pow_succ']
    split <;> [skip; split] <;> omega

theorem cubeReads_eq (j : ℕ) (xs : List Ext) :
    cubeReads j xs = 2^j * reads xs.reverse := by
  induction j generalizing xs with
  | zero => simp [cubeReads]
  | succ j ih =>
    rw [cubeReads, ih, ih, pow_succ', mul_assoc, two_mul]
    simp [reads]

/-- One interpolation node per round on one child column costs at
most n times the column width in leaf lookups. The number of nodes
and columns is bounded by constants for both supported gate arities.
This counts lookups only, excluding nonce search and hashing. -/
theorem layer_reads (n : ℕ) (past : Fin n → List Ext)
    (lengths : ∀ i, (past i).length = i.val) (sample : Fin n → Ext) :
    (∑ i : Fin n, cubeReads (n-i.val-1) (past i ++ [sample i])) ≤ n * 2^n := by
  refine (Finset.sum_le_sum (g := fun _ => 2^n) ?_).trans_eq (by simp)
  intro i _
  rw [cubeReads_eq]
  refine (Nat.mul_le_mul_left _ (reads_le _)).trans_eq ?_
  rw [← pow_add, List.length_reverse, List.length_append, lengths, List.length_singleton,
    show n-i.val-1+(i.val+1) = n by omega]

end Cost

end Cryptix.CertiAkita.OuterGkr
