import Cryptix.CertiAkita.OuterV2Generate
import CryptixProofs.CertiAkita.OuterReference

/-!
# The raw indexed GKR prover produces the actual table evaluation

The last emitted layer folds the multilinear child evaluations of the
original leaves. The zero-layer case is the single root itself. Together
with the executable replay theorem this makes the wrapper's extra
checks redundant on every successful raw prover output.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Prover

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

private theorem fold_eval {H : Oracle} {l : Layer} {link : Digest64} {v : Ext}
    {low high : Nonce} {out : State} {fan : Fan} {f : ℕ → Node}
    (h : descendWith H l link v (atChildren fan l.point f) low high = some out) :
    out.node = evaluate out.point f := by
  unfold descendWith at h
  obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases fan with
  | two =>
    cases h
    exact (evaluate_fold l.point x _ _).symm
  | four =>
    obtain ⟨y,_,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    dsimp only [foldQuad, evaluate]
    rw [← evaluate_fold, ← evaluate_fold, ← evaluate_fold]
    apply congrArg (evaluate l.point)
    funext i
    rw [show 2*(2*i) = 4*i by omega, show 2*(2*i+1) = 4*i+2 by omega]

theorem layer_eval {anchor : Digest64} {fan : Fan} {n remain tries : ℕ}
    {s out : State} {table : Array Node} {bytes : ByteArray}
    (h : layer? anchor fan n remain tries s table = some (bytes,out)) :
    out.node = evaluate out.point (lookup table) := by
  obtain ⟨_,_,_,_,_,_,_,descend⟩ := layer_sound h
  exact fold_eval descend

private theorem original_table (bits : ℕ) (xs : Vector Node (2^bits)) (pos : 0 < bits) :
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

private theorem final_layer {anchor : Digest64} {s out : State}
    {levels : Array (Array Node)} {tries bits remain : ℕ}
    {proof : ByteArray} {table : Array Node}
    (emit : emit? anchor s levels tries bits remain = some (proof,out))
    (pos : 0 < bits) (last : levels[(bits-1)/2]? = some table) :
    out.node = evaluate out.point (lookup table) := by
  cases bits with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      change levels[0]? = some table at last
      rw [emit?, emitBy, last] at emit
      simp only [bind, Option.bind_some] at emit
      obtain ⟨⟨packet,next⟩,ok,he⟩ := Option.bind_eq_some_iff.mp emit
      cases he
      exact layer_eval ok
    | succ d =>
      change levels[(d+1)/2]? = some table at last
      rw [emit?, emitBy, last] at emit
      obtain ⟨⟨prior,prev⟩,_,rest⟩ := Option.bind_eq_some_iff.mp emit
      simp only [bind, Option.bind_some] at rest
      obtain ⟨⟨packet,next⟩,ok,he⟩ := Option.bind_eq_some_iff.mp rest
      cases he
      exact layer_eval ok

private theorem emitted_tree {anchor : Digest64} {s out : State}
    {tries bits : ℕ} {xs : Vector Node (2^bits)} {proof : ByteArray}
    (empty : s.point = []) (node : s.node = (build bits xs).root)
    (emit : emit? anchor s (build bits xs).children tries bits 0 = some (proof,out)) :
    out.node = evaluate out.point (lookup xs.toArray) := by
  by_cases hz : bits = 0
  · subst bits
    rw [emit?, emitBy, Option.some.injEq, Prod.mk.injEq] at emit
    obtain ⟨_,rfl⟩ := emit
    rw [empty, node]
    exact (root_build 0 xs).symm
  · have pos := Nat.pos_of_ne_zero hz
    exact final_layer emit pos (original_table bits xs pos)

variable {ctx : Context} {bits tries : ℕ} {groups : Array (List Entry)}
  {proof : ByteArray} {out : State}

/-- The generated claim is the direct leaf evaluation at the actual
point returned by transcript replay. -/
theorem generate_checked (h : generate? ctx bits tries groups = some (proof,out)) :
    V2.replay? ctx bits proof = some out ∧ out.point.length = bits ∧
      out.node = evaluate out.point (lookup (groups.map (group ctx.alpha ctx.beta))) := by
  have run := generate_replay h
  refine ⟨run, V2.replay_length run, ?_⟩
  obtain ⟨depth,t,s,built,start,node,emit⟩ := generate_spec h
  rw [OuterGkr.start?, ite_eq_left depth] at start
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp start
  unfold OuterLogUp.prove? at built
  split at built
  · dsimp only at built
    split at built
    · cases built
    · cases built
      exact emitted_tree rfl node emit
  · cases built

/-- The leading scalar passes the full rational LogUp check for the
same public boundary and all of the supplied groups. -/
theorem generate_logup (h : generate? ctx bits tries groups = some (proof,out)) :
    ∃ den, proof.extract 0 32 = Ext.encode den ∧
      OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true := by
  obtain ⟨depth,t,s,built,start,node,emit⟩ := generate_spec h
  have header := (emit_sound emit).2.1
  rw [node] at header
  rw [OuterGkr.start?, ite_eq_left depth] at start
  obtain ⟨root,hb,rfl⟩ := Option.map_eq_some_iff.mp start
  change root = t.root at node
  subst root
  refine ⟨t.root.den,header,?_⟩
  rw [OuterLogUp.verify, built, Option.any_some, checkRoot, decide_eq_true_iff]
  exact hb

theorem generate_verifyTable (h : generate? ctx bits tries groups = some (proof,out)) :
    verifyTable ctx bits groups proof = true := by
  obtain ⟨depth,_,_,built,_⟩ := generate_spec h
  obtain ⟨run,_,eq⟩ := generate_checked h
  exact (verifyTable_iff ..).mpr
    ⟨depth,(OuterLogUp.prove_correct _ _ _ _ built).1,out,run,eq⟩

/-- The wrapper cannot discard a successful result of the raw prover. -/
theorem self_check_eq (ctx : Context) (bits tries : ℕ) (groups : Array (List Entry)) :
    V2.prove? ctx bits tries groups = generate? ctx bits tries groups := by
  unfold V2.prove? checked?
  cases h : generate? ctx bits tries groups with
  | none => rfl
  | some p =>
    obtain ⟨proof,out⟩ := p
    have ⟨run,_,eval⟩ := generate_checked h
    have check : checkLeaf ctx groups out = true := decide_eq_true eval
    simp only [bind, Option.bind_some, run, check, and_self, ↓reduceIte, pure]

end Cryptix.CertiAkita.OuterGkr.V2.Prover
