import Cryptix.CertiAkita.RootProver
import CryptixProofs.CertiAkita.TerminalInverse

/-!
# Honest generation of a public root certificate

Start with bytes emitted by the ordinary prover. The successful terminal
solve checks the inverse determinant and the inverse of two. These checks
identify every solved coefficient with the original fold witness, so the
canonical path and response checks follow from the honest source.
-/

namespace Cryptix.CertiAkita.RootBatch

variable {q : ℕ} [NeZero q]

section Terminal

open TerminalExtract

variable (t : Statement q) {out : TerminalExtract.Opening t}

private theorem solver_guards (solved : autoSolve? t = some out) :
    half q + half q = 1 ∧ inverse (determinant t) * determinant t = ⟨1,0⟩ := by
  unfold autoSolve? solve? at solved
  split at solved
  · next gate => exact ⟨gate.1, gate.2.1⟩
  · contradiction

/-- Solve the same two equations on the two tables. The supplied table
need not carry a separate bound certificate. -/
private theorem same_block (solved : autoSolve? t = some out) (w : ℕ → Fin q)
    (ht : Terminal.images t.setup w t.r.blocks.length = t.images)
    (he : Terminal.partials w t.r.pos t.r.blocks.length = t.partials)
    (i : Fin t.params.count) :
    out.source i = (R.pair w (2*i.val), R.pair w (2*i.val+1)) := by
  have weak := autoSolve_sound t solved
  have hi : i.val < 2^t.r.blocks.length := i.isLt
  have images := congrArg (fun xs => xs[i.val]?) (weak.1.trans ht.symm)
  have partials := congrArg (fun xs => xs[i.val]?) (weak.2.1.trans he.symm)
  simp only [Terminal.images, Terminal.partials, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.some.injEq, (table_block out i).1, (table_block out i).2]
    at images partials
  have hu := (solver_guards t solved).2
  rw [← solvePair_correct t _ hu (out.source i), images, partials]
  exact solvePair_correct t _ hu (R.pair w (2*i.val), R.pair w (2*i.val+1))

/-- The solver recovers the entire two-position, two-coefficient table
on its live cube, using only equality of the images and partials. -/
theorem solved_table (solved : autoSolve? t = some out) (w : ℕ → Fin q)
    (ht : Terminal.images t.setup w t.r.blocks.length = t.images)
    (he : Terminal.partials w t.r.pos t.r.blocks.length = t.partials)
    (j : ℕ) (hj : j < 2^(t.r.blocks.length + 2)) : out.table j = w j := by
  rw [Nat.pow_succ, Nat.pow_succ] at hj
  change j < t.params.count * 2 * 2 at hj
  let k := j / 2
  let i : Fin t.params.count := ⟨k/2, by unfold k; omega⟩
  have block := table_block out i
  rw [same_block t solved w ht he i] at block
  have pair : R.pair out.table k = R.pair w k := by
    rcases show k = 2*i.val ∨ k = 2*i.val+1 by dsimp [i]; omega with h | h
    · rw [h]; exact block.1
    · rw [h]; exact block.2
  rcases show j = 2*k ∨ j = 2*k+1 by unfold k; omega with h | h
  · rw [h]; exact congrArg R.re pair
  · rw [h]; exact congrArg R.im pair

end Terminal

variable {σ : Type} (p : Params q) (o : Oracle q σ) (f : ℕ → Fin q) (r : Point q)

/-- The terminal nonce can change the last response, while the table,
image list, partials and terminal point are fixed by the original drive. -/
private theorem honest_fields (a : Opening q) (opened : p.open? o f r = some a) :
    let t := (Params.replay o (p.commit f) r (Params.value f r) a.proof).1.finalPoint
    let w := p.witness f r (o.start (p.commit f) r (Params.value f r) (p.opening f r)).1
    p.Covers ∧ r.blocks.length = p.vars ∧ t.blocks.length = p.tail ∧
      a.proof.opening = p.opening f r ∧ a.proof.images = Terminal.images p.setup w p.tail ∧
      a.proof.terminal.partials = Terminal.partials w t.pos p.tail := by
  intro t w
  have fit := ((p.open_success_iff o f r).mp (by rw [opened]; rfl)).1
  have msg : ∃ tc, a.proof = p.prove f r { (p.drive o f r).1 with terminal := tc } := by
    unfold Params.open? at opened
    split at opened <;> try contradiction
    dsimp only at opened
    split at opened <;> try contradiction
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp opened
    exact ⟨(p.trial o f r (p.drive o f r) k).terminal, rfl⟩
  obtain ⟨tc, hm⟩ := msg
  have point : t = (p.drive o f r).1.finalPoint := by
    unfold t
    rw [hm, p.replay_prove]
  rw [point, hm]
  exact ⟨fit.1, fit.2.1, fit.2.2.2.2.2, rfl, rfl, rfl⟩

private theorem honest_admissible (cap : ℕ) (a : Opening q) (c : FoldExtract.Challenge p)
    (hq : 2 < q) (hc : p.Covers) (hr : r.blocks.length = p.vars)
    (op : a.proof.opening = p.opening f r)
    (signed : (o.start (p.commit f) r (Params.value f r) (p.opening f r)).1 =
      FoldExtract.coeff p c)
    (hh : half q + half q = 1) (width : p.count ≤ 256) (hcap : 2*p.count ≤ cap) :
    admissible p (p.commit f) r (Params.value f r) cap o a (FoldRows.honest p f r c) := by
  refine ⟨width, hh, FoldRows.honest_canonical p f r c hc, ?_⟩
  rw [FoldRows.honest_paths p f r c hc, FoldRows.honest_response p f r c hc,
    statement, op, signed]
  exact FoldExtract.honest_branch p f r cap c hq hc hr hcap

/-- Preparation recovers the actual honest fold table, and therefore
the same paths used by the source, from the canonical opening bytes.
The half and determinant checks are consequences of solver success. -/
theorem prepare_honest (cap : ℕ) (bytes : ByteArray) (c : FoldExtract.Challenge p)
    (opened : Wire.openBytes? p o f r = some bytes) (hq : 2 < q)
    (signed : (o.start (p.commit f) r (Params.value f r) (p.opening f r)).1 =
      FoldExtract.coeff p c)
    (width : p.count ≤ 256) (hcap : 2*p.count ≤ cap)
    (solved : TerminalBatch.verifySolved p o (p.commit f) r (Params.value f r) bytes = true) :
    ∃ a b, Wire.decodeOpening p o bytes = some a ∧
      prepare? p (p.commit f) r (Params.value f r) cap o a = some b ∧
      matchesSource p f r b ∧ b.table = FoldRows.honest p f r c := by
  obtain ⟨a, ha, enc⟩ := Option.bind_eq_some_iff.mp opened
  have dec := Wire.decode_encode_opening p o a bytes enc
  obtain ⟨a', enc', ok, has⟩ := (TerminalBatch.solved_iff ..).mp solved
  have eq := Option.some.inj ((Wire.decode_encode_opening p o a' bytes enc').symm.trans dec)
  subst a'
  let x := (Params.replay o (p.commit f) r (Params.value f r) a.proof).1.finalPoint
  let t := TerminalBatch.terminal p a x
  obtain ⟨out, hs⟩ := Option.isSome_iff_exists.mp has
  have solve : TerminalExtract.autoSolve? t = some out := hs
  obtain ⟨hc, hr, len, op, images, partials⟩ := honest_fields p o f r a ha
  let target := p.witness f r (FoldExtract.coeff p c)
  have ti : Terminal.images t.setup target t.r.blocks.length = t.images := by
    change Terminal.images p.setup target x.blocks.length = a.proof.images
    rw [len, images, signed]
  have te : Terminal.partials target t.r.pos t.r.blocks.length = t.partials := by
    change Terminal.partials target x.pos x.blocks.length = a.proof.terminal.partials
    rw [len, partials, signed]
  let w : FoldRows.Table p := fun i => out.table i.val
  have same : w = FoldRows.honest p f r c := by
    funext i
    apply solved_table t solve target ti te i.val
    change i.val < 2^(x.blocks.length+2)
    rw [len]
    exact i.isLt
  have adm : admissible p (p.commit f) r (Params.value f r) cap o a w := by
    rw [same]
    exact honest_admissible p o f r cap a c hq hc hr op signed
      (solver_guards t solve).1 width hcap
  refine ⟨a, ⟨a, x, w⟩, dec, ?_, ⟨op, ?_⟩, same⟩
  · unfold prepare?
    refine Option.bind_eq_some_iff.mpr ⟨x, (TerminalBatch.checkedPoint_iff ..).mpr ⟨ok, rfl⟩, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨out, solve, ?_⟩
    change (if admissible p (p.commit f) r (Params.value f r) cap o a w then
      some (Base.mk a x w) else none) = _
    rw [ite_eq_left adm]
  · intro i
    change (FoldRows.paths p w).t i = _ ∧ (FoldRows.paths p w).e i = _
    rw [same, FoldRows.honest_paths p f r c hc]
    exact ⟨rfl, rfl⟩

/-- For every extra oracle, the honest public prover succeeds and
preserves its original opening. Coverage is a separate extraction test. -/
theorem augment_complete (cap k : ℕ) (G : Draw p o.tries k) (bytes : ByteArray)
    (opened : Wire.openBytes? p o f r = some bytes) (hq : 2 < q)
    (signed : ∃ c, (o.start (p.commit f) r (Params.value f r) (p.opening f r)).1 =
      FoldExtract.coeff p c)
    (width : p.count ≤ 256) (hk : k ≠ 0) (hcap : 2*p.count ≤ cap)
    (solved : TerminalBatch.verifySolved p o (p.commit f) r (Params.value f r) bytes = true) :
    ∃ out, augment? p o f r cap k G bytes = some out ∧
      verifyPacket p o (p.commit f) r (Params.value f r) cap k G out = true ∧
      RootPacket.prefix p o.tries out = bytes ∧ prove? p o f r cap k G = some out := by
  obtain ⟨c, h⟩ := signed
  obtain ⟨a, b, dec, prep, src, _⟩ :=
    prepare_honest p o f r cap bytes c opened hq h width hcap solved
  have has := (augment_iff p o f r cap k G bytes).mpr ⟨hk, hcap, a, b, dec, prep, src⟩
  obtain ⟨out, result⟩ := Option.isSome_iff_exists.mp has
  have ⟨pre, accepted, _⟩ := generated p o f r cap k G bytes out result
  refine ⟨out, result, accepted, pre, ?_⟩
  rw [prove?, opened]
  exact result

end Cryptix.CertiAkita.RootBatch
