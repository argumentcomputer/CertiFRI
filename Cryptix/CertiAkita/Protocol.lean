import Cryptix.CertiAkita.Relation
import Cryptix.CertiAkita.Terminal

/-!
# One packing fold followed by a trace terminal

This is the public-coin protocol of Fig. 7 for a fixed singleton schedule.
`Coins` records verifier draws in protocol order. It is a trusted verifier
input, separate from the prover's messages. The two terminal coordinates
`pack` and `pos` are the first two Stage 2 challenges. The remaining ones
bind the block index.
-/

namespace Cryptix.CertiAkita

open Sumcheck

structure Coins (q : Nat) where
  root : Nat → R q
  alpha : Fin q
  tau0 : List (Fin q)
  tau1 : List (Fin q)
  virt : List (Fin q)
  zetaBin : Fin q
  gamma : Fin q
  finalPoint : Point q
  terminal : Nat → R q

/-- Only prover messages. The point, value and original commitment stay public. -/
structure Proof (q : Nat) where
  opening : R q
  images : List (R q)
  range : List (RangeMsg q)
  sClaim : Fin q
  fused : List (FusedMsg q)
  wClaim : Fin q
  terminal : Terminal.Proof q
  deriving Repr, DecidableEq

variable {q : Nat} [NeZero q]

def Point.coords (r : Point q) := r.pack :: r.pos :: r.blocks

/-- Sum-check revisits each witness and matrix entry at every round.
Store the evaluated prefix separately so the compiler allocates its
array before the lookup function receives any indices. -/
structure Table (α : Type) where
  cells : Array α
  source : Nat → α

def tabulate {α : Type} (n : Nat) (f : Nat → α) : Table α :=
  ⟨Array.ofFn (n := n) (fun i => f i.val), f⟩

def Table.get {α : Type} (a : Table α) (i : Nat) : α :=
  match a.cells[i]? with
  | some x => x
  | none => a.source i

theorem tabulate_eq {α : Type} (n : Nat) (f : Nat → α) : (tabulate n f).get = f := by
  funext i
  by_cases h : i < n <;> simp [Table.get, tabulate, h]

namespace Params

variable (p : Params q)

/-- Geometry is fixed independently of the proof. Nine relation rows take
four bits. Each sum-check uses one challenge per successor variable. -/
def Fits (r : Point q) (d : Coins q) : Prop :=
  p.Covers ∧ r.blocks.length = p.vars ∧ d.tau0.length = p.tail + 2 ∧
    d.tau1.length = 4 ∧ d.virt.length = p.tail + 2 ∧ d.finalPoint.blocks.length = p.tail

instance (r : Point q) (d : Coins q) : Decidable (p.Fits r d) := by
  unfold Fits
  infer_instance

def columns (r : Point q) (d : Coins q) (i : Nat) : Fin q :=
  p.batch r d.root d.alpha d.tau1 (basis i)

def weights (d : Coins q) : Nat → Fin q :=
  fusedWeight d.virt p.layout.binary d.gamma d.zetaBin

/-- One honest transcript for a supplied sequence of verifier draws.
The last response still has to pass the scheduled bound. -/
def prove (f : Nat → Fin q) (r : Point q) (d : Coins q) : Proof q :=
  let n := 2 ^ (p.tail + 2)
  let w := p.witness f r d.root
  let s := fun i => mapped (w i)
  { opening := p.opening f r
    images := Terminal.images p.setup w p.tail
    range := proveRange d.tau0 d.virt (tabulate n s).get
    sClaim := mle d.virt s
    fused := proveFused d.finalPoint.coords (tabulate n w).get (tabulate n (p.columns r d)).get
      (tabulate n (p.weights d)).get
    wClaim := mle d.finalPoint.coords w
    terminal := Terminal.prove w d.finalPoint.pos p.tail d.terminal }

/-- Final check of (125), using the terminal claim as the witness value.
No source table or private witness is supplied to the verifier. -/
def verifyFused (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (π : Proof q) : Bool :=
  let y := mle d.tau1 (target cm π.opening v d.alpha)
  let rs := d.finalPoint.coords
  checkFused rs π.fused (y + d.gamma * π.sClaim) π.wClaim
    (p.batch r d.root d.alpha d.tau1 (weight rs)) (mle rs (p.weights d))

def verify (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (π : Proof q) : Bool :=
  decide (p.Fits r d) &&
  checkRange d.tau0 d.virt π.range 0 π.sClaim &&
  p.verifyFused cm r v d π &&
  Terminal.verify p.setup π.images d.finalPoint.pack d.finalPoint.pos d.finalPoint.blocks
    π.wClaim d.terminal p.cap π.terminal

/-- The honest Stage 1 sum vanishes, including alignment and final padding. -/
theorem range_complete (f : Nat → Fin q) (r : Point q) (d : Coins q) (h : p.Fits r d) :
    checkRange d.tau0 d.virt (p.prove f r d).range 0 (p.prove f r d).sClaim = true := by
  have len : d.tau0.length = d.virt.length := h.2.2.1.trans h.2.2.2.2.1.symm
  have ok := checkRange_complete d.tau0 d.virt (fun i => mapped (p.witness f r d.root i)) len
  rw [range_zero d.tau0 (p.witness f r d.root) (p.layout.encode_range (p.values f r d.root))] at ok
  simp only [prove, tabulate_eq]
  exact ok

/-- The carried witness, the ring rows and both digit constraints together
give exactly the initial claim of the cubic sum-check. -/
theorem fused_complete (f : Nat → Fin q) (r : Point q) (d : Coins q) (h : p.Fits r d) :
    p.verifyFused (p.commit f) r (value f r) d (p.prove f r d) = true := by
  let w := p.witness f r d.root
  have len : d.finalPoint.coords.length = d.virt.length := by
    simp [Point.coords, h.2.2.2.2.2, h.2.2.2.2.1]
  have hw : ∀ i, 2 ^ d.virt.length ≤ i → w i = 0 := by
    intro i hi
    rw [h.2.2.2.2.1] at hi
    exact p.layout.encode_past _ i (Nat.le_trans p.size_le hi)
  have eq := fused_target d.virt w (p.batch r d.root d.alpha d.tau1)
    p.layout.binary d.gamma d.zetaBin (p.batch_linear _ _ _ _) hw
    (p.layout.encode_binary (p.values f r d.root))
  have ok := checkFused_complete d.finalPoint.coords w (p.columns r d) (p.weights d)
  unfold columns weights at ok
  rw [len, eq, p.batch_correct f r d.root d.alpha d.tau1 h.1 h.2.1,
    (p.batch_linear r d.root d.alpha d.tau1).eval_columns] at ok
  simp only [verifyFused, prove, tabulate_eq]
  exact ok

/-- Exact success condition for the complete honest opening. The only
data-dependent failure after admission is the terminal response bound. -/
theorem verify_prove_iff (f : Nat → Fin q) (r : Point q) (d : Coins q) :
    p.verify (p.commit f) r (value f r) d (p.prove f r d) = true ↔
    p.Fits r d ∧ Terminal.inBound p.cap (p.prove f r d).terminal = true := by
  unfold verify
  by_cases h : p.Fits r d
  · simp only [h, decide_true, p.range_complete f r d h, p.fused_complete f r d h,
      Bool.true_and, true_and]
    have len := h.2.2.2.2.2
    let w := p.witness f r d.root
    change Terminal.verify p.setup (Terminal.images p.setup w p.tail)
      d.finalPoint.pack d.finalPoint.pos d.finalPoint.blocks (mle d.finalPoint.coords w)
      d.terminal p.cap (Terminal.prove w d.finalPoint.pos p.tail d.terminal) = true ↔
        Terminal.inBound p.cap (Terminal.prove w d.finalPoint.pos p.tail d.terminal) = true
    rw [← len, Terminal.verify_prove_iff]
    exact and_iff_left rfl
  · simp [h]

/-- For any accepted transcript, even one from a different prover, the
message counts match the setup and both terminal lists have the live length. -/
theorem accepted_shape (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (π : Proof q)
    (h : p.verify cm r v d π = true) :
    p.Fits r d ∧ π.range.length = p.tail + 2 ∧ π.fused.length = p.tail + 2 ∧
    π.images.length = 2^p.tail ∧ π.terminal.partials.length = 2^p.tail := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨fit, hr⟩, hf⟩, ht⟩ := h
  have hl := (checkRange_lengths _ _ _ _ _ hr).2
  unfold verifyFused at hf
  have hu := checkFused_length _ _ _ _ _ _ hf
  rw [Terminal.verify_iff] at ht
  rw [fit.2.2.2.2.2] at ht
  exact ⟨fit, hl.trans fit.2.2.2.2.1, by simpa [Point.coords, fit.2.2.2.2.2] using hu,
    ht.1, ht.2.1⟩

end Params
end Cryptix.CertiAkita
