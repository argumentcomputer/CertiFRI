import Cryptix.CertiAkita.Protocol

/-!
# Direct recursion for the single-group packing profile

The index counts ordinary edges. Every schedule ends in one more packing
fold and the full trace terminal of §8.2. On each ordinary edge the
successor commits to the entire padded digit table (76), including the
compression and quotient columns. Its opening point and claimed value
are the previous fold's final Stage 2 point and witness evaluation.

All levels retain the reference profile's degree-two rings, one-row
matrices and full-field source encoding. This is a public-coin model.
The depth is fixed before proving, and tables need not shrink. General
Rust schedules, setup offloading and Fiat–Shamir replay across ordinary
edges are outside this module.
-/

namespace Cryptix.CertiAkita.Recursion

open Sumcheck

/-- Public draws in fold order. Only the final fold uses its terminal draws. -/
inductive Tape (q : Nat) : Nat → Type where
  | last (d : Coins q) : Tape q 0
  | direct {k : Nat} (d : Coins q) (rest : Tape q k) : Tape q (k+1)

/-- Prover messages shared by ordinary and final packing folds. -/
structure Messages (q : Nat) where
  opening : R q
  range : List (RangeMsg q)
  sClaim : Fin q
  fused : List (FusedMsg q)
  wClaim : Fin q
  deriving Repr, DecidableEq

/-- A direct edge carries one successor commitment. Only the final edge
carries the inner images and a clear terminal response. -/
inductive Transcript (q : Nat) : Nat → Type where
  | last (msg : Messages q) (images : List (R q)) (answer : Terminal.Proof q) :
      Transcript q 0
  | direct {k : Nat} (msg : Messages q) (nextCommit : R q) (rest : Transcript q k) :
      Transcript q (k+1)

variable {q k : Nat}

/-- Embed an existing one-fold proof, retaining every transmitted value. -/
def ofProof (π : Proof q) : Transcript q 0 :=
  .last ⟨π.opening, π.range, π.sClaim, π.fused, π.wClaim⟩ π.images π.terminal

def Transcript.answer : {n : Nat} → Transcript q n → Terminal.Proof q
  | _, .last _ _ response => response
  | _, .direct _ _ rest => rest.answer

/-- The public setup, cap and digit depths remain fixed. Only the block
arity changes to match the preceding fold's padded table. -/
def successor (p : Params q) : Params q := {p with vars := p.tail}

variable [NeZero q]

/-- Return the cached table itself so its construction is outside the
index lookup, including when a deeper level reads it repeatedly. -/
def nextTable (p : Params q) (f : Nat → Fin q) (r : Point q) (c : Nat → R q) : Table (Fin q) :=
  tabulate (2 ^ (p.tail + 2)) (p.witness f r c)

theorem nextTable_eq (p : Params q) (f : Nat → Fin q) (r : Point q) (c : Nat → R q) :
    (nextTable p f r c).get = p.witness f r c := tabulate_eq _ _

/-- Compute the two sum-check transcripts without generating a terminal
response at an intermediate level. -/
def messages (p : Params q) (op : R q) (r : Point q) (d : Coins q)
    (w : Nat → Fin q) : Messages q :=
  let n := 2 ^ (p.tail + 2)
  let s := fun i => mapped (w i)
  { opening := op
    range := proveRange d.tau0 d.virt (tabulate n s).get
    sClaim := mle d.virt s
    fused := proveFused d.finalPoint.coords w (tabulate n (p.columns r d)).get
      (tabulate n (p.weights d)).get
    wClaim := mle d.finalPoint.coords w }

/-- Check the local statement. The caller must also verify the opening
of the successor at `d.finalPoint` with value `msg.wClaim`. -/
def check (p : Params q) (cm : R q) (r : Point q) (v : Fin q)
    (d : Coins q) (msg : Messages q) : Bool :=
  let y := mle d.tau1 (Params.target cm msg.opening v d.alpha)
  let rs := d.finalPoint.coords
  decide (p.Fits r d) &&
    checkRange d.tau0 d.virt msg.range 0 msg.sClaim &&
    checkFused rs msg.fused (y + d.gamma * msg.sClaim) msg.wClaim
      (p.batch r d.root d.alpha d.tau1 (weight rs)) (mle rs (p.weights d))

def prove : {n : Nat} → Params q → (Nat → Fin q) → Point q → Tape q n → Transcript q n
  | _, p, f, r, .last d =>
    let w := (nextTable p f r d.root).get
    .last (messages p (p.opening f r) r d w) (Terminal.images p.setup w p.tail)
      (Terminal.prove w d.finalPoint.pos p.tail d.terminal)
  | _, p, f, r, .direct d rest =>
    let w := (nextTable p f r d.root).get
    let p' := successor p
    .direct (messages p (p.opening f r) r d w) (p'.commit w) (prove p' w d.finalPoint rest)

def verify : {n : Nat} → Params q → R q → Point q → Fin q → Tape q n → Transcript q n → Bool
  | _, p, cm, r, v, .last d, .last msg images response =>
    check p cm r v d msg &&
      Terminal.verify p.setup images d.finalPoint.pack d.finalPoint.pos d.finalPoint.blocks
        msg.wClaim d.terminal p.cap response
  | _, p, cm, r, v, .direct d rest, .direct msg nextCommit nextProof =>
    check p cm r v d msg &&
      verify (successor p) nextCommit d.finalPoint msg.wClaim rest nextProof

/-- All incoming and outgoing point dimensions match the publicly derived
table shapes. No commitment, proof or source table is an input. -/
def Fits : {n : Nat} → Params q → Point q → Tape q n → Prop
  | _, p, r, .last d => p.Fits r d
  | _, p, r, .direct d rest =>
    p.Fits r d ∧ Fits (successor p) d.finalPoint rest

theorem prove_last (p : Params q) (f : Nat → Fin q) (r : Point q) (d : Coins q) :
    prove p f r (.last d) = ofProof (p.prove f r d) := by
  simp only [prove, messages, nextTable_eq, ofProof, Params.prove, tabulate_eq]

/-- Agreement is for every one-fold proof, including malformed lists. -/
theorem verify_last (p : Params q) (cm : R q) (r : Point q) (v : Fin q)
    (d : Coins q) (π : Proof q) :
    verify p cm r v (.last d) (ofProof π) = p.verify cm r v d π := rfl

theorem check_messages_iff (p : Params q) (f : Nat → Fin q) (r : Point q) (d : Coins q) :
    check p (p.commit f) r (Params.value f r) d
      (messages p (p.opening f r) r d (nextTable p f r d.root).get) = true ↔
      p.Fits r d := by
  have he : messages p (p.opening f r) r d (nextTable p f r d.root).get =
      let π := p.prove f r d
      ⟨π.opening, π.range, π.sClaim, π.fused, π.wClaim⟩ := by
    simp only [messages, nextTable_eq, Params.prove, tabulate_eq]
  rw [he]
  let π := p.prove f r d
  change (decide (p.Fits r d) && checkRange d.tau0 d.virt π.range 0 π.sClaim &&
    p.verifyFused (p.commit f) r (Params.value f r) d π) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, p.range_complete f r d h⟩, p.fused_complete f r d h⟩⟩

/-- The honest successor value is exactly the evaluation of the table
used for the next commitment, at the Stage 2 point. -/
theorem forward_value (p : Params q) (op : R q) (r : Point q) (d : Coins q)
    (w : Nat → Fin q) :
    (messages p op r d w).wClaim = Params.value w d.finalPoint := rfl

/-- Exact honest success for every finite schedule. Each direct edge
authenticates the next table through its recursive opening. The sole
data-dependent condition is the final coefficient bound. -/
theorem verify_prove_iff (p : Params q) (f : Nat → Fin q) (r : Point q) (t : Tape q k) :
    verify p (p.commit f) r (Params.value f r) t (prove p f r t) = true ↔
      Fits p r t ∧ Terminal.inBound p.cap (prove p f r t).answer = true := by
  induction t generalizing p f r with
  | last d =>
    rw [prove_last, verify_last, Fits]
    exact p.verify_prove_iff f r d
  | direct d rest ih =>
    rw [prove, verify, Bool.and_eq_true, check_messages_iff, forward_value, ih,
      Fits, Transcript.answer, and_assoc]
    rfl

/-! ## Conditions enforced on arbitrary transcripts -/

theorem verify_direct (p : Params q) (cm : R q) (r : Point q) (v : Fin q)
    (d : Coins q) (rest : Tape q k) (msg : Messages q) (nextCommit : R q)
    (π : Transcript q k) :
    verify p cm r v (.direct d rest) (.direct msg nextCommit π) = true ↔
      check p cm r v d msg = true ∧
      verify (successor p) nextCommit d.finalPoint msg.wClaim rest π = true := by
  rw [verify, Bool.and_eq_true]

def Messages.Sized (msg : Messages q) (p : Params q) : Prop :=
  msg.range.length = p.tail + 2 ∧ msg.fused.length = p.tail + 2

def Sized : {n : Nat} → Params q → Transcript q n → Prop
  | _, p, .last msg images response =>
    msg.Sized p ∧ images.length = 2^p.tail ∧ response.partials.length = 2^p.tail
  | _, p, .direct msg _ rest => msg.Sized p ∧ Sized (successor p) rest

theorem check_shape (p : Params q) (cm : R q) (r : Point q) (v : Fin q)
    (d : Coins q) (msg : Messages q) (h : check p cm r v d msg = true) :
    p.Fits r d ∧ msg.Sized p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨fit, hr⟩, hf⟩ := h
  have hl := (checkRange_lengths _ _ _ _ _ hr).2
  have hu := checkFused_length _ _ _ _ _ _ hf
  exact ⟨fit, hl.trans fit.2.2.2.2.1, by simpa [Point.coords, fit.2.2.2.2.2] using hu⟩

/-- The depth index rules out misplaced terminals. Acceptance additionally
enforces all variable counts, all list lengths and the final cap. -/
theorem accepted_shape (p : Params q) (cm : R q) (r : Point q) (v : Fin q)
    (t : Tape q k) (π : Transcript q k) (h : verify p cm r v t π = true) :
    Fits p r t ∧ Sized p π ∧ Terminal.inBound p.cap π.answer = true := by
  induction t generalizing p cm r v with
  | last d =>
    cases π with
    | last msg images response =>
      rw [verify, Bool.and_eq_true] at h
      obtain ⟨fit, size⟩ := check_shape _ _ _ _ _ _ h.1
      have ht := h.2
      rw [Terminal.verify_iff, fit.2.2.2.2.2] at ht
      obtain ⟨hi, hp, ha, hb, hc, hd, _⟩ := ht
      exact ⟨fit, ⟨size, hi, hp⟩, decide_eq_true ⟨ha, hb, hc, hd⟩⟩
  | direct d rest ih =>
    cases π with
    | direct msg nextCommit nextProof =>
      rw [verify_direct] at h
      obtain ⟨fit, size⟩ := check_shape _ _ _ _ _ _ h.1
      obtain ⟨tailFit, tailSize, bound⟩ := ih _ _ _ _ _ h.2
      exact ⟨⟨fit, tailFit⟩, ⟨size, tailSize⟩, bound⟩

/-! ## Reachability of honest messages -/

private theorem draws_exist (p : Params q) (r : Point q) (hc : p.Covers)
    (hr : r.blocks.length = p.vars) : ∃ d : Coins q, p.Fits r d := by
  let c : Nat → R q := fun _ => ⟨1, 0⟩
  let rs : List (Fin q) := List.replicate (p.tail + 2) 1
  refine ⟨⟨c, 1, rs, List.replicate 4 1, rs, 1, 1, ⟨1, 1, List.replicate p.tail 1⟩, c⟩, ?_⟩
  simp [Params.Fits, hc, hr, rs]

theorem fits_exists (p : Params q) (r : Point q) (hc : p.Covers)
    (hr : r.blocks.length = p.vars) (n : Nat) : ∃ t : Tape q n, Fits p r t := by
  induction n generalizing p r with
  | zero =>
    obtain ⟨d, hd⟩ := draws_exist p r hc hr
    exact ⟨.last d, hd⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := draws_exist p r hc hr
    obtain ⟨tail, ht⟩ := ih (successor p) d.finalPoint hc hd.2.2.2.2.2
    exact ⟨.direct d tail, hd, ht⟩

/-- A sufficient condition for every honest tape of matching shape to
pass. With a narrower cap the exact criterion is `verify_prove_iff`. -/
theorem complete_of_cap (p : Params q) (f : Nat → Fin q) (r : Point q)
    (t : Tape q k) (fit : Fits p r t) (hcap : q / 2 ≤ p.cap) :
    verify p (p.commit f) r (Params.value f r) t (prove p f r t) = true := by
  apply (verify_prove_iff p f r t).mpr
  refine ⟨fit, ?_⟩
  unfold Terminal.inBound
  rw [decide_eq_true_eq]
  unfold Terminal.magnitude
  omega

/-- For every finite depth and every source, these public parameters
admit a complete accepting execution. No proof or tape is assumed. -/
theorem honest_reachable (p : Params q) (f : Nat → Fin q) (r : Point q)
    (hc : p.Covers) (hr : r.blocks.length = p.vars) (hcap : q / 2 ≤ p.cap) (n : Nat) :
    ∃ t : Tape q n, verify p (p.commit f) r (Params.value f r) t (prove p f r t) = true := by
  obtain ⟨t, fit⟩ := fits_exists p r hc hr n
  exact ⟨t, complete_of_cap p f r t fit hcap⟩

end Cryptix.CertiAkita.Recursion
