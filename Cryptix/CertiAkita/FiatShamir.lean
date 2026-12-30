import Cryptix.CertiAkita.Replay

/-!
# Bounded terminal retries and noninteractive verification

The verifier receives a nonce and the prover messages, never a challenge
tape. On successful generation the proof verifies for any deterministic
oracle. This is a functional correctness result. It makes no assumption
about the distribution of oracle answers and establishes no security bound.
-/

namespace Cryptix.CertiAkita

structure Opening (q : Nat) where
  nonce : Nat
  proof : Proof q
  deriving DecidableEq, Repr

/-- Search in ascending order without allocating a list of candidate nonces. -/
def searchNonce (ok : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, fuel+1 => if ok i then some i else searchNonce ok (i+1) fuel

theorem searchNonce_some (ok : Nat → Bool) (i fuel k : Nat)
    (h : searchNonce ok i fuel = some k) : i ≤ k ∧ k < i + fuel ∧ ok k = true := by
  induction fuel generalizing i with
  | zero => simp [searchNonce] at h
  | succ n ih =>
    rw [searchNonce] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, by omega, by assumption⟩
    · obtain ⟨_, _, hok⟩ := ih _ h
      exact ⟨by omega, by omega, hok⟩

theorem searchNonce_none (ok : Nat → Bool) (i fuel : Nat) :
    searchNonce ok i fuel = none ↔ ∀ k, i ≤ k → k < i + fuel → ok k = false := by
  induction fuel generalizing i with
  | zero => simp [searchNonce]; omega
  | succ n ih =>
    rw [searchNonce]
    split
    · next h =>
      refine ⟨by simp, fun hall => ?_⟩
      have := hall i (Nat.le_refl _) (by omega)
      simp [h] at this
    · next h =>
      rw [ih]
      refine ⟨fun hs k hk hk' => ?_, fun hs k hk hk' => hs k (by omega) (by omega)⟩
      by_cases he : k = i
      · simp [he, h]
      · exact hs k (by omega) (by omega)

namespace Params

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)

/-- A retry keeps the entire predecessor transcript fixed, including the
terminal partials. Only the response challenge tuple changes. -/
def trial (f : Nat → Fin q) (point : Point q) (t : Coins q × σ) (k : Nat) : Coins q :=
  let w := p.witness f point t.1.root
  let r := t.1.finalPoint
  { t.1 with terminal := o.finish t.2 (mle r.coords w) (Terminal.partials w r.pos p.tail) k }

def within (f : Nat → Fin q) (r : Point q) (t : Coins q × σ) (k : Nat) : Bool :=
  let w := p.witness f r t.1.root
  Terminal.inBound p.cap (Terminal.prove w t.1.finalPoint.pos p.tail (p.trial o f r t k).terminal)

/-- Generate a proof of the actual evaluation, reporting failure on invalid
geometry, exhausted sampling or exhaustion of all permitted terminal attempts. -/
def open? (f : Nat → Fin q) (r : Point q) : Option (Opening q) :=
  if p.Covers ∧ r.blocks.length = p.vars then
    let t := p.drive o f r
    if o.valid t.2 && decide (p.Fits r t.1) then
      (searchNonce (p.within o f r t) 0 o.tries).map fun k =>
        ⟨k, p.prove f r (p.trial o f r t k)⟩
    else none
  else none

/-- Exact conditions for successful generation. The response check here
only involves the candidate nonce, before a proof has been assembled. -/
theorem open_success_iff (f : Nat → Fin q) (r : Point q) :
    (p.open? o f r).isSome = true ↔
    let t := p.drive o f r
    p.Fits r t.1 ∧ o.valid t.2 = true ∧ ∃ k, k < o.tries ∧ p.within o f r t k = true := by
  let t := p.drive o f r
  have hs : (searchNonce (p.within o f r t) 0 o.tries).isSome = true ↔
      ∃ k, k < o.tries ∧ p.within o f r t k = true := by
    cases h : searchNonce (p.within o f r t) 0 o.tries with
    | none =>
      have hn := (searchNonce_none _ _ _).mp h
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨k, hk, he⟩
      have : p.within o f r t k = false := hn k (by omega) (by simpa using hk)
      simp [he] at this
    | some k =>
      have hh := searchNonce_some _ _ _ _ h
      exact iff_of_true rfl ⟨k, by simpa using hh.2.1, hh.2.2⟩
  unfold open?
  dsimp only
  split
  · split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [h.1, h.2, true_and, Option.isSome_map]
      exact hs
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact iff_of_false (by simp) (fun he => h ⟨he.2.1, he.1⟩)
  · next h =>
    exact iff_of_false (by simp) (fun he => h ⟨he.1.1, he.1.2.1⟩)

/-- Reject structurally invalid inputs before processing their transcript. -/
def sized (r : Point q) (π : Proof q) : Bool :=
  r.blocks.length == p.vars && π.range.length == p.tail+2 && π.fused.length == p.tail+2 &&
  π.images.length == 2^p.tail && π.terminal.partials.length == 2^p.tail

def verifyOpening (cm : R q) (r : Point q) (v : Fin q) (a : Opening q) : Bool :=
  let π := a.proof
  if a.nonce < o.tries ∧ p.sized r π = true then
    let t := replay o cm r v π
    let tc := o.finish t.2 π.wClaim π.terminal.partials a.nonce
    o.valid t.2 && p.verify cm r v { t.1 with terminal := tc } π
  else false

private theorem trial_correct (f : Nat → Fin q) (r : Point q) (k : Nat)
    (t : Coins q × σ) (ht : t = p.drive o f r) (hv : o.valid t.2 = true)
    (hf : p.Fits r t.1) (hk : k < o.tries) (hb : p.within o f r t k = true) :
    p.verifyOpening o (p.commit f) r (value f r) ⟨k, p.prove f r (p.trial o f r t k)⟩ = true := by
  let d := p.trial o f r t k
  let π := p.prove f r d
  have hπ : p.verify (p.commit f) r (value f r) d π = true :=
    (p.verify_prove_iff f r d).mpr ⟨hf, hb⟩
  have hsize : p.sized r π = true := by
    obtain ⟨_, hl, hu, hi, hp⟩ := p.accepted_shape _ _ _ _ _ hπ
    simp [sized, hf.2.1, hl, hu, hi, hp]
  have hr : replay o (p.commit f) r (value f r) π = t := by
    unfold π d trial
    rw [ht]
    exact p.replay_prove o f r _
  change p.verifyOpening o (p.commit f) r (value f r) ⟨k, π⟩ = true
  simp only [verifyOpening, hk, hsize, and_self, ↓reduceIte, hr, hv, Bool.true_and]
  exact hπ

/-- Functional completeness through transcript replay and nonce search. -/
theorem open_correct (f : Nat → Fin q) (r : Point q) (a : Opening q)
    (h : p.open? o f r = some a) :
    p.verifyOpening o (p.commit f) r (value f r) a = true := by
  unfold open? at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  next hguard =>
    obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp hguard
    obtain ⟨k, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, hk, hb⟩ := searchNonce_some _ _ _ _ hs
    apply p.trial_correct o f r k _ rfl hv (of_decide_eq_true hf) _ hb
    simpa using hk

end Params
end Cryptix.CertiAkita
