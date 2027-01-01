import CryptixProofs.CertiAkita.DirectSignedMeasured

/-!
# Charging a failed public opening on its original measured branch

The registry for a range/product test and the predictor for a
signed lane use different keys. Both are charged on exactly the
same oracle and work word. No conditioning on successful execution
or on nonzero branch weights enters the reduction.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open Readout (book samples conflicts)

def failure {W : Type} (front : Front) (x : Input) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop) (w : W) (H : Hash) :=
  let b := input w
  b.x = x ∧ (∃ r, Ran (reader front) b H r ∧ later w H r.output) ∧
    ¬∃ cells, Application front b cells

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

def oracleLoss (w : W) (H : Hash) := lost x front (book T) (T.input w) H

theorem classify (implementation : T.verifier = reader front) (radius : T.radius ≤ 8)
    (ω : World W) (bad : failure front x T.input T.later ω.2.2.2 ω.1)
    (safe : ¬oracleLoss T front x ω.2.2.2 ω.1)
    (clear : ¬missing T front x cells ω) :
    (samples T .first).charge ω = born T.prover T.queries ω ∨
      (samples T .second).charge ω = born T.prover T.queries ω ∨
      Selection.eligible T x front cells .first ω ∨
      Selection.eligible T x front cells .second ω := by
  let inst : ShellTape Space := tape ω.1
  obtain ⟨fixed,⟨r,ran,after⟩,no⟩ := bad
  have taken : T.takes ω r := ⟨by rw [implementation];exact ran,after⟩
  have left : T.held .first ω := Classical.byContradiction fun miss =>
    clear ⟨fixed,r,taken,.inl miss⟩
  have right : T.held .second ω := Classical.byContradiction fun miss =>
    clear ⟨fixed,r,taken,.inr (.inl miss)⟩
  have live : Endpoint r (T.read .first ω) (T.read .second ω) :=
    Classical.byContradiction fun miss => clear ⟨fixed,r,taken,.inr (.inr (.inl miss))⟩
  by_cases a : T.read .first ω = (samples T .first).mode ((samples T .first).key ω)
  · by_cases d : T.read .second ω = (samples T .second).mode ((samples T .second).key ω)
    · right;right
      apply from_gap T front implementation radius fixed taken left live clear
      obtain ⟨l,m⟩ := Readout.image_choice T taken
      rw [a,d,← Readout.lookup,← Readout.lookup,l,m]
      by_contra good
      have run := (ran_eq ..).mp ran
      have outside : ¬Lost (T.input ω.2.2.2).x front (book T) (T.input ω.2.2.2) ω.1 := by
        rw [fixed]
        exact safe
      exact no ⟨_,(Fold.recovered (cells ω.2.2.2) run outside good).application⟩
    · right;left
      rw [Samples.charge_ne _ _ d]
      exact ite_eq_left right
  · left
    rw [Samples.charge_ne _ _ a]
    exact ite_eq_left left

private theorem split_sum {a l r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (p q u v w : Prop) [Decidable p] [Decidable q] [Decidable u] [Decidable v] [Decidable w]
    (rule : p → ¬q → ¬u → l = a ∨ r = a ∨ v ∨ w) :
    (if p then a else 0) ≤ (if q then a else 0) + (if u then a else 0) + l + r +
      (if v then a else 0) + (if w then a else 0) := by
  have pos (c : Prop) [Decidable c] : (0:ℝ) ≤ if c then a else 0 := by
    split <;> first | exact ha | exact le_rfl
  have vpos := pos v
  have wpos := pos w
  have qpos := pos q
  have upos := pos u
  by_cases h : p
  · rw [ite_eq_left h]
    by_cases k : q
    · rw [ite_eq_left k]; linarith
    by_cases j : u
    · rw [ite_eq_left j]; linarith
    rcases rule h k j with a1|a2|a3|a4
    · linarith
    · linarith
    · rw [ite_eq_left a3]; linarith
    · rw [ite_eq_left a4]; linarith
  · rw [ite_eq_right h]; linarith

theorem billed (implementation : T.verifier = reader front) (radius : T.radius ≤ 8) :
    probability T.prover xor T.queries (failure front x T.input T.later) ≤
      probability T.prover xor T.queries (oracleLoss T front x) +
      mass T.prover T.queries (missing T front x cells) +
      (samples T .first).loss + (samples T .second).loss +
      mass T.prover T.queries (Selection.eligible T x front cells .first) +
      mass T.prover T.queries (Selection.eligible T x front cells .second) := by
  rw [marginal,marginal]
  unfold mass Samples.loss
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  exact split_sum (born_nonneg T.prover T.queries ω) ((samples T .first).charge_nonneg ω)
    ((samples T .second).charge_nonneg ω) _ _ _ _ _
    (classify T front x cells implementation radius ω)

end Cryptix.CertiAkita.Direct.Product.Physical
