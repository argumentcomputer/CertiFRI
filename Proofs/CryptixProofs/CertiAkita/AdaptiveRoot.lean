import CryptixProofs.CertiAkita.BranchReduction
import CryptixProofs.CertiAkita.RootSupport
import CryptixProofs.CertiAkita.MarkedQuery

/-!
# The original tagged root draw against an adaptive prover

The public inputs and the opening payload fix the first key. The prover
can still choose its paths and response after seeing the answer. Count
all possible paths and responses at that key, and charge the event of
multiple authentic paths separately. No extra draws or messages are
added to the verifier.

The recording estimate is useful only at small support. The half-support
specialization of that estimate is vacuous. At zero queries a separate
direct averaging argument retains the original half bound.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle
open scoped Classical
set_option exponentiation.threshold 512

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ) (cap : ℕ)

def rootStatement (f : Qrom.Frame q) (a : Opening q) : FoldExtract.Statement q :=
  ⟨f.commitment, a.proof.opening, f.point, f.value, cap⟩

def sourceExists (st : FoldExtract.Statement q) : Prop :=
  ∃ paths out, FoldExtract.WeakOpening p st paths out

/-- The recovered source blocks give both public payloads and the
claimed evaluation. Weak opening does not imply canonical source digits. -/
theorem source_values {st : FoldExtract.Statement q} (h : sourceExists p st) :
    ∃ out : FoldExtract.Opening p,
      p.payload (fun i => R.dot p.width (R.pair p.setup) (out.block i)) = st.cm ∧
      p.payload (fun i => Source.project p.n st.r.pos (out.block i)) = st.op ∧
      Params.value out.table st.r = st.v := by
  obtain ⟨paths,out,weak⟩ := h
  have payloads := FoldExtract.weak_payloads p st paths out weak
  exact ⟨out,payloads.1,payloads.2,FoldExtract.weak_value p st paths out weak⟩

/-- The opening decoder reads only the trusted nonce budget. In particular,
this selector does not consult the sampled oracle. The default payload
on malformed inputs is irrelevant to accepted frames. -/
def rootKey (f : Qrom.Frame q) : Key p tries :=
  let d := plan p tries
  let a := Wire.decodeOpening p (d.oracle (fun _ => (0,0))) f.bytes
  (d.start f.commitment f.point f.value ((a.map (·.proof.opening)).getD 0)).key

/-- Project the public statement from the key alone. The answer slot
is ignored by all four views. -/
def rootRequest (x : Key p tries) : FoldExtract.Statement q :=
  let e : Entry p tries := (x, (0,0))
  ⟨cmView p tries e, openingView p tries e, pointView p tries e, valueView p tries e, cap⟩

theorem rootKey_spec (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q)
    (enc : Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true) :
    rootKey p tries f =
      ((plan p tries).start f.commitment f.point f.value a.proof.opening).key ∧
    rootRequest p tries cap (rootKey p tries f) = rootStatement cap f a ∧
    RootBatch.challenge p (H (rootKey p tries f)) = rootSigns p tries H f a := by
  have hd : Wire.decodeOpening p ((plan p tries).oracle (fun _ => (0,0))) f.bytes =
      some a := Wire.decode_encode_opening _ _ _ _ enc
  have len := (opening_fits p tries H f a ok).2.1
  have blocks : List.ofFn (fun i : Fin p.vars => f.point.blocks[i.val]?.getD 0) =
      f.point.blocks := by
    apply List.ext_getElem (List.length_ofFn.trans len.symm)
    intro i _ hi
    rw [List.getElem_ofFn]
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
  have point : (⟨f.point.pack, f.point.pos,
      List.ofFn (fun i : Fin p.vars => f.point.blocks[i.val]?.getD 0)⟩ : Point q) = f.point := by
    rw [blocks]
  simp only [rootKey, hd, Option.map_some, Option.getD_some]
  refine ⟨trivial, ?_, rfl⟩
  exact congrArg (fun r => (⟨f.commitment,a.proof.opening,r,f.value,cap⟩ :
    FoldExtract.Statement q)) point

/-- Upper bound on the fraction of root words admitting *some* exact
branch, with no fixed choice of path or witness. -/
def rootSupport (st : FoldExtract.Statement q) (δ : ℝ) : Prop :=
  FractionLE (fun u : Word => RootBatch.possibleAny p st (RootBatch.challenge p u)) δ

def rootMark (δ : ℝ) (x : Key p tries) (u : Word) : Prop :=
  let st := rootRequest p tries cap x
  ¬sourceExists p st ∧ ¬RootBatch.pathConflict p st ∧ rootSupport p st δ ∧
    RootBatch.possibleAny p st (RootBatch.challenge p u)

theorem rootMark_rate (δ : ℝ) (hδ : 0 ≤ δ) (x : Key p tries) :
    FractionLE (rootMark p tries cap δ x) δ := by
  by_cases small : rootSupport p (rootRequest p tries cap x) δ
  · unfold rootSupport at small
    exact small.mono_left fun _ h => h.2.2.2
  · exact (FractionLE.false.mono_right hδ).mono_left fun _ h => (small h.2.2.1).elim

/-- A successful single branch and no weak opening to the same public
claim. This event makes no claim about a uniform efficient extractor. -/
def rootGap (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  let st := rootStatement cap f a
  branchSuccess p tries cap f a H ∧ ¬sourceExists p st ∧ ¬RootBatch.pathConflict p st

def smallRootGap (δ : ℝ) (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  rootGap p tries cap f a H ∧ rootSupport p (rootStatement cap f a) δ

variable {W : Type} (frame : W → Qrom.Frame q)

theorem root_marked (δ : ℝ) (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (smallRootGap p tries cap δ) out H) :
    rootMark p tries cap δ (rootKey p tries (frame out)) (H (rootKey p tries (frame out))) := by
  obtain ⟨acc, a, enc, ⟨⟨w, _, _, branch⟩, missing, unique⟩, small⟩ := h
  have ok := verified p tries frame out H a acc enc
  obtain ⟨_, st, draw⟩ := rootKey_spec p tries cap H (frame out) a enc ok
  unfold rootMark
  rw [st, draw]
  exact ⟨missing, unique, small, FoldRows.paths p (cells p w),
    FoldRows.response p (cells p w), branch⟩

omit [NeZero q] in
private theorem valid_before {M : Type} (next : State → M → Fin q × State)
    (step : ∀ s m, (next s m).2.valid = true → s.valid = true)
    (s : State) (ms : List M)
    (ok : (Oracle.replayRounds next s ms).2.valid = true) : s.valid = true := by
  induction ms generalizing s with
  | nil => exact ok
  | cons m ms ih => exact step s m (ih _ ok)

/-- The root width follows from the verifier's sticky validity bit. -/
theorem root_width (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true) :
    p.count ≤ 128 := by
  let o := (plan p tries).oracle H
  let π := a.proof
  let s := (o.start f.commitment f.point f.value π.opening).2
  let b := (o.bindImages s π.images).2
  let vr := Oracle.replayRounds o.range b π.range
  let mix := (o.combine vr.2 π.sClaim).2
  have final : (Oracle.replayRounds o.fused mix π.fused).2.valid = true := by
    unfold Params.verifyOpening at ok
    dsimp only at ok
    split at ok
    · exact (Bool.and_eq_true_iff.mp ok).1
    · contradiction
  have mix_ok := valid_before o.fused (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)
    mix π.fused final
  have range_ok : vr.2.valid = true := (Bool.and_eq_true_iff.mp mix_ok).1
  have b_ok := valid_before o.range (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)
    b π.range range_ok
  have start : fits p = true := (Bool.and_eq_true_iff.mp b_ok).1
  exact (of_decide_eq_true start).1

theorem root_half_marked (half : Fin q) (hh : half+half = 1)
    (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (rootGap p tries cap) out H) :
    rootMark p tries cap (1/2) (rootKey p tries (frame out)) (H (rootKey p tries (frame out))) := by
  obtain ⟨acc, a, enc, gap⟩ := h
  have width := root_width p tries H _ _ (verified p tries frame out H a acc enc)
  apply root_marked p tries cap frame
  exact ⟨acc,a,enc,gap, RootBatch.any_rate p _ half hh (by omega) gap.2.1 gap.2.2⟩

private theorem nonempty_rate {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    {f : X → Y} (balanced : Balanced f) (P : Y → Prop) {δ : ℝ}
    (small : FractionLE (fun x => P (f x)) δ) {y : Y} (hy : P y) :
    1 ≤ δ * (Fintype.card Y : ℝ) := by
  obtain ⟨Z, fz, e, he⟩ := balanced
  have nz : Nonempty Z := ⟨(e (Classical.arbitrary X)).2⟩
  obtain ⟨s, hs, mem⟩ := small
  have count : (Finset.univ : Finset Z).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun z => e.symm (y,z))
    · intro z _
      refine mem _ ?_
      change P (f (e.symm (y,z)))
      rw [← he, e.apply_symm_apply]
      exact hy
    · intro z _ z' _ eq
      exact congrArg Prod.snd (e.symm.injective eq)
  rw [Finset.card_univ] at count
  have h := (Nat.cast_le (α := ℝ)).mpr count |>.trans hs
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← mul_assoc] at h
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact h)
    (Nat.cast_pos.mpr (Fintype.card_pos (α := Z)))

/-- Non-vacuity check on the small-support event. A successful branch
contributes at least one whole challenge fiber. The reference verifier
admits at most 128 independent four-way root coordinates. -/
theorem small_root_nonempty (δ : ℝ) (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (smallRootGap p tries cap δ) out H) :
    1 ≤ δ * 4^p.count ∧ p.count ≤ 128 := by
  obtain ⟨acc, a, enc, ⟨⟨w, _, _, branch⟩, _⟩, small⟩ := h
  have width := root_width p tries H _ _ (verified p tries frame out H a acc enc)
  let st := rootStatement cap (frame out) a
  have possible : RootBatch.possibleAny p st (rootSigns p tries H (frame out) a) :=
    ⟨FoldRows.paths p (cells p w), FoldRows.response p (cells p w), branch⟩
  have bound := nonempty_rate (RootBatch.challenge_balanced p (by omega))
    (RootBatch.possibleAny p st) small possible
  rw [Quantum.challenge_card, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact ⟨bound, width⟩

/-- One query to inspect the root plus one for the final adversary unitary. -/
@[irreducible] def rootError (Q : ℕ) (δ : ℝ) : ℝ := 16 * ((Q+2 : ℕ) : ℝ)^2 * δ + 2 / 2^512

theorem root_half_vacuous (Q : ℕ) : 32 ≤ rootError Q (1/2) := by
  unfold rootError
  have lower : (2 : ℝ) ≤ (↑(Q+2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 Q
  calc
    (32 : ℝ) = 16 * 2^2 * (1/2) := by norm_num
    _ ≤ 16 * ((Q+2 : ℕ) : ℝ)^2 * (1/2) := by gcongr
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

@[irreducible] def rootTarget (Q : ℕ) : ℝ := (((Q+2 : ℕ) : ℝ) / 2^128)^2

private theorem estimate_min {n : ℕ} {δ : ℝ} (hmin : 1 ≤ δ * 4^n)
    (width : n ≤ 128) (Q : ℕ) :
    rootTarget Q < rootError Q δ := by
  unfold rootTarget rootError
  have pos : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hmin) (by positivity)
  have support : 1 / (2:ℝ)^256 ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine hmin.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    rw [show (256 : ℕ) = 2 * 128 by rfl, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) width
  let N : ℝ := ((Q+2 : ℕ) : ℝ)
  calc
    _ = N^2 * (1 / 2^256) := by
      rw [div_pow, ← pow_mul, mul_one_div, show 128 * 2 = 256 by decide]
    _ ≤ N^2 * δ := mul_le_mul_of_nonneg_left support (sq_nonneg _)
    _ ≤ 16 * N^2 * δ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg N) (by norm_num)) pos.le
    _ < _ := lt_add_of_pos_right _ (by positivity)

/-- For a nonempty event the generic recording estimate itself exceeds
the target curve. This comparison only concerns this upper bound. -/
theorem root_estimate_above_target (δ : ℝ) (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (smallRootGap p tries cap δ) out H) (Q : ℕ) :
    rootTarget Q < rootError Q δ :=
  let lower := small_root_nonempty p tries cap frame δ out H h
  estimate_min (n := p.count) (δ := δ) lower.1 lower.2 Q

variable [Fintype W] (A : Qrom.Prover (Key p tries) Word W)
  (op : Word → Equiv.Perm Word) (hop : ∀ u, op u (0,0) = u)
  (x₀ : Key p tries) (Q : ℕ)

section Adaptive

include hop x₀

private theorem marked_root_bound (δ : ℝ) (hδ : 0 ≤ δ)
    (event : W → (Key p tries → Word) → Prop)
    (implies : ∀ out H, event out H →
      rootMark p tries cap δ (rootKey p tries (frame out)) (H (rootKey p tries (frame out)))) :
    Qrom.probability A op Q event ≤ rootError Q δ := by
  unfold rootError
  have h := Qrom.single_query (fun out => rootKey p tries (frame out))
    (rootMark p tries cap δ) (rootMark_rate p tries cap δ hδ) hδ A op x₀ (0,0) hop Q
  rw [word_card, Nat.cast_pow, Nat.cast_ofNat] at h
  refine le_trans ?_ h
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  apply Cryptix.CertiFRI.Qrom.measProb_mono
  exact fun a => implies a.2.2 H

/-- A joint event on the measured output. The support condition is
part of the event, so other outputs are unrestricted. -/
theorem small_root_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    Qrom.probability A op Q (onAccept p tries frame (smallRootGap p tries cap δ)) ≤
      rootError Q δ :=
  marked_root_bound p tries cap frame A op hop x₀ Q δ hδ _ (root_marked p tries cap frame δ)

/-- The unconditional half-support specialization is numerically vacuous
by `root_half_vacuous`. No 128-bit assurance follows from it. -/
theorem root_half_bound (half : Fin q) (hh : half+half = 1) :
    Qrom.probability A op Q (onAccept p tries frame (rootGap p tries cap)) ≤
      rootError Q (1/2) :=
  marked_root_bound p tries cap frame A op hop x₀ Q _ (by norm_num) _
    (root_half_marked p tries cap frame half hh)

end Adaptive

section NoQueries

open Cryptix.CertiFRI.Qrom

/-- At Q = 0 the measured work register is independent of H. Average
the support directly, without introducing a recording step. -/
private theorem zero_queries {X Y V : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty Y] [Fintype V] (prover : Qrom.Prover X Y V) (perm : Y → Equiv.Perm Y)
    (event : V → (X → Y) → Prop) {δ : ℝ} (rate : ∀ w, FractionLE (event w) δ) :
    Qrom.probability prover perm 0 event ≤ δ := by
  let ψ := prover.step 0 prover.init
  have unit : (∑ a, ‖ψ a‖^2) = 1 :=
    ((prover.unitary 0).preserve_sqNorm prover.init).trans prover.norm
  have bound (a : X × Y × V) :
      ∑ H : X → Y, ‖proj (fun s => event s.2.2 H) ψ a‖^2 ≤
        (δ * Fintype.card (X → Y)) * ‖ψ a‖^2 := by
    calc
      _ = ∑ _H ∈ Finset.univ.filter (event a.2.2), ‖ψ a‖^2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun H _ => ?_
        by_cases ok : event a.2.2 H <;> simp [proj, ok]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (rate _).card_filter_le (sq_nonneg _)
  simp only [Qrom.probability, runWithOracle, measProb, sqNorm]
  rw [Finset.sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => bound a))
    (by positivity)) ?_
  rw [← Finset.mul_sum, unit, mul_one]
  have hp : (0 : ℝ) < Fintype.card (X → Y) := by positivity
  exact le_of_eq (by field_simp)

private theorem zero_marked {X Y V : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty Y] [Fintype V] (prover : Qrom.Prover X Y V) (perm : Y → Equiv.Perm Y)
    (event : V → (X → Y) → Prop) (key : V → X) (mark : X → Y → Prop)
    {δ : ℝ} (rate : ∀ x, FractionLE (mark x) δ)
    (witness : ∀ v H, event v H → mark (key v) (H (key v))) :
    Qrom.probability prover perm 0 event ≤ δ := by
  refine zero_queries prover perm event fun v => ?_
  exact ((rate (key v)).comap (Balanced.eval (key v))).mono_left (witness v)

/-- A nonvacuous comparison baseline when the prover makes zero queries.
Even here, acceptance and the exact successful branch remain in the event. -/
theorem root_half_no_queries (half : Fin q) (hh : half+half = 1) :
    Qrom.probability A op 0 (onAccept p tries frame (rootGap p tries cap)) ≤ 1/2 := by
  exact zero_marked A op _ (fun out => rootKey p tries (frame out)) _
    (rootMark_rate p tries cap (1/2) (by norm_num))
    (root_half_marked p tries cap frame half hh)

end NoQueries

section Source

/-- The root branch can authenticate two different paths, or its
support can exceed the chosen threshold. Charge these outputs jointly
with the actual missing-source and successful-branch events. -/
def rootResidual (δ : ℝ) (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  let st := rootStatement cap f a
  branchSuccess p tries cap f a H ∧ ¬sourceExists p st ∧
    (RootBatch.pathConflict p st ∨ ¬rootSupport p st δ)

def missingSource (f : Qrom.Frame q) (a : Opening q) (_ : Key p tries → Word) : Prop :=
  ¬sourceExists p (rootStatement cap f a)

def conflictGap (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word) : Prop :=
  let st := rootStatement cap f a
  branchSuccess p tries cap f a H ∧ ¬sourceExists p st ∧ RootBatch.pathConflict p st

omit [Fintype W] in
private theorem split_source (δ : ℝ) (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (missingSource p tries cap) out H) :
    onAccept p tries frame (fun f a G => ¬branchSuccess p tries cap f a G) out H ∨
      (onAccept p tries frame (rootResidual p tries cap δ) out H ∨
       onAccept p tries frame (smallRootGap p tries cap δ) out H) := by
  obtain ⟨acc,a,enc,miss⟩ := h
  by_cases good : branchSuccess p tries cap (frame out) a H
  · right
    let st := rootStatement cap (frame out) a
    by_cases unique : RootBatch.pathConflict p st
    · exact Or.inl ⟨acc,a,enc,good,miss,Or.inl unique⟩
    by_cases small : rootSupport p st δ
    · exact Or.inr ⟨acc,a,enc,⟨good,miss,unique⟩,small⟩
    · exact Or.inl ⟨acc,a,enc,good,miss,Or.inr small⟩
  · exact Or.inl ⟨acc,a,enc,good⟩

omit [Fintype W] in
private theorem split_half (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (missingSource p tries cap) out H) :
    onAccept p tries frame (fun f a G => ¬branchSuccess p tries cap f a G) out H ∨
      (onAccept p tries frame (conflictGap p tries cap) out H ∨
       onAccept p tries frame (rootGap p tries cap) out H) := by
  obtain ⟨acc,a,enc,miss⟩ := h
  by_cases good : branchSuccess p tries cap (frame out) a H
  · right
    by_cases conflict : RootBatch.pathConflict p (rootStatement cap (frame out) a)
    · exact Or.inl ⟨acc,a,enc,good,miss,conflict⟩
    · exact Or.inr ⟨acc,a,enc,good,miss,conflict⟩
  · exact Or.inl ⟨acc,a,enc,good⟩

variable (hq : 2 < q) (half third : Fin q) (hhalf : half+half = 1)
  (hthird : third+third+third = 1)

include hop x₀ hq hhalf hthird in
/-- Failure of weak source existence for the original verifier. This
leaves both the earlier branch residual and the root residual explicit.
There is no extra verifier check or conditioned prover in this game. -/
theorem source_bound (prime : Nat.Prime q) (δ : ℝ) (hδ : 0 ≤ δ) :
    Qrom.probability A op Q (onAccept p tries frame (missingSource p tries cap)) ≤
      Qrom.probability A op Q (onAccept p tries frame (branchResidual p tries cap)) +
        algebraicError p Q +
      (Qrom.probability A op Q (onAccept p tries frame (rootResidual p tries cap δ)) +
        rootError Q δ) := by
  refine (Qrom.probability_split A op Q _ _ _
    (split_source p tries cap frame δ)).trans ?_
  refine add_le_add (branch_bound p tries frame cap hq half third hhalf hthird prime A op hop x₀ Q)
    ((Qrom.probability_split A op Q _ _ _ (fun _ _ h => h)).trans ?_)
  exact add_le_add le_rfl (small_root_bound p tries cap frame A op hop x₀ Q δ hδ)

include hop x₀ hq hhalf hthird in
/-- The half-support specialization charges only path conflicts on the
root side. The zero-query case uses direct averaging. With any adversary
queries the recording term alone is at least 32. -/
theorem source_half_bound (prime : Nat.Prime q) :
    Qrom.probability A op Q (onAccept p tries frame (missingSource p tries cap)) ≤
      Qrom.probability A op Q (onAccept p tries frame (branchResidual p tries cap)) +
        algebraicError p Q +
      (Qrom.probability A op Q (onAccept p tries frame (conflictGap p tries cap)) +
        if Q = 0 then 1/2 else rootError Q (1/2)) := by
  refine (Qrom.probability_split A op Q _ _ _
    (split_half p tries cap frame)).trans ?_
  refine add_le_add (branch_bound p tries frame cap hq half third hhalf hthird prime A op hop x₀ Q)
    ((Qrom.probability_split A op Q _ _ _ (fun _ _ h => h)).trans (add_le_add le_rfl ?_))
  split
  · next he =>
    subst Q
    exact root_half_no_queries p tries cap frame A op half hhalf
  · exact root_half_bound p tries cap frame A op hop x₀ Q half hhalf

end Source

end Cryptix.CertiAkita.OracleReplay.Tagged
