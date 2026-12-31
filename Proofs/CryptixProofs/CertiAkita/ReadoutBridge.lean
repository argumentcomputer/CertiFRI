import CryptixProofs.CertiAkita.InteractiveBytes

/-!
# From a single accepted-response measurement to the extraction tape

The state after a measured prefix and the next acceptance test carries
the joint probability of those successes. A normalized copy of its
mathematical description is used to define a single readout comparison.
The experiment itself requires one workspace and reversible response
operations. No rejected branch is retried.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Strategy

open scoped Classical

variable {S C A : Type} [Fintype S] (U : Strategy S C A) (V : C → A → Prop)

theorem accept_smul (c : C) (z : ℂ) (x : State S) :
    U.accept V c (z • x) = z • U.accept V c x := by
  apply (U.act c).injective
  simp only [accept, map_smul, LinearIsometryEquiv.apply_symm_apply]
  ext i
  change (if V c (U.read c i) then z * U.act c x i else 0) =
    z * (if V c (U.read c i) then U.act c x i else 0)
  split <;> simp

theorem record_smul (c : C) (a : A) (z : ℂ) (x : State S) :
    U.record V c a (z • x) = z • U.record V c a x := by
  apply (U.act c).injective
  simp only [record, map_smul, LinearIsometryEquiv.apply_symm_apply]
  ext i
  let P : S → Prop := fun j => V c a ∧ U.read c j = a
  let _ : Decidable (P i) := Classical.propDecidable _
  change (if P i then z * U.act c x i else 0) =
    z * (if P i then U.act c x i else 0)
  split <;> simp

theorem coherent_smul (cs : List C) (z : ℂ) (x : State S) :
    U.coherent V cs (z • x) = z • U.coherent V cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    change U.coherent V cs (U.accept V c (z • x)) =
      z • U.coherent V cs (U.accept V c x)
    rw [accept_smul, ih]

theorem accept_twice (c : C) (x : State S) :
    U.accept V c (U.accept V c x) = U.accept V c x := by
  apply (U.act c).injective
  simp only [accept, LinearIsometryEquiv.apply_symm_apply]
  ext i
  change (if V c (U.read c i) then (if V c (U.read c i) then U.act c x i else 0) else 0) =
    (if V c (U.read c i) then U.act c x i else 0)
  split <;> simp_all

theorem record_accept (c : C) (a : A) (x : State S) :
    U.record V c a (U.accept V c x) = U.record V c a x := by
  apply (U.act c).injective
  simp only [accept, record, LinearIsometryEquiv.apply_symm_apply]
  ext i
  let P : S → Prop := fun j => V c a ∧ U.read c j = a
  let _ : Decidable (P i) := Classical.propDecidable _
  change (if P i then
    (if V c (U.read c i) then U.act c x i else 0) else 0) =
    (if P i then U.act c x i else 0)
  by_cases h : P i
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨hv,he⟩ := h
    simp [he,hv]
  · rw [ite_eq_right h, ite_eq_right h]

/-- A zero-weight branch contributes zero without any postselection. -/
def unitBranch (x : State S) := (‖x‖ : ℂ)⁻¹ • x

theorem unitBranch_norm {x : State S} (hx : x ≠ 0) : ‖unitBranch x‖ ^ 2 = 1 := by
  rw [unitBranch, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_pow]

theorem accept_unitBranch (c : C) (x : State S) :
    U.accept V c (unitBranch (U.accept V c x)) = unitBranch (U.accept V c x) := by
  rw [unitBranch, accept_smul, accept_twice]

variable [Fintype A]

/-- Signed change in the suffix success probability due to recording
the current response. The input state has already passed the current
acceptance test. No assumption is made about the number of accepted labels. -/
def readoutDelta (c : C) (suffix : List C) (y : State S) : ℝ :=
  ‖U.coherent V suffix y‖ ^ 2 - ∑ a, ‖U.coherent V suffix (U.record V c a y)‖ ^ 2

def SingleReadout (c : C) (suffix : List C) (ε : ℝ) : Prop :=
  ∀ y : State S, ‖y‖ ^ 2 = 1 → U.accept V c y = y → |U.readoutDelta V c suffix y| ≤ ε

theorem readoutDelta_scale (c : C) (suffix : List C) (y : State S) :
    U.readoutDelta V c suffix y =
      ‖y‖ ^ 2 * U.readoutDelta V c suffix (unitBranch y) := by
  by_cases hy : y = 0
  · simp [hy, readoutDelta]
  have hs : y = (‖y‖ : ℂ) • unitBranch y := by
    have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    rw [unitBranch, smul_smul, mul_inv_cancel₀ hn, one_smul]
  conv => lhs; rw [hs]
  simp only [readoutDelta, record_smul, coherent_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), mul_pow, mul_sub, Finset.mul_sum]

variable {n : ℕ} (cs : Fin (n+1) → C) (x : State S)

/-- The first k measured probes, followed by one acceptance-bit test. -/
def acceptedBranch {k : ℕ} (hk : k ≤ n) (a : Fin k → A) : State S :=
  U.accept V (cs ⟨k,Nat.lt_succ_of_le hk⟩)
    (U.path V (fun i : Fin k => cs ⟨i.val,by omega⟩) a x)

theorem acceptedBranch_mass {k : ℕ} (hk : k ≤ n) :
    (∑ a, ‖U.acceptedBranch V cs x hk a‖ ^ 2) =
      U.mass V (fun i : Fin (k+1) => cs ⟨i.val,by omega⟩) x := by
  induction k generalizing n x with
  | zero =>
    rw [mass_one, Fintype.sum_unique]
    rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mass_succ, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => A)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      let rest := fun i : Fin (n+1) => cs i.succ
      refine Eq.trans ?_ (ih rest (U.record V (cs 0) a x) (Nat.le_of_succ_le_succ hk))
      refine Finset.sum_congr rfl fun as _ => ?_
      change ‖U.acceptedBranch V cs x hk (Fin.cons a as)‖ ^ 2 = _
      rw [acceptedBranch, path]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl

/-- Each hybrid difference is a signed mixture of single measurement
comparisons. The weight includes passage of the challenge being read. -/
theorem hybrid_difference {k : ℕ} (hk : k ≤ n) :
    U.hybrid V k cs x - U.hybrid V (k+1) cs x =
      ∑ a, U.readoutDelta V (cs ⟨k,Nat.lt_succ_of_le hk⟩) ((List.ofFn cs).drop (k+1))
        (U.acceptedBranch V cs x hk a) := by
  induction k generalizing n x with
  | zero =>
    rw [Fintype.sum_unique, hybrid_start, hybrid, List.ofFn_succ, List.drop_succ_cons]
    simp only [hybrid_start, readoutDelta, acceptedBranch, path, record_accept]
    rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [hybrid, hybrid, ← Finset.sum_sub_distrib,
        ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => A)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih _ _ (Nat.le_of_succ_le_succ hk)]
      refine Finset.sum_congr rfl fun as _ => ?_
      change _ = U.readoutDelta V _ _ (U.acceptedBranch V cs x hk (Fin.cons a as))
      rw [List.ofFn_succ (f := cs), List.drop_succ_cons, acceptedBranch, acceptedBranch, path]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl

/-- Equivalently each nonzero branch contributes its acceptance
probability times the difference seen on a unit postselected state. -/
theorem normalized_difference {k : ℕ} (hk : k ≤ n) :
    U.hybrid V k cs x - U.hybrid V (k+1) cs x =
      ∑ a, ‖U.acceptedBranch V cs x hk a‖ ^ 2 *
        U.readoutDelta V (cs ⟨k,Nat.lt_succ_of_le hk⟩) ((List.ofFn cs).drop (k+1))
          (unitBranch (U.acceptedBranch V cs x hk a)) := by
  rw [hybrid_difference U V cs x hk]
  exact Finset.sum_congr rfl fun _ _ => U.readoutDelta_scale V _ _ _

/-- A single accepted-state comparison suffices at a tape position. A
low probability of reaching that position reduces the loss proportionally. -/
theorem tapeGap_readout {k : ℕ} (hk : k ≤ n) {ε : ℝ}
    (h : U.SingleReadout V (cs ⟨k,Nat.lt_succ_of_le hk⟩)
      ((List.ofFn cs).drop (k+1)) ε) :
    U.tapeGap V cs x k ≤
      ε * U.mass V (fun i : Fin (k+1) => cs ⟨i.val,by omega⟩) x := by
  rw [tapeGap, normalized_difference U V cs x hk, ← acceptedBranch_mass U V cs x hk,
    Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro a _
  by_cases hz : U.acceptedBranch V cs x hk a = 0
  · simp [hz]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm ε]
  exact mul_le_mul_of_nonneg_left
    (h _ (unitBranch_norm hz) (U.accept_unitBranch V _ _)) (sq_nonneg _)

/-- A per-position comparison bound only has to hold for positions
before the final probe. -/
def TapeReadout (ε : ℝ) : Prop :=
  ∀ k (hk : k < n), U.SingleReadout V (cs ⟨k,by omega⟩)
    ((List.ofFn cs).drop (k+1)) ε

/-- There are n potentially disturbing measurements on n+1 probes.
No alphabet-size factor or inverse postselection probability appears. -/
theorem total_readout (hx : ‖x‖ ^ 2 = 1) {ε : ℝ}
    (he : 0 ≤ ε) (h : U.TapeReadout V cs ε) :
    ∑ k ∈ Finset.range n, U.tapeGap V cs x k ≤ (n : ℝ) * ε := by
  calc
    _ ≤ ∑ _ ∈ Finset.range n, ε := by
      apply Finset.sum_le_sum
      intro k hk
      have lt := Finset.mem_range.mp hk
      exact (tapeGap_readout U V cs x lt.le (h k lt)).trans
        (mul_le_of_le_one_right he ((U.mass_le V _ x).trans_eq hx))
    _ = _ := by simp

/-- A readout compatible with every later acceptance projector. -/
def Compatible (c : C) (suffix : List C) : Prop :=
  ∀ d ∈ suffix, ∀ a y,
    U.record V c a (U.accept V d y) = U.accept V d (U.record V c a y)

omit [Fintype A] in
theorem record_coherent (c : C) (suffix : List C) (h : U.Compatible V c suffix)
    (a : A) (y : State S) :
    U.record V c a (U.coherent V suffix y) = U.coherent V suffix (U.record V c a y) := by
  induction suffix generalizing y with
  | nil => rfl
  | cons d ds ih =>
    change U.record V c a (U.coherent V ds (U.accept V d y)) =
      U.coherent V ds (U.accept V d (U.record V c a y))
    rw [ih (fun e he => h e (List.mem_cons_of_mem _ he)), h d List.mem_cons_self]

/-- Commutation is sufficient for measuring a response to be free,
even if a superposition contains many different accepted labels. -/
theorem compatible_readout (c : C) (suffix : List C) (h : U.Compatible V c suffix) :
    U.SingleReadout V c suffix 0 := by
  intro y _ ok
  have hf : U.accept V c (U.coherent V suffix y) = U.coherent V suffix y := by
    rw [← record_sum]
    simp only [record_coherent _ _ _ _ h]
    rw [← coherent_sum, record_sum, ok]
  unfold readoutDelta
  simp only [← record_coherent _ _ _ _ h, record_sq, hf, sub_self, abs_zero, le_refl]

omit [Fintype A] in
/-- If all response operations use a common unitary, the classical
readout may still depend arbitrarily on each challenge. -/
theorem common_basis (basis : ∀ c d, U.act c = U.act d) (c : C) (suffix : List C) :
    U.Compatible V c suffix := by
  intro d _ a y
  apply (U.act c).injective
  simp only [accept, record, ← basis c d, LinearIsometryEquiv.apply_symm_apply]
  ext i
  let P : S → Prop := fun j => V c a ∧ U.read c j = a
  let _ : Decidable (P i) := Classical.propDecidable _
  change (if P i then (if V d (U.read d i) then U.act c y i else 0) else 0) =
    (if V d (U.read d i) then (if P i then U.act c y i else 0) else 0)
  split_ifs <;> rfl

theorem common_basis_tape (basis : ∀ c d, U.act c = U.act d) :
    U.TapeReadout V cs 0 := fun _ _ =>
  U.compatible_readout V _ _ (U.common_basis V basis _ _)


omit [Fintype A] in
theorem coherent_contract (suffix : List C) :
    ‖U.coherent V suffix x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction suffix generalizing x with
  | nil => exact le_rfl
  | cons c cs ih =>
    exact (ih (U.accept V c x)).trans (U.accept_le V c x)

/-- Measure the first i responses. On the next call, either read the
answer or retain only the acceptance bit. All remaining calls test just
the acceptance bit. The discriminator outputs one iff every test passes.
The recorded answers on the distinguished call are discarded. -/
def responseTest (i : Fin n) (read : Bool) : ℝ :=
  let c := cs i.castSucc
  let suffix := (List.ofFn cs).drop (i.val+1)
  ∑ a : Fin i.val → A,
    let y := U.path V (fun j : Fin i.val => cs ⟨j.val,by omega⟩) a x
    if read then ∑ b, ‖U.coherent V suffix (U.record V c b y)‖ ^ 2
    else ‖U.coherent V suffix (U.accept V c y)‖ ^ 2

theorem responseTest_bounds (i : Fin n) (read : Bool) :
    0 ≤ U.responseTest V cs x i read ∧ U.responseTest V cs x i read ≤ ‖x‖ ^ 2 := by
  unfold responseTest
  dsimp only
  constructor
  · refine Finset.sum_nonneg fun a _ => ?_
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact sq_nonneg _
  · refine le_trans ?_ (U.mass_le V (fun j : Fin i.val => cs ⟨j.val,by omega⟩) x)
    apply Finset.sum_le_sum
    intro a _
    split
    · refine le_trans (Finset.sum_le_sum fun _ _ => U.coherent_contract V _ _) ?_
      rw [record_sq]
      exact U.accept_le V _ _
    · exact (U.coherent_contract V _ _).trans (U.accept_le V _ _)

theorem responseTest_difference (i : Fin n) :
    U.responseTest V cs x i false - U.responseTest V cs x i true =
      U.hybrid V i.val cs x - U.hybrid V (i.val+1) cs x := by
  rw [hybrid_difference U V cs x i.isLt.le]
  simp only [responseTest, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_sub_distrib,
    readoutDelta, acceptedBranch, record_accept]
  rfl

/-- Choose the distinguishing call uniformly among the n positions
before the last. With a single probe the experiment always outputs zero. -/
def oneReadout (read : Bool) : ℝ := (∑ i, U.responseTest V cs x i read) / n

theorem oneReadout_bounds (read : Bool) (hx : ‖x‖ ^ 2 = 1) :
    0 ≤ U.oneReadout V cs x read ∧ U.oneReadout V cs x read ≤ 1 := by
  unfold oneReadout
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
    (U.responseTest_bounds V cs x i read).1) (Nat.cast_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ) < n), one_mul]
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => U.responseTest V cs x i read) 1
    (fun i _ => (U.responseTest_bounds V cs x i read).2.trans_eq hx)

/-- The exact signed reduction uses only one readout game. A bound on
the averaged game suffices without postselection or a worst-case
assumption on every normalized conditional state. -/
theorem oneReadout_difference :
    ‖U.coherent V (List.ofFn cs) x‖ ^ 2 - U.mass V cs x =
      (n : ℝ) * (U.oneReadout V cs x false - U.oneReadout V cs x true) := by
  have h : (∑ i, U.responseTest V cs x i false) - (∑ i, U.responseTest V cs x i true) =
      ‖U.coherent V (List.ofFn cs) x‖ ^ 2 - U.mass V cs x := by
    let f := fun k => U.hybrid V k cs x
    rw [← Finset.sum_sub_distrib]
    simp_rw [responseTest_difference]
    rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)) n, Finset.sum_range_sub']
    exact congrArg₂ (· - ·) (U.hybrid_start V cs x) (U.hybrid_end V cs x)
  rw [oneReadout, oneReadout, ← sub_div, ← h]
  by_cases hn : n = 0
  · subst n
    simp
  exact (mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)).symm

theorem oneReadout_le :
    (n : ℝ) * |U.oneReadout V cs x false - U.oneReadout V cs x true| ≤
      ∑ k ∈ Finset.range n, U.tapeGap V cs x k := by
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ ↑n), ← abs_mul,
    ← oneReadout_difference]
  let f := fun k => U.hybrid V k cs x
  have eq : (∑ k ∈ Finset.range n, (f k - f (k+1))) =
      ‖U.coherent V (List.ofFn cs) x‖ ^ 2 - U.mass V cs x := by
    rw [Finset.sum_range_sub']
    exact congrArg₂ (· - ·) (U.hybrid_start V cs x) (U.hybrid_end V cs x)
  rw [← eq]
  exact Finset.abs_sum_le_sum_abs _ _

theorem common_basis_equal (basis : ∀ c d, U.act c = U.act d) :
    U.oneReadout V cs x false = U.oneReadout V cs x true := by
  apply congrArg (fun r : ℝ => r / (n : ℝ))
  refine Finset.sum_congr rfl fun i _ => sub_eq_zero.mp ?_
  rw [responseTest_difference]
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  simpa only [tapeGap, zero_mul] using U.tapeGap_readout V cs x i.isLt.le
    (U.common_basis_tape V cs basis i.val i.isLt)

end Cryptix.CertiAkita.Quantum.Strategy

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q) (seed : Challenge p) (st : Statement q)
  {S : Type} [Fintype S] (U : Strategy S (Coins q) (Packet p)) (x : State S)
  (half third : Fin q)

/-- Apply the general single-state bound to every nonterminal probe of
the actual byte verifier. The compatibility of the recorded histories
remains a separate term. -/
theorem wire_extraction_readout (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1)
    {ε : ℝ} (he : 0 ≤ ε) (h : U.TapeReadout (wireTest p st) (probes p seed) ε) :
    U.tapeBase (wireTest p st) (probes p seed) x - N p * ε -
      incompatible p seed st U x half ≤ opens p seed st U x half := by
  refine le_trans ?_ (wire_extraction p seed st U x half third hx hq hhalf hthird)
  exact sub_le_sub_right (sub_le_sub_left (U.total_readout _ _ _ hx he h) _) _

/-- The normalized state may be a superposition and the readout may
depend on all verifier coins. A common response basis suffices for
exactly zero measurement loss. -/
theorem wire_extraction_common_basis (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1)
    (basis : ∀ c d, U.act c = U.act d) :
    U.tapeBase (wireTest p st) (probes p seed) x -
      incompatible p seed st U x half ≤ opens p seed st U x half := by
  simpa only [mul_zero, sub_zero] using
    wire_extraction_readout p seed st U x half third hx hq hhalf hthird
      le_rfl (U.common_basis_tape _ _ basis)

/-- Absolute advantage on the real prefixes of the byte verifier. This is
one experiment with a uniform random readout location. Its two games
have identical reversible calls and differ by one response measurement. -/
def wireAdvantage : ℝ :=
  |U.oneReadout (wireTest p st) (probes p seed) x false -
    U.oneReadout (wireTest p st) (probes p seed) x true|

theorem wire_extraction_game (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    U.tapeBase (wireTest p st) (probes p seed) x -
      N p * wireAdvantage p seed st U x -
      incompatible p seed st U x half ≤ opens p seed st U x half := by
  have cover := covers p seed st (schedule p) (parse p) U x half third hq hhalf hthird
  unfold recoveredMass issueMass at cover
  rw [check_eq_wire] at cover
  rw [sub_le_iff_le_add]
  refine le_trans ?_ cover
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_trans (sub_le_sub_right (U.tapeBase_le _ _ _ hx) _) ?_
  rw [probes, U.oneReadout_difference]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)

theorem wireAdvantage_bounds (hx : ‖x‖ ^ 2 = 1) :
    0 ≤ wireAdvantage p seed st U x ∧ wireAdvantage p seed st U x ≤ 1 := by
  have a := U.oneReadout_bounds (wireTest p st) (probes p seed) x false hx
  have b := U.oneReadout_bounds (wireTest p st) (probes p seed) x true hx
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem wireAdvantage_common_basis (basis : ∀ c d, U.act c = U.act d) :
    wireAdvantage p seed st U x = 0 := by
  rw [wireAdvantage, U.common_basis_equal _ _ _ basis, sub_self, abs_zero]

end Cryptix.CertiAkita.Quantum.Transcript
