import CryptixProofs.CertiFRI.P3.HonestRunIdealSample

/-!
# The ideal part of the bound of the honest run

For every Merkle oracle `GM`, the honest runs `honestRunC` (pinned) and `honestRunUC` (unpinned)
return `false` without a collision of the transcript with probability at most `idealPinned` and
`idealUnpinned` (`honestRunC_ideal`, `honestRunUC_ideal`): the hypothesis `HonestRunIdealBound` of
the final theorems of `P3/HonestRunBound.lean`.

The run samples `z₀` (pinned only), `β`, `γ`, then for each shard `h`, from the state after `γ`
forked by the position `h`, `α_h` and `ζ_h`. Each sample is bounded by
`prob_sampleExt3C_bind_le`: under uniform words an element has weight `acceptProb 256 ^ 3`, at most
`1 / |K|`, and a failed sample costs at most `3 · rejectProb 256`.

* The prefix `z₀`, `β`, `γ` is one reader (`vZ`, `vB`, `vG`), so that a pending word left by `z₀`
  when the pinned message is empty is still read uniformly by `β`. Its expectation under uniform
  words is bounded in `eW_prefix_le` (pinned) and `eW_prefixU_le` (unpinned). The pair `(β, γ)`
  is bounded through the double sum of the lookup event, at most `|items| · |K|`.
* The shards (`prob_listC_le`): the forked state of shard `h` has input `I ++ bytes(h)`; the
  inputs of the other shards stay fresh during the run of shard `h` (`KP`), because their
  positions differ in the eight bytes of `h` for `h < p` (`shard_sep`).

The only hypotheses beyond those of `verifyBytesPinnedOf_complete_except` used here are the
runnable checks `pcsShapeOk` (the domains exist in the field) and `shardCountOk` (at most `p`
shards).
-/

namespace Cryptix.CertiFRI.P3.HonestRunIdeal

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound
  GoldilocksExt3 ChallengerUniform DigestWords

/-! ## Constants -/

theorem card_ext3_real :
    (Fintype.card GoldilocksExt3 : ℝ) = (Fintype.card Goldilocks : ℝ) ^ 3 := by
  rw [← Fintype.card_congr ext3Equiv, Fintype.card_prod, Fintype.card_prod]
  push_cast
  ring

theorem accE_mul_card : accE * Fintype.card GoldilocksExt3 ≤ 1 := by
  rw [card_ext3_real, accE, ← mul_pow]
  have h := acceptProb_mul_card_le ChallengerState.rejectionFuel
  have h0 : 0 ≤ acceptProb ChallengerState.rejectionFuel * Fintype.card Goldilocks :=
    mul_nonneg (acceptProb_nonneg _) (Nat.cast_nonneg _)
  calc (acceptProb ChallengerState.rejectionFuel * (Fintype.card Goldilocks : ℝ)) ^ 3
      ≤ 1 ^ 3 := pow_le_pow_left₀ h0 h 3
    _ = 1 := one_pow 3

theorem accE_le : accE ≤ 1 / Fintype.card Fp3Model := by
  rw [Fp3Model.card_fp3Model, Nat.cast_pow, accE, ← one_div_pow]
  exact pow_le_pow_left₀ (acceptProb_nonneg _) (acceptProb_le _) 3

theorem accE_mul_sum_add_le (u : GoldilocksExt3 → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    accE * ∑ c, (u c + k) ≤ accE * ∑ c, u c + k := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
  have : accE * (Fintype.card GoldilocksExt3 * k) ≤ k := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hk accE_mul_card
  linarith

/-! ## Counting bad challenges in the extension -/

open Classical in
theorem card_filter_toModel_le {P : Fp3Model → Prop} {n : ℕ}
    (h : FractionLE P (n / Fintype.card Fp3Model)) :
    ∑ c : GoldilocksExt3, (if P (starkModel.ext.toModel c) then (1 : ℝ) else 0) ≤ n := by
  classical
  obtain ⟨B, hB, hP⟩ := h
  have hcard : (Fintype.card Fp3Model : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_cancel₀ _ hcard] at hB
  rw [Finset.sum_boole]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn starkModel.ext.toModel
    (fun c hc => hP _ (Finset.mem_filter.mp hc).2) ?_)) hB
  exact fun a _ b _ hab => PinnedWalk.goldilocksExt3_toModel_injective hab

open Classical in
theorem sum_lookupBad_le (items : List (List Fp3Model)) :
    ∑ b : GoldilocksExt3, ∑ g : GoldilocksExt3,
      (if LookupBad items (starkModel.ext.toModel b) (starkModel.ext.toModel g)
        then (1 : ℝ) else 0) ≤ items.length * Fintype.card Fp3Model := by
  classical
  obtain ⟨B, hB, hP⟩ := fractionLE_lookupBad (K := Fp3Model) items
  have hcard : (Fintype.card Fp3Model : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hcard] at hB
  have e : (∑ b : GoldilocksExt3, ∑ g : GoldilocksExt3,
      (if LookupBad items (starkModel.ext.toModel b) (starkModel.ext.toModel g)
        then (1 : ℝ) else 0)) = ∑ p : GoldilocksExt3 × GoldilocksExt3,
      (if LookupBad items (starkModel.ext.toModel p.1) (starkModel.ext.toModel p.2)
        then (1 : ℝ) else 0) := (Fintype.sum_prod_type' _).symm
  rw [e, Finset.sum_boole]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun p : GoldilocksExt3 × GoldilocksExt3 =>
      (starkModel.ext.toModel p.1, starkModel.ext.toModel p.2))
    (fun p hp => hP _ (Finset.mem_filter.mp hp).2) ?_)) hB
  intro a _ b _ hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (PinnedWalk.goldilocksExt3_toModel_injective hab.1)
    (PinnedWalk.goldilocksExt3_toModel_injective hab.2)

theorem sum_map_range_real (g : ℕ → ℝ) :
    ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range_real g n,
      Finset.sum_range_succ]
    simp

/-! ## The prefix as one reader -/

/-- After `γ`: the tuple `(z₀, β, γ)`. -/
def vG (z b : GoldilocksExt3) :
    Option GoldilocksExt3 → Rd (Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3))
  | none => .done none
  | some g => .done (some (z, b, g))

/-- After `β`: absorb `β`, sample `γ`. -/
def vB (z : GoldilocksExt3) :
    Option GoldilocksExt3 → Rd (Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3))
  | none => .done none
  | some b => .absorb [.ext b] ((ext3Rd ChallengerState.rejectionFuel).bind (vG z b))

/-- After `z₀`: absorb the pinned message, sample `β`. -/
def vZ (pm : GoldilocksExt3 → List Obs) :
    Option GoldilocksExt3 → Rd (Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3))
  | none => .done none
  | some z => .absorb (pm z) ((ext3Rd ChallengerState.rejectionFuel).bind (vB z))

/-- The bound after the prefix: one for a failed sample, otherwise the indicators of a bad `z₀`
and of a bad pair `(β, γ)`, plus the bound `R` of the shards. -/
def fP (i0 : GoldilocksExt3 → ℝ) (iL : GoldilocksExt3 → GoldilocksExt3 → ℝ) (R : ℝ) :
    Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3) → ℝ
  | none => 1
  | some (z, b, g) => i0 z + iL b g + R

theorem eW_bind_ext3_le {β : Type} (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) (V : Option GoldilocksExt3 → Rd β)
    (hV : eW f (V none) ≤ 1) :
    eW f ((ext3Rd ChallengerState.rejectionFuel).bind V) ≤
      accE * ∑ c, eW f (V (some c)) + 3 * rejE := by
  rw [eW_bind]
  exact eW_ext3Rd_le (fun o => eW f (V o)) (fun c => eW_nonneg hf _) (eW_nonneg hf _) hV _

theorem fP_nonneg {i0 : GoldilocksExt3 → ℝ} {iL : GoldilocksExt3 → GoldilocksExt3 → ℝ} {R : ℝ}
    (h0 : ∀ z, 0 ≤ i0 z) (hL : ∀ b g, 0 ≤ iL b g) (hR : 0 ≤ R) : ∀ o, 0 ≤ fP i0 iL R o
  | none => zero_le_one
  | some (z, b, g) => add_nonneg (add_nonneg (h0 z) (hL b g)) hR

theorem eW_vG_le {i0 : GoldilocksExt3 → ℝ} {iL : GoldilocksExt3 → GoldilocksExt3 → ℝ} {R : ℝ}
    (h0 : ∀ z, 0 ≤ i0 z) (hL : ∀ b g, 0 ≤ iL b g) (hR : 0 ≤ R) (z b : GoldilocksExt3) :
    eW (fP i0 iL R) ((ext3Rd ChallengerState.rejectionFuel).bind (vG z b)) ≤
      accE * ∑ g, iL b g + (i0 z + R) + 3 * rejE := by
  refine (eW_bind_ext3_le _ (fP_nonneg h0 hL hR) _ le_rfl).trans ?_
  have hs : ∑ g, eW (fP i0 iL R) (vG z b (some g)) = ∑ g, (iL b g + (i0 z + R)) :=
    Finset.sum_congr rfl fun g _ => by show i0 z + iL b g + R = _; ring
  rw [hs]
  linarith [accE_mul_sum_add_le (fun g => iL b g) (add_nonneg (h0 z) hR)]

theorem eW_vB_le {i0 : GoldilocksExt3 → ℝ} {iL : GoldilocksExt3 → GoldilocksExt3 → ℝ} {R : ℝ}
    (h0 : ∀ z, 0 ≤ i0 z) (hL : ∀ b g, 0 ≤ iL b g) (hR : 0 ≤ R) (z : GoldilocksExt3) :
    eW (fP i0 iL R) ((ext3Rd ChallengerState.rejectionFuel).bind (vB z)) ≤
      accE ^ 2 * ∑ b, ∑ g, iL b g + (i0 z + R) + 6 * rejE := by
  refine (eW_bind_ext3_le _ (fP_nonneg h0 hL hR) _ le_rfl).trans ?_
  have hb : ∀ b, eW (fP i0 iL R) (vB z (some b)) ≤
      accE * ∑ g, iL b g + (i0 z + R + 3 * rejE) := fun b => by
    show eW _ ((ext3Rd _).bind (vG z b)) ≤ _
    linarith [eW_vG_le h0 hL hR z b]
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hb b
  have hk : 0 ≤ i0 z + R + 3 * rejE := by linarith [h0 z, rejE_nonneg]
  have h1 := accE_mul_sum_add_le (fun b => accE * ∑ g, iL b g) hk
  have h2 : accE * ∑ b, eW (fP i0 iL R) (vB z (some b)) ≤
      accE * ∑ b, (accE * ∑ g, iL b g + (i0 z + R + 3 * rejE)) :=
    mul_le_mul_of_nonneg_left hsum accE_nonneg
  simp only [← Finset.mul_sum] at h1
  linarith

theorem eW_prefix_le {i0 : GoldilocksExt3 → ℝ} {iL : GoldilocksExt3 → GoldilocksExt3 → ℝ} {R : ℝ}
    (h0 : ∀ z, 0 ≤ i0 z) (hL : ∀ b g, 0 ≤ iL b g) (hR : 0 ≤ R) (pm : GoldilocksExt3 → List Obs) :
    eW (fP i0 iL R) ((ext3Rd ChallengerState.rejectionFuel).bind (vZ pm)) ≤
      accE * ∑ z, i0 z + accE ^ 2 * ∑ b, ∑ g, iL b g + R + 9 * rejE := by
  refine (eW_bind_ext3_le _ (fP_nonneg h0 hL hR) _ le_rfl).trans ?_
  have hz : ∀ z, eW (fP i0 iL R) (vZ pm (some z)) ≤
      i0 z + (accE ^ 2 * ∑ b, ∑ g, iL b g + R + 6 * rejE) := fun z => by
    show eW _ ((ext3Rd _).bind (vB z)) ≤ _
    linarith [eW_vB_le h0 hL hR z]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz z
  have hL0 : 0 ≤ ∑ b, ∑ g, iL b g := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun g _ => hL b g
  have hk : 0 ≤ accE ^ 2 * ∑ b, ∑ g, iL b g + R + 6 * rejE := by
    have := rejE_nonneg
    positivity
  have h1 := accE_mul_sum_add_le i0 hk
  have h2 : accE * ∑ z, eW (fP i0 iL R) (vZ pm (some z)) ≤
      accE * ∑ z, (i0 z + (accE ^ 2 * ∑ b, ∑ g, iL b g + R + 6 * rejE)) :=
    mul_le_mul_of_nonneg_left hsum accE_nonneg
  linarith

/-- After `γ` without pinning: the pair `(β, γ)`. -/
def vGU (b : GoldilocksExt3) :
    Option GoldilocksExt3 → Rd (Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3))
  | none => .done none
  | some g => .done (some (0, b, g))

/-- After `β` without pinning: absorb `β`, sample `γ`. -/
def vBU : Option GoldilocksExt3 → Rd (Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3))
  | none => .done none
  | some b => .absorb [.ext b] ((ext3Rd ChallengerState.rejectionFuel).bind (vGU b))

theorem eW_prefixU_le {iL : GoldilocksExt3 → GoldilocksExt3 → ℝ} {R : ℝ}
    (hL : ∀ b g, 0 ≤ iL b g) (hR : 0 ≤ R) :
    eW (fP (fun _ => 0) iL R) ((ext3Rd ChallengerState.rejectionFuel).bind vBU) ≤
      accE ^ 2 * ∑ b, ∑ g, iL b g + R + 6 * rejE := by
  have h0 : ∀ z : GoldilocksExt3, (0 : ℝ) ≤ (fun _ => (0 : ℝ)) z := fun _ => le_rfl
  have hvB : (ext3Rd ChallengerState.rejectionFuel).bind vBU =
      (ext3Rd ChallengerState.rejectionFuel).bind (vB 0) := by
    congr 1
  rw [hvB]
  have := eW_vB_le h0 hL hR 0
  simpa only [zero_add] using this

/-! ## The shards -/

/-- The state from which shard `h` is run, forked from `B` by the position `h`. -/
def shardState (B : ChallengerState) (h : ℕ) : ChallengerState :=
  ChallengerState.observe3 B (observeNat h)

theorem shardState_input (B : ChallengerState) (h : ℕ) :
    (shardState B h).input =
      B.input ++ (fieldOfNat h : Goldilocks).pushBytes ByteArray.empty :=
  rfl

theorem bl_pushBytes_length (a : Goldilocks) : (bl (a.pushBytes ByteArray.empty)).length = 8 := by
  unfold bl
  rw [pushBytes_toList]
  rfl

/-- **Distinct shards are separated**: the input of shard `h'` is not a prefix of anything
hashed from shard `h`. -/
theorem shard_sep {S : ℕ} (hS : S ≤ Goldilocks.order) {h h' : ℕ} (hh : h < S) (hh' : h' < S)
    (hne : h ≠ h') (B : ChallengerState) (X : ByteArray) (u : List UInt8) :
    ¬ bl (shardState B h').input <+: bl ((shardState B h).input ++ X) ++ u := by
  intro hp
  rw [shardState_input, shardState_input, bl_append, bl_append, bl_append] at hp
  simp only [List.append_assoc, List.prefix_append_right_inj] at hp
  have hlen := bl_pushBytes_length (fieldOfNat h' : Goldilocks)
  have heq : bl ((fieldOfNat h' : Goldilocks).pushBytes ByteArray.empty) =
      bl ((fieldOfNat h : Goldilocks).pushBytes ByteArray.empty) := by
    rw [List.prefix_iff_eq_take.mp hp, hlen,
      List.take_left' (bl_pushBytes_length (fieldOfNat h : Goldilocks))]
  have hfe : (fieldOfNat h' : Goldilocks) = fieldOfNat h :=
    pushBytes_injective _ (bytes_eq_of_toList heq)
  have hobs : (observeNat h' : Obs) = observeNat h := congrArg Observation.base hfe
  exact hne (observeNat_shard_injective hS hh' hh hobs).symm

section Shards

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

open Classical in
/-- **One shard**: from the forked state of shard `h`, absorb its second message, sample `α`,
absorb its quotient commitment, sample `ζ`, and continue with `C ζ`. If the continuation is bounded
by `R` whenever `ζ ∉ Bad` and the inputs of the shards `hs` are still fresh, the whole is bounded
by `6 · rejectProb + acceptProb ^ 3 · |Bad| + R`. -/
theorem shard_step {γ' : Type} {S : ℕ} (hS : S ≤ Goldilocks.order) (B : ChallengerState)
    (h : ℕ) (hs : List ℕ) (msg : List Obs) (qt : GoldilocksExt3 → Digest)
    (Bad : Finset GoldilocksExt3) (R : ℝ) (hR : 0 ≤ R)
    (C : GoldilocksExt3 → OracleComp ByteAns γ') (E : γ' → Log ByteAns → Prop) (l : Log ByteAns)
    (hB : B.exhausted = false) (hDP : DP B) (hh : h < S) (hlt : ∀ h' ∈ hs, h' < S)
    (hnot : h ∉ hs) (hfresh : FreshP l (shardState B h).input)
    (hfresh' : ∀ h' ∈ hs, FreshP l (shardState B h').input)
    (hC : ∀ z l₂, z ∉ Bad → (∀ h' ∈ hs, FreshP l₂ (shardState B h').input) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (C z) l₂ ≤ R) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
        ((sampleExt3C (observeAll3 (shardState B h) msg)).bind fun a =>
          (sampleExt3C (ChallengerState.observe3 a.2 (.digest (qt a.1)))).bind fun z => C z.1) l ≤
      6 * rejE + accE * Bad.card + R := by
  have hshB : (shardState B h).exhausted = false := by
    rw [shardState, observe3_exhausted]; exact hB
  have hαex : (observeAll3 (shardState B h) msg).exhausted = false := by
    rw [observeAll3_exhausted]; exact hshB
  have hαo : (observeAll3 (shardState B h) msg).output = [] :=
    observeAll3_output_nil _ _ (observe3_output _ _)
  have hαfr : Fr l (observeAll3 (shardState B h) msg) := fr_observeAll3 hfresh msg
  let Q : ByteArray → Prop := fun P => ∃ h' ∈ hs, P = (shardState B h').input
  have hαk : ∀ P, Q P → KP l (observeAll3 (shardState B h) msg) P := by
    rintro P ⟨h', hh', rfl⟩
    obtain ⟨d₀, hd₀⟩ := hDP
    obtain ⟨X, hX⟩ := observeAll3_input msg (shardState B h)
    have hne : h ≠ h' := fun e => hnot (e ▸ hh')
    refine ⟨hfresh' h' hh', d₀, ?_, .inr ⟨?_, fun u => ?_⟩⟩
    · rw [shardState_input]; exact hd₀.trans (bl_prefix_append _ _)
    · rw [hX, shardState_input, ByteArray.append_assoc]; exact hd₀.trans (bl_prefix_append _ _)
    · rw [hX]
      exact shard_sep hS hh (hlt h' hh') hne B X u
  have hbound : accE * ∑ _c : GoldilocksExt3, (accE * Bad.card + R + 3 * rejE) + 3 * rejE ≤
      6 * rejE + accE * Bad.card + R := by
    have hk : 0 ≤ accE * Bad.card + R + 3 * rejE := by
      have := rejE_nonneg; have := accE_nonneg; positivity
    have := accE_mul_sum_add_le (fun _ => (0 : ℝ)) hk
    simp only [zero_add, Finset.sum_const_zero, mul_zero] at this
    linarith
  have hζbound : accE * ∑ z : GoldilocksExt3, ((if z ∈ Bad then (1 : ℝ) else 0) + R) +
      3 * rejE ≤ accE * Bad.card + R + 3 * rejE := by
    have h1 := accE_mul_sum_add_le (fun z => if z ∈ Bad then (1 : ℝ) else 0) hR
    have h2 : ∑ z : GoldilocksExt3, (if z ∈ Bad then (1 : ℝ) else 0) = Bad.card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [h2] at h1
    linarith
  refine le_trans (prob_sampleExt3C_bind_le_sum _ l hαex hαo hαfr _ E
    (fun _ => accE * Bad.card + R + 3 * rejE) (fun _ => by
      have := rejE_nonneg; have := accE_nonneg; positivity) ?_) hbound
  intro a s₁ l₁ hout₁ hbad₁ hex₁ _ hfr₁ _
  obtain ⟨-, hk₁⟩ := sampleExt3C_keeps Q hout₁ hbad₁ hαex (pendOk_of_output_nil hαo) hαfr hαk
  obtain ⟨-, -, hkp₁, -⟩ := hk₁ hex₁
  have hζex : (ChallengerState.observe3 s₁ (.digest (qt a))).exhausted = false := by
    rw [observe3_exhausted]; exact hex₁
  have hζo : (ChallengerState.observe3 s₁ (.digest (qt a))).output = [] := observe3_output _ _
  have hζfr : Fr l₁ (ChallengerState.observe3 s₁ (.digest (qt a))) :=
    fr_observeAll3 hfr₁ [.digest (qt a)]
  have hζk : ∀ P, Q P → KP l₁ (ChallengerState.observe3 s₁ (.digest (qt a))) P :=
    fun P hP => kp_observeAll3 (hkp₁ P hP) [.digest (qt a)]
  refine le_trans (prob_sampleExt3C_bind_le_sum _ l₁ hζex hζo hζfr (fun z => C z.1) E
    (fun z => (if z ∈ Bad then 1 else 0) + R)
    (fun z => add_nonneg (by split <;> norm_num) hR) ?_) hζbound
  intro z s₂ l₂ hout₂ hbad₂ _ _ _ _
  obtain ⟨hfresh₂, -⟩ := sampleExt3C_keeps Q hout₂ hbad₂ hζex (pendOk_of_output_nil hζo)
    hζfr hζk
  by_cases hz : z ∈ Bad
  · refine (prob_le_one _ _ _).trans ?_
    simp only [hz, ite_true]
    linarith
  · simp only [hz, ite_false, zero_add]
    exact hC z l₂ hz fun h' hh' => hfresh₂ _ ⟨h', hh', rfl⟩

open Classical in
/-- **The shards' points.** From a forked state whose shard inputs are fresh, the probability that
the point of some shard `hs[i]` lands in `Bad hs[i]` without collision is at most
`∑ (6 · rejectProb + acceptProb ^ 3 · |Bad h|)` over the shards. -/
theorem prob_listC_le (GM : DomainSep.KeyedInput → Digest) (B : ChallengerState)
    (β γ : GoldilocksExt3) (Bad : ℕ → Finset GoldilocksExt3) (hB : B.exhausted = false)
    (hDP : DP B) (hS : bw.shards.size ≤ Goldilocks.order) :
    ∀ (hs : List ℕ) (l : Log ByteAns), hs.Nodup → (∀ h ∈ hs, h < bw.shards.size) →
      (∀ h ∈ hs, FreshP l (shardState B h).input) →
      prob (fun zs l' => (∃ i < hs.length, zs.getD i 0 ∈ Bad (hs.getD i 0)) ∧ ¬ HasBad badQ l')
          (listC (shardZetaC sys T bw GM B β γ) hs) l ≤
        (hs.map fun h => 6 * rejE + accE * (Bad h).card).sum
  | [], l, _, _, _ => by
    show prob _ (OracleComp.pure []) l ≤ _
    rw [prob_pure, ite_eq_right (by simp)]
    simp
  | h :: hs, l, hnd, hlt, hfresh => by
    have hnd' := List.nodup_cons.mp hnd
    have hRrest0 : 0 ≤ (hs.map fun h => 6 * rejE + accE * (Bad h).card).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
        have := rejE_nonneg
        have := accE_nonneg
        positivity
    have hunfold : listC (shardZetaC sys T bw GM B β γ) (h :: hs) =
        (sampleExt3C (observeAll3 (shardState B h)
          (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ))).bind fun a =>
          (sampleExt3C (ChallengerState.observe3 a.2
            (.digest (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ a.1)))).bind
            fun z => (listC (shardZetaC sys T bw GM B β γ) hs).bind fun bs => .pure (z.1 :: bs) := by
      simp only [listC, shardZetaC, zetaC, OracleComp.bind_assoc, pure_bind]; rfl
    rw [hunfold, List.map_cons, List.sum_cons]
    refine shard_step hS B h hs _ _ (Bad h) _ hRrest0
      (fun z => (listC (shardZetaC sys T bw GM B β γ) hs).bind fun bs => .pure (z :: bs))
      (fun zs _ => ∃ i < (h :: hs).length, zs.getD i 0 ∈ Bad ((h :: hs).getD i 0)) l hB hDP
      (hlt h List.mem_cons_self) (fun h' hh' => hlt h' (List.mem_cons_of_mem _ hh')) hnd'.1
      (hfresh h List.mem_cons_self) (fun h' hh' => hfresh h' (List.mem_cons_of_mem _ hh')) ?_
    intro z l₂ hz hf₂
    rw [prob_bind_pure]
    have hlist := prob_listC_le GM B β γ Bad hB hDP hS hs l₂ hnd'.2
      (fun h' hh' => hlt h' (List.mem_cons_of_mem _ hh')) hf₂
    refine le_trans (prob_mono (fun bs l' hev => ?_) _ _) hlist
    refine ⟨?_, hev.2⟩
    obtain ⟨i, hi, hmem⟩ := hev.1
    rcases i with _ | i
    · exact absurd hmem hz
    · simp only [List.length_cons] at hi
      exact ⟨i, by omega, hmem⟩

open Classical in
/-- **After `γ`**: if a tuple whose points avoid the bad sets is good, the run after `γ` returns
`false` without collision with probability at most the shards' bound. -/
theorem prob_after_gamma (GM : DomainSep.KeyedInput → Digest) (s₃ : ChallengerState)
    (l₃ : Log ByteAns) (β γ : GoldilocksExt3) (Bad : ℕ → Finset GoldilocksExt3)
    (hex : s₃.exhausted = false) (hfr : Fr l₃ s₃) (hdp : DP s₃)
    (hS : bw.shards.size ≤ Goldilocks.order) (Good : List GoldilocksExt3 → Prop)
    (hgood : ∀ zs, ¬ Good zs → ∃ i < bw.shards.size, zs.getD i 0 ∈ Bad i) :
    prob (fun b l' => b = false ∧ ¬ HasBad badQ l')
        ((listC (shardZetaC sys T bw GM (ChallengerState.observe3 s₃ (.ext γ)) β γ)
          (List.range bw.shards.size)).bind fun zs => .pure (decide (Good zs))) l₃ ≤
      ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum := by
  have hBex : (ChallengerState.observe3 s₃ (.ext γ)).exhausted = false := by
    rw [observe3_exhausted]; exact hex
  have hBdp : DP (ChallengerState.observe3 s₃ (.ext γ)) := dP_observeAll3 hdp [.ext γ]
  have hfB : Fr l₃ (ChallengerState.observe3 s₃ (.ext γ)) := fr_observeAll3 hfr [.ext γ]
  have hlist := prob_listC_le sys T bw GM (ChallengerState.observe3 s₃ (.ext γ)) β γ Bad hBex hBdp
    hS (List.range bw.shards.size) l₃ List.nodup_range (fun h hh => List.mem_range.mp hh)
    fun h _ => freshP_of_prefix hfB (by rw [shardState_input]; exact bl_prefix_append _ _)
  rw [prob_bind_pure]
  refine le_trans (prob_mono (fun zs l' hev => ?_) _ _) hlist
  refine ⟨?_, hev.2⟩
  have hng : ¬ Good zs := fun hg => by simp [hg] at hev
  obtain ⟨i, hi, hmem⟩ := hgood zs hng
  have hr : (List.range bw.shards.size).getD i 0 = i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]
    rfl
  refine ⟨i, by rw [List.length_range]; exact hi, ?_⟩
  rw [hr]
  exact hmem

end Shards

/-! ## The honest runs -/

section Runs

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (key : Key)
  (bw : BatchWitness Goldilocks)

theorem preambleState_exhausted (GM : DomainSep.KeyedInput → Digest) :
    (preambleState sys T key bw GM).exhausted = false := by
  unfold preambleState
  rw [observeAll3_exhausted]
  rfl

theorem preambleState_output (GM : DomainSep.KeyedInput → Digest) :
    (preambleState sys T key bw GM).output = [] := by
  unfold preambleState
  exact observeAll3_output_nil _ _ rfl

theorem fr_nil (s : ChallengerState) : Fr [] s := fun _ hb => (hb rfl).elim

/-- The bad sets of the points of the shards, in the extension, with pinning. -/
noncomputable def zetaBadSet (h : ℕ) : Finset GoldilocksExt3 :=
  open Classical in
  Finset.univ.filter fun c => PointBad starkModel.shift (genOr starkModel) sys.fri.logBlowup
    (shardKs sys (bw.shardAt h) starkModel.extData.d) (starkModel.ext.toModel c)

/-- The bad sets of the points of the shards, in the extension, without pinning. -/
noncomputable def zetaBadSetU (h : ℕ) : Finset GoldilocksExt3 :=
  open Classical in
  Finset.univ.filter fun c => PointBad starkModel.shift (genOr starkModel) sys.fri.logBlowup
    (shardKsU sys (bw.shardAt h) starkModel.extData.d) (starkModel.ext.toModel c)

theorem card_zetaBadSet_le (h : ℕ) :
    ((zetaBadSet sys bw h).card : ℝ) ≤
      pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d) := by
  classical
  have := card_filter_toModel_le (fractionLE_pointBad (K := Fp3Model) (lb := sys.fri.logBlowup)
    (ks := shardKs sys (bw.shardAt h) starkModel.extData.d) starkModel.shift_ne
    (genOr_ne_zero starkModel))
  rw [Finset.sum_boole] at this
  unfold zetaBadSet
  convert this; rfl

theorem card_zetaBadSetU_le (h : ℕ) :
    ((zetaBadSetU sys bw h).card : ℝ) ≤
      pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d) := by
  classical
  have := card_filter_toModel_le (fractionLE_pointBad (K := Fp3Model) (lb := sys.fri.logBlowup)
    (ks := shardKsU sys (bw.shardAt h) starkModel.extData.d) starkModel.shift_ne
    (genOr_ne_zero starkModel))
  rw [Finset.sum_boole] at this
  unfold zetaBadSetU
  convert this; rfl

theorem shardBound_le (Bad : ℕ → Finset GoldilocksExt3) (N : ℕ → ℕ)
    (hN : ∀ h, ((Bad h).card : ℝ) ≤ N h) :
    ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum ≤
      6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size, (N h : ℝ) := by
  rw [sum_map_range_real]
  calc ∑ i ∈ Finset.range bw.shards.size, (6 * rejE + accE * (Bad i).card)
      ≤ ∑ i ∈ Finset.range bw.shards.size, (6 * rejE + accE * (N i : ℝ)) :=
        Finset.sum_le_sum fun i _ => by nlinarith [hN i, accE_nonneg]
    _ = 6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size, (N h : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_range (fun h => (N h : ℝ))]
        ring

/-- The closed form: the expectation bound of the prefix, with the shards' bound, is at most the
ideal bound. -/
theorem closed_form_le {a0 L Rsh N0 items NS : ℝ} {S : ℕ}
    (h0 : a0 ≤ N0) (hL : L ≤ items * Fintype.card Fp3Model) (h0n : 0 ≤ a0) (hitems : 0 ≤ items)
    (hR : Rsh ≤ 6 * S * rejE + accE * NS) (hNS : 0 ≤ NS) :
    accE * a0 + accE ^ 2 * L + Rsh + 9 * rejE ≤
      N0 / Fintype.card Fp3Model + items / Fintype.card Fp3Model + NS / Fintype.card Fp3Model +
        3 * (3 + 2 * (S : ℝ)) * rejE := by
  have hA := accE_le
  have hA0 := accE_nonneg
  have hK : (0 : ℝ) < Fintype.card Fp3Model := Nat.cast_pos.mpr Fintype.card_pos
  have hAK : accE * Fintype.card Fp3Model ≤ 1 := by
    rw [le_div_iff₀ hK] at hA; linarith
  have hL' : accE ^ 2 * L ≤ accE * items := by
    have h1 : accE ^ 2 * L ≤ accE ^ 2 * (items * Fintype.card Fp3Model) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : accE * items * (accE * Fintype.card Fp3Model) ≤ accE * items :=
      mul_le_of_le_one_right (by positivity) hAK
    nlinarith
  have hdiv : ∀ x : ℝ, 0 ≤ x → accE * x ≤ x / Fintype.card Fp3Model := fun x hx => by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hA hx
  have e1 := hdiv a0 h0n
  have e2 := hdiv items hitems
  have e3 := hdiv NS hNS
  have e4 : a0 / Fintype.card Fp3Model ≤ N0 / Fintype.card Fp3Model :=
    div_le_div_of_nonneg_right h0 hK.le
  have := rejE_nonneg
  nlinarith

open Classical in
/-- **The ideal bound of the pinned honest run**, for every Merkle oracle `GM`: the run returns
`false` without a collision of the transcript with probability at most `idealPinned`. -/
theorem honestRunC_ideal (GM : DomainSep.KeyedInput → Digest)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hcount : shardCountOk bw = true) :
    HonestRunIdealBound (honestRunC sys T key bw GM) (idealPinned sys T bw) := by
  have htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys starkModel.extData.d (bw.shardAt h).active
        (bw.shardAt h).logDegrees) ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := fun h hh => by
    have hp := hpcs h hh
    simp only [pcsShapeOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  have hS : bw.shards.size ≤ Goldilocks.order := by
    simpa [shardCountOk] using hcount
  let items := (honestBatchItems starkModel sys T bw).map Prod.snd
  let z0Bad : Fp3Model → Prop :=
    PointBad starkModel.shift (genOr starkModel) sys.fri.logBlowup
      (batchKs sys bw starkModel.extData.d)
  let i0 : GoldilocksExt3 → ℝ := fun z => if z0Bad (starkModel.ext.toModel z) then 1 else 0
  let iL : GoldilocksExt3 → GoldilocksExt3 → ℝ := fun b g =>
    if LookupBad items (starkModel.ext.toModel b) (starkModel.ext.toModel g) then 1 else 0
  let Bad := zetaBadSet sys bw
  let Rsh := ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum
  have hi0 : ∀ z, 0 ≤ i0 z := fun z => by simp only [i0]; split <;> norm_num
  have hiL : ∀ b g, 0 ≤ iL b g := fun b g => by simp only [iL]; split <;> norm_num
  have hRsh : 0 ≤ Rsh := List.sum_nonneg fun x hx => by
    obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
    have := rejE_nonneg; have := accE_nonneg; positivity
  let f := fP i0 iL Rsh
  have hf : ∀ o, 0 ≤ f o := fP_nonneg hi0 hiL hRsh
  let pm : GoldilocksExt3 → List Obs := fun z => pinnedMessage (pinsAt sys T bw z)
  have hfeed1 : ∀ (q : List UInt64) (o : Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3)),
      feed q (Rd.done o) = Rd.done o := fun q o => by cases q <;> rfl
  have htail : eW f (feed (pend (preambleState sys T key bw GM))
      ((ext3Rd ChallengerState.rejectionFuel).bind (vZ pm))) ≤ idealPinned sys T bw := by
    rw [pend_of_output_nil (preambleState_output sys T key bw GM), feed_nil]
    refine (eW_prefix_le hi0 hiL hRsh pm).trans ?_
    have h0 : ∑ z, i0 z ≤ pointBadCount sys.fri.logBlowup (batchKs sys bw starkModel.extData.d) :=
      card_filter_toModel_le (fractionLE_pointBad starkModel.shift_ne (genOr_ne_zero starkModel))
    have hL : ∑ b, ∑ g, iL b g ≤ (items.length : ℝ) * Fintype.card Fp3Model :=
      sum_lookupBad_le items
    have hR : Rsh ≤ 6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size,
        (pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d) : ℝ) :=
      shardBound_le bw Bad
        (fun h => pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d))
        (card_zetaBadSet_le sys bw)
    have hc := closed_form_le h0 hL (Finset.sum_nonneg fun z _ => hi0 z) (Nat.cast_nonneg _) hR
      (Finset.sum_nonneg fun h _ => Nat.cast_nonneg _)
    unfold idealPinned rejectionTerm
    push_cast
    rw [add_div, add_div, Finset.sum_div]
    rw [Finset.sum_div] at hc
    have e : ChallengerUniform.rejectProb ChallengerState.rejectionFuel = rejE := rfl
    rw [e]
    linarith
  unfold HonestRunIdealBound honestRunC
  refine le_trans (prob_sampleExt3C_bind_le (preambleState sys T key bw GM) []
    (preambleState_exhausted sys T key bw GM)
    (pendOk_of_output_nil (preambleState_output sys T key bw GM)) (fr_nil _) _
    (fun b _ => b = false) (vZ pm) f hf (fun q => by cases q <;> exact le_rfl) ?_) htail
  intro c s' l' _ _ hex hpok hfr _
  have hβex : (observeAll3 s' (pm c)).exhausted = false := by
    rw [observeAll3_exhausted]; exact hex
  have hβp : PendOk (observeAll3 s' (pm c)) := pendOk_observeAll3 hpok _
  have hβfr : Fr l' (observeAll3 s' (pm c)) := fr_observeAll3 hfr _
  show prob _ ((lookupRestC sys T bw GM (observeAll3 s' (pm c))).bind _) l' ≤
    eW f (feed (pend s') (.absorb (pm c) ((ext3Rd ChallengerState.rejectionFuel).bind (vB c))))
  rw [← eW_feed_pend_observeAll3 f hpok]
  unfold lookupRestC
  rw [OracleComp.bind_assoc]
  refine prob_sampleExt3C_bind_le _ l' hβex hβp hβfr _ _ (vB c) f hf
    (fun q => by cases q <;> exact le_rfl) ?_
  intro cb s'' l'' _ _ hex' hpok' hfr' _
  have hγex : (ChallengerState.observe3 s'' (.ext cb)).exhausted = false := by
    rw [observe3_exhausted]; exact hex'
  have hγo : (ChallengerState.observe3 s'' (.ext cb)).output = [] := observe3_output _ _
  have hγfr : Fr l'' (ChallengerState.observe3 s'' (.ext cb)) := fr_observeAll3 hfr' [.ext cb]
  show prob _ (((sampleExt3C (ChallengerState.observe3 s'' (.ext cb))).bind _).bind _) l'' ≤
    eW f (feed (pend s'') (.absorb [.ext cb] ((ext3Rd ChallengerState.rejectionFuel).bind
      (vG c cb))))
  rw [eW_feed_absorb_cons, OracleComp.bind_assoc]
  have heq : eW f ((ext3Rd ChallengerState.rejectionFuel).bind (vG c cb)) =
      eW f (feed (pend (ChallengerState.observe3 s'' (.ext cb)))
        ((ext3Rd ChallengerState.rejectionFuel).bind (vG c cb))) := by
    rw [pend_of_output_nil hγo, feed_nil]
  rw [heq]
  refine prob_sampleExt3C_bind_le _ l'' hγex (pendOk_of_output_nil hγo) hγfr _ _ (vG c cb) f hf
    (fun q => by cases q <;> exact le_rfl) ?_
  intro cg s₃ l₃ _ _ hex₃ _ hfr₃ hdp₃
  rw [show vG c cb (some cg) = Rd.done (some (c, cb, cg)) from rfl, hfeed1]
  show _ ≤ i0 c + iL cb cg + Rsh
  simp only [OracleComp.bind_assoc, pure_bind]
  by_cases hb : z0Bad (starkModel.ext.toModel c) ∨
      LookupBad items (starkModel.ext.toModel cb) (starkModel.ext.toModel cg)
  · refine (prob_le_one _ _ _).trans ?_
    rcases hb with hb | hb
    · have : i0 c = 1 := by simp only [i0]; rw [ite_eq_left hb]
      linarith [hiL cb cg]
    · have : iL cb cg = 1 := by simp only [iL]; rw [ite_eq_left hb]
      linarith [hi0 c]
  · push Not at hb
    refine le_trans ?_ (show Rsh ≤ i0 c + iL cb cg + Rsh by linarith [hi0 c, hiL cb cg])
    refine prob_after_gamma sys T bw GM s₃ l₃ cb cg Bad hex₃ hfr₃ hdp₃ hS
      (fun zs => ChallengesGood starkModel sys T bw (tupleOf bw c cb cg zs)) fun zs hng => ?_
    have hbad := mt (challengesGood_of_not_bad starkModel sys T bw htwo _) hng
    rw [not_not] at hbad
    rcases hbad with hb0 | hbl | ⟨h, hbz⟩
    · exact absurd hb0 hb.1
    · exact absurd hbl hb.2
    · refine ⟨h.val, h.isLt, ?_⟩
      simp only [Bad, zetaBadSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbz

open Classical in
/-- **The ideal bound of the unpinned honest run**, for every Merkle oracle `GM`: the run returns
`false` without a collision of the transcript with probability at most `idealUnpinned`. -/
theorem honestRunUC_ideal (GM : DomainSep.KeyedInput → Digest)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hcount : shardCountOk bw = true) :
    HonestRunIdealBound (honestRunUC sys T key bw GM) (idealUnpinned sys T bw) := by
  have htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShape sys starkModel.extData.d (bw.shardAt h).active
        (bw.shardAt h).logDegrees) ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := fun h hh => by
    have hp := hpcs h hh
    simp only [pcsShapeOkU, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  have hS : bw.shards.size ≤ Goldilocks.order := by
    simpa [shardCountOk] using hcount
  let items := (honestBatchItems starkModel sys T bw).map Prod.snd
  let iL : GoldilocksExt3 → GoldilocksExt3 → ℝ := fun b g =>
    if LookupBad items (starkModel.ext.toModel b) (starkModel.ext.toModel g) then 1 else 0
  let Bad := zetaBadSetU sys bw
  let Rsh := ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum
  have hi0 : ∀ z : GoldilocksExt3, (0 : ℝ) ≤ (fun _ => (0 : ℝ)) z := fun _ => le_rfl
  have hiL : ∀ b g, 0 ≤ iL b g := fun b g => by simp only [iL]; split <;> norm_num
  have hRsh : 0 ≤ Rsh := List.sum_nonneg fun x hx => by
    obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
    have := rejE_nonneg; have := accE_nonneg; positivity
  let f := fP (fun _ => 0) iL Rsh
  have hf : ∀ o, 0 ≤ f o := fP_nonneg hi0 hiL hRsh
  have hfeed1 : ∀ (q : List UInt64) (o : Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3)),
      feed q (Rd.done o) = Rd.done o := fun q o => by cases q <;> rfl
  have htail : eW f (feed (pend (preambleState sys T key bw GM))
      ((ext3Rd ChallengerState.rejectionFuel).bind vBU)) ≤ idealUnpinned sys T bw := by
    rw [pend_of_output_nil (preambleState_output sys T key bw GM), feed_nil]
    refine (eW_prefixU_le hiL hRsh).trans ?_
    have hL : ∑ b, ∑ g, iL b g ≤ (items.length : ℝ) * Fintype.card Fp3Model :=
      sum_lookupBad_le items
    have hR : Rsh ≤ 6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size,
        (pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d) : ℝ) :=
      shardBound_le bw Bad
        (fun h => pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d))
        (card_zetaBadSetU_le sys bw)
    have hc := closed_form_le (a0 := 0) (N0 := 0) le_rfl hL le_rfl (Nat.cast_nonneg _) hR
      (Finset.sum_nonneg fun h _ => Nat.cast_nonneg _)
    unfold idealUnpinned rejectionTerm
    push_cast
    rw [add_div, Finset.sum_div]
    rw [Finset.sum_div] at hc
    have := rejE_nonneg
    have e : ChallengerUniform.rejectProb ChallengerState.rejectionFuel = rejE := rfl
    rw [e]
    simp only [mul_zero, zero_div, zero_add] at hc
    linarith
  unfold HonestRunIdealBound honestRunUC lookupRestC
  rw [OracleComp.bind_assoc]
  refine le_trans (prob_sampleExt3C_bind_le (preambleState sys T key bw GM) []
    (preambleState_exhausted sys T key bw GM)
    (pendOk_of_output_nil (preambleState_output sys T key bw GM)) (fr_nil _) _
    (fun b _ => b = false) vBU f hf (fun q => by cases q <;> exact le_rfl) ?_) htail
  intro cb s'' l'' _ _ hex' hpok' hfr' _
  have hγex : (ChallengerState.observe3 s'' (.ext cb)).exhausted = false := by
    rw [observe3_exhausted]; exact hex'
  have hγo : (ChallengerState.observe3 s'' (.ext cb)).output = [] := observe3_output _ _
  have hγfr : Fr l'' (ChallengerState.observe3 s'' (.ext cb)) := fr_observeAll3 hfr' [.ext cb]
  show prob _ (((sampleExt3C (ChallengerState.observe3 s'' (.ext cb))).bind _).bind _) l'' ≤
    eW f (feed (pend s'') (.absorb [.ext cb] ((ext3Rd ChallengerState.rejectionFuel).bind
      (vGU cb))))
  rw [eW_feed_absorb_cons, OracleComp.bind_assoc]
  have heq : eW f ((ext3Rd ChallengerState.rejectionFuel).bind (vGU cb)) =
      eW f (feed (pend (ChallengerState.observe3 s'' (.ext cb)))
        ((ext3Rd ChallengerState.rejectionFuel).bind (vGU cb))) := by
    rw [pend_of_output_nil hγo, feed_nil]
  rw [heq]
  refine prob_sampleExt3C_bind_le _ l'' hγex (pendOk_of_output_nil hγo) hγfr _ _ (vGU cb) f hf
    (fun q => by cases q <;> exact le_rfl) ?_
  intro cg s₃ l₃ _ _ hex₃ _ hfr₃ hdp₃
  rw [show vGU cb (some cg) = Rd.done (some (0, cb, cg)) from rfl, hfeed1]
  show _ ≤ (0 : ℝ) + iL cb cg + Rsh
  simp only [OracleComp.bind_assoc, pure_bind]
  by_cases hb : LookupBad items (starkModel.ext.toModel cb) (starkModel.ext.toModel cg)
  · refine (prob_le_one _ _ _).trans ?_
    have : iL cb cg = 1 := by simp only [iL]; rw [ite_eq_left hb]
    linarith
  · refine le_trans ?_ (show Rsh ≤ 0 + iL cb cg + Rsh by linarith [hiL cb cg])
    refine prob_after_gamma sys T bw GM s₃ l₃ cb cg Bad hex₃ hfr₃ hdp₃ hS
      (fun zs => ChallengesGoodU starkModel sys T bw (tupleOfU bw cb cg zs)) fun zs hng => ?_
    have hbad := mt (challengesGoodU_of_not_bad starkModel sys T bw htwo _) hng
    rw [not_not] at hbad
    rcases hbad with hb0 | hbl | ⟨h, hbz⟩
    · exact hb0.elim
    · exact absurd hbl hb
    · refine ⟨h.val, h.isLt, ?_⟩
      simp only [Bad, zetaBadSetU, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbz

end Runs

end Cryptix.CertiFRI.P3.HonestRunIdeal
