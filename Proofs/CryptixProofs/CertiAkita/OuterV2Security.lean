import Cryptix.CertiAkita.OuterV2Table
import CryptixProofs.CertiAkita.OuterKey
import CryptixProofs.CertiAkita.OuterV2Layers

/-!
# All-layer GKR reduction in one quantum random oracle

The adversary's measured output chooses the proof bytes and context.
Fix a reference table at each anchor before sampling the oracle. The
only remaining authentication event is acceptance of an incorrect leaf
evaluation. For direct table verification the event disappears.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

set_option exponentiation.threshold 512

def Matches (t : Tables) (ctx : Context) (bits : ℕ) (proof : ByteArray) : Prop :=
  ∃ den, proof.extract 0 32 = Ext.encode den ∧
    boundary? ctx.alpha ctx.beta ctx.publicEntries den = some (root bits (t ctx.anchor))

def Miss (t : Tables) (ctx : Context) (bits : ℕ) (proof : ByteArray) (H : Oracle) : Prop :=
  ¬Matches t ctx bits proof ∧
    ∃ out, replayWith H ctx bits proof = some out ∧ out.node = evaluate out.point (t ctx.anchor)

def FalseLeaf (t : Tables) (ctx : Context) (bits : ℕ) (proof : ByteArray)
    (H : Oracle) (check : State → Bool) : Prop :=
  ∃ out, replayWith H ctx bits proof = some out ∧ check out = true ∧
    out.node ≠ evaluate out.point (t ctx.anchor)

theorem miss_mark {t : Tables} {ctx : Context} {bits : ℕ} {proof : ByteArray} {H : Oracle}
    (h : Miss t ctx bits proof H) :
    ∃ k d, (k,d) ∈ OracleReplay.trace H (program ctx bits proof) ∧ mark t k d := by
  obtain ⟨bad,out,run,good⟩ := h
  by_contra! clean
  exact bad (recover_boundary clean run good)

/-- Apply the recording theorem once to the entire execution. Each
verifier query is charged, including the two folds of each quad. -/
theorem event_bound {W : Type} [Fintype W] (t : Tables) (bits : ℕ)
    (ctx : W → Context) (proof : W → ByteArray)
    (A : Qrom.Prover Key Digest64 W) (Q : ℕ) (P : W → Oracle → Prop)
    (event : ∀ w H, P w H → Miss t (ctx w) bits (proof w) H) :
    Qrom.probability A Qrom.xor Q P ≤
      16 * ((Q+1+queries bits : ℕ) : ℝ)^2 * (5 / 2^268) + 2 * queries bits / 2^512 := by
  have r := Qrom.trace_bound (fun w => program (ctx w) bits (proof w))
    (mark t) (mark_rate t) (by positivity) A Qrom.xor Key.blank Digest64.zero
    Qrom.xor_blank Q (queries bits) P (fun _ => program_cost _ _ _)
    (fun w H h => miss_mark (event w H h))
  simpa only [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using r

variable {W : Type} [Fintype W] (t : Tables) (bits : ℕ) (ctx : W → Context)
  (proof : W → ByteArray) (A : Qrom.Prover Key Digest64 W) (Q : ℕ)

theorem miss_bound_128 :
    Qrom.probability A Qrom.xor Q (fun w H => Miss t (ctx w) bits (proof w) H) ≤
      (((Q+1+queries bits : ℕ) : ℝ) / 2^128)^2 / 32 :=
  (event_bound t bits ctx proof A Q _ (fun _ _ h => h)).trans
    (OuterRound.stage_budget Q (queries bits))

/-- A future opening check can use the same oracle, prover output and
transcript. Its probability of accepting a false leaf remains explicit. -/
theorem verify_reduction (check : W → Oracle → State → Bool) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      ¬Matches t (ctx w) bits (proof w) ∧
      verifyWith H (ctx w) bits (proof w) (check w H) = true) ≤
    Qrom.probability A Qrom.xor Q
      (fun w H => FalseLeaf t (ctx w) bits (proof w) H (check w H)) +
      (((Q+1+queries bits : ℕ) : ℝ) / 2^128)^2 / 32 := by
  refine le_trans ?_ (add_le_add le_rfl (miss_bound_128 t bits ctx proof A Q))
  apply Qrom.probability_split
  rintro w H ⟨bad,h⟩
  obtain ⟨out,run,ok⟩ := (verify_iff ..).mp h
  by_cases e : out.node = evaluate out.point (t (ctx w).anchor)
  · exact Or.inr ⟨bad,out,run,e⟩
  · exact Or.inl ⟨out,run,ok,e⟩

/-- Check the native rational tree using the very same root denominator. -/
def LogUpOK (ctx : Context) (bits : ℕ) (groups : Array (List Entry)) (proof : ByteArray) : Prop :=
  ∃ den, Ext.read? proof 0 = some den ∧
    OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true

theorem table_miss {t : Tables} {ctx : Context} {bits : ℕ} {groups : Array (List Entry)}
    {proof : ByteArray} {H : Oracle} (fixed : leaves ctx groups = t ctx.anchor)
    (pass : verifyTableWith H ctx bits groups proof = true)
    (bad : ¬LogUpOK ctx bits groups proof) : Miss t ctx bits proof H := by
  obtain ⟨_,size,out,run,ok⟩ := (verifyTable_iff ..).mp pass
  refine ⟨?_,out,run,by rw [← fixed]; exact ok⟩
  rintro ⟨den,he,hb⟩
  apply bad
  refine ⟨den, (Ext.read_iff ..).mpr he, (logup_iff ..).mpr ⟨size,?_⟩⟩
  rw [fixed]
  exact hb

/-- Full-table checking authenticates the leaf directly. If statements
are selected adaptively, those with the same anchor must reference the
same leaf function. No correctness premise on the supplied proof bytes. -/
theorem table_bound_128 (groups : W → Array (List Entry))
    (fixed : ∀ w, leaves (ctx w) (groups w) = t (ctx w).anchor) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyTableWith H (ctx w) bits (groups w) (proof w) = true ∧
      ¬LogUpOK (ctx w) bits (groups w) (proof w)) ≤
      (((Q+1+queries bits : ℕ) : ℝ) / 2^128)^2 / 32 := by
  refine le_trans (event_bound t bits ctx proof A Q _ ?_)
    (OuterRound.stage_budget _ _)
  exact fun w _ h => table_miss (fixed w) h.1 h.2

/-- For a fixed expected public statement the probability bound has
no anchor consistency hypothesis. The prover still selects the bytes. -/
theorem fixed_table_64 (c : Context) (groups : Array (List Entry))
    (hQ : Q + 1 + queries bits ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyTableWith H c bits groups (proof w) = true ∧ ¬LogUpOK c bits groups (proof w)) ≤
      1 / 2^133 := by
  have h : ((Q+1+queries bits : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (table_bound_128 (fun _ => leaves c groups) bits (fun _ => c)
    proof A Q (fun _ => groups) (fun _ => rfl)).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 32 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.OuterGkr.V2
