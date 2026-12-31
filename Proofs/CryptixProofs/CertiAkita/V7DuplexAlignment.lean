import CryptixProofs.CertiAkita.V7DuplexPack
import CryptixProofs.CertiAkita.V7DuplexTensor

/-!
# Ordered sampler agreement with the v7 tensor answer

A physical field prefix matches the repacked answer exactly until
rejection exhaustion. Bit requests after the final draw use the next
unread words. Agreement uses only the initial boundary and current
state, with no independence premise on the concrete hash values.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.HonestRunOracle
open Cryptix.CertiWHIR.Hop3Air
open V7Sample

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

variable (p : FriParams) {c : State} {m n : ℕ}

attribute [local irreducible] bank V7.Pool.split extModel v7BatchChallenger ideal

theorem field_value (d : Digest64) (boundary : Boundary c.inner) {i : ℕ}
    (fit : i < 32) (active : i < n) (live : (step c i).ok = true) :
    (coins p n d c).fieldAt i = (field (step c i)).getD 0 := by
  rw [UTensorAns.fieldAt_of_lt _ fit]
  exact congrArg (fun o => o.getD 0) (window_value p n d boundary (i := ⟨i,fit⟩) active live)

/-- This criterion is exact for every prefix of the allocated fields.
If the sampler exhausted, the fallback value never masks that fact. -/
theorem fields_iff_live (d : Digest64) (boundary : Boundary c.inner) (used : m ≤ n) (fit : m ≤ 32) :
    ¬ FieldBad (coins p n d c) 0 m c ↔ (step c m).ok = true := by
  constructor
  · intro good
    obtain ⟨_,live,ok⟩ := (fields_clean ..).mp good
    cases m with
    | zero => exact live
    | succ i =>
      have valid := ok i (Nat.lt_succ_self _)
      rw [field_step] at valid
      rw [step_succ]
      split at valid
      · assumption
      · contradiction
  · intro live
    rw [fields_clean,Nat.zero_add]
    refine ⟨fit,live_before live (Nat.zero_le _),?_⟩
    intro i hi
    have valid : (next (step c i)).ok = true := by rw [←step_succ];exact live_before live hi
    rw [Nat.zero_add,field_value p d boundary (hi.trans_le fit) (hi.trans_le used)
      (live_before live hi.le),field_step,ite_eq_left valid]
    rfl

/-- A failed field prefix is charged to the existing bank event, on
the very same field window, even after any number of prior rejections. -/
theorem failed (d : Digest64) (boundary : Boundary c.inner) (start : c.ok = true)
    (used : m ≤ n) (fit : m ≤ 32) (dead : (step c m).ok = false) :
    V7.Pool.lost p (bank p n d c) := by
  induction m with
  | zero => exact (Bool.noConfusion (start.symm.trans dead))
  | succ i ih =>
    cases before : (step c i).ok with
    | false => exact ih (by omega) (by omega) before
    | true =>
      refine ⟨⟨i,fit⟩,?_⟩
      rw [window_value p n d boundary (i := ⟨i,fit⟩) used before,field_step,←step_succ]
      simp only [dead,Bool.false_eq_true,ite_false]

theorem bits_clean (d : Digest64) (boundary : Boundary c.inner) (fit : n ≤ 32)
    (live : (step c n).ok = true) {b : ℕ} (width : b ≤ 32) (count : m ≤ p.numQueries+1) :
    ¬ BitBad (coins p n d c) 0 b m (step c n) := by
  simp only [BitBad,not_or,Nat.not_lt,Nat.zero_add,Bool.not_eq_false,not_exists,
    not_and,ne_eq,not_not]
  exact ⟨width,count,live,fun i hi => (bit_value p n d boundary fit live (hi.trans_le count) width).symm⟩

private theorem subrange {slots : ℕ} {a : Answer slots} {l r i : ℕ}
    (good : ¬ FieldBad a 0 m c) (bound : i+r ≤ m) (eq : l = i) :
    ¬ FieldBad a l r (step c i) := by
  subst l
  obtain ⟨fit,start,draw⟩ := (fields_clean ..).mp good
  have live : (step c i).ok = true := by
    cases i with
    | zero => exact start
    | succ i =>
      have valid := draw i (by omega)
      rw [field_step] at valid
      rw [step_succ]
      split at valid
      · assumption
      · contradiction
  rw [fields_clean]
  refine ⟨by omega,live,?_⟩
  intro j hj
  have same : step (step c i) j = step c (i+j) := by
    rw [step,step,step,Nat.add_comm i j,Function.iterate_add_apply]
  rw [same]
  simpa only [Nat.zero_add] using draw (i+j) (by omega)

variable (init : Digest64) (f : Sponge (p.numQueries+1)) (s : Typed)

/-- Both tensor runs consume one contiguous field prefix. Repacking
with a fixed allocation of 32 works for any split of that prefix. -/
theorem schedule_clean (W M : ℕ) (d : Digest64) (boundary : Boundary c.inner)
    (fresh : s.nfields = 0) (reply : answer init f s = coins p 32 d c)
    (fit : tensorNumChallenges W + tensorNumChallenges M ≤ 32)
    (live : (step c (tensorNumChallenges W + tensorNumChallenges M)).ok = true) :
    ¬ ScheduleBad init f W M s c := by
  have clean := (fields_iff_live p d boundary fit fit).mpr live
  rw [ScheduleBad,not_or]
  constructor
  · rw [Fields,reply,fresh]
    exact subrange (i := 0) clean (by omega) rfl
  · rw [Fields,typed_advance,advance]
    dsimp only
    change ¬ FieldBad (answer init f s) (s.nfields + tensorNumChallenges W) _ _
    rw [reply]
    exact subrange clean le_rfl (by omega)

/-- Positive query grinding and every index use the same squeeze.
The first word checks the witness. Index zero uses word one. There
is no need for any assumption on the field sampler for this bank. -/
theorem query_clean (w : Goldilocks) (d : Digest64) {b : ℕ} (width : b ≤ 32)
    (live : c.ok = true) (grinding : p.queryPowBits = 28)
    (fresh : ((ideal init f).observe s (.base w)).nbits = 0)
    (reply : answer init f ((ideal init f).observe s (.base w)) =
      coins p 0 d (v7BatchChallenger.observe c (.base w))) :
    ¬ QueryBad init f p.queryPowBits w b p.numQueries s c := by
  let z := v7BatchChallenger.observe c (.base w)
  have hz : z.ok = true := (observe_ok ..).trans live
  have start : Boundary z.inner := observed live _
  have bit {i q : ℕ} (lt : i < p.numQueries+1) (bits : q ≤ 32) :
      (coins p 0 d z).bits i q = (wordAt i (c.inner.observeBase w)).toNat % 2^q := by
    have hv : (step z 0).inner = c.inner.observeBase w :=
      congrArg V7BatchChState.inner (observe_witness live w)
    rw [bit_value p 0 d start (Nat.zero_le _) hz lt bits,hv]
  rw [grinding, QueryBad, not_or]
  constructor
  · rw [PowBad]
    dsimp only
    rw [live,fresh,reply,bit (Nat.zero_lt_succ _) (by decide : 28 ≤ 32)]
    simp
  · rw [grind_typed init f s (by decide : 28 ≠ 0),grind live (by decide : 28 ≠ 0) (by decide)]
    dsimp only
    rw [BitBad,answer_bits,reply]
    simp only [moreBits,fresh,Nat.zero_add,not_or,Nat.not_lt,not_exists,
      not_and,ne_eq,not_not,Bool.true_eq_false,not_false_eq_true,true_and]
    refine ⟨width,by omega,?_⟩
    intro i hi
    rw [bit (by omega) width,word_after]

end Cryptix.CertiAkita.V7Duplex.Pack
