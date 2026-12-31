import CryptixProofs.CertiAkita.V7DuplexStream
import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model

/-!
# Comparing typed sponge answers with actual sequenced values

Check only the slots used by this physical run. Out-of-range slots,
rejection exhaustion and inconsistent replies are explicit failures.
No statement identifies the probabilities of these events under
different oracle distributions.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiWHIR.Hop3Air
open V7Sample
open Cryptix.CertiFRI.Exec.Stark

abbrev Answer (slots : ℕ) := UTensorAns Fp5Model 32 slots 32
abbrev Typed := UStateTensor Goldilocks GoldilocksExt5 Digest64
abbrev Sponge (slots : ℕ) :=
  ∀ x, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model 32 slots 32 x

variable {slots : ℕ}

def answer (init : Digest64) (f : Sponge slots) (s : Typed) : Answer slots :=
  uAnswerTensor (spongeToFS init f) s

def ideal (init : Digest64) (f : Sponge slots) : Challenger Typed Goldilocks GoldilocksExt5 Digest64 :=
  uChallengerTensor (spongeToFS init f) GoldilocksExt5.starkModel.toFieldModel

variable (init : Digest64) (f : Sponge slots)


def moreField (s : Typed) : Typed :=
  {s with squeezed := true,nfields := s.nfields+1}

def moreBits (s : Typed) : Typed :=
  {s with squeezed := true,nbits := s.nbits+1}

theorem typed_field (s : Typed) :
    ((ideal init f).sampleExt s).1.toModel = (answer init f s).fieldAt s.nfields :=
  Function.surjInv_eq GoldilocksExt5.starkModel.toFieldModel.surj _

theorem typed_field_state (s : Typed) :
    ((ideal init f).sampleExt s).2 = moreField s := rfl

theorem typed_bits (s : Typed) (bits : ℕ) :
    (ideal init f).sampleBits s bits = ((answer init f s).bits s.nbits bits,moreBits s) := rfl

theorem answer_field (s : Typed) : answer init f (moreField s) = answer init f s := rfl
theorem answer_bits (s : Typed) : answer init f (moreBits s) = answer init f s := rfl

theorem advance (n : ℕ) (c : State) : (sampleExtMany v7BatchChallenger n c).2 = step c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [sampleExtMany,step_tail]
    exact ih (next c)

def FieldBad (a : Answer slots) (off count : ℕ) (c : State) :=
  32 < off+count ∨ c.ok = false ∨
    ∃ i < count, field (step c i) ≠ some (a.fieldAt (off+i))

theorem fields_clean (a : Answer slots) (off n : ℕ) (c : State) :
    ¬ FieldBad a off n c ↔ off+n ≤ 32 ∧ c.ok = true ∧
      ∀ i < n, field (step c i) = some (a.fieldAt (off+i)) := by
  simp [FieldBad]

theorem clean_succ (a : Answer slots) (off n : ℕ) (c : State) :
    ¬ FieldBad a off (n+1) c ↔
      field c = some (a.fieldAt off) ∧ ¬FieldBad a (off+1) n (next c) := by
  rw [fields_clean,fields_clean]
  constructor
  · rintro ⟨fit,live,ok⟩
    have one : field c = some (a.fieldAt off) := ok 0 (Nat.zero_lt_succ _)
    have state : (next c).ok = true := by
      rw [field_step] at one
      split at one
      · assumption
      · cases one
    refine ⟨one,by omega,state,?_⟩
    intro i hi
    rw [← step_tail,show off+1+i = off+(i+1) by omega]
    exact ok (i+1) (Nat.succ_lt_succ hi)
  · rintro ⟨one,fit,live,ok⟩
    refine ⟨by omega,next_live live,?_⟩
    rintro (_|i) hi
    · exact one
    · rw [step_tail,show off+(i+1) = off+1+i by omega]
      exact ok i (Nat.lt_of_succ_lt_succ hi)

attribute [local irreducible] v7BatchChallenger V7Challenger.sampleExt5Aux

theorem first_iff (s : Typed) (c : State) :
    field c = some ((answer init f s).fieldAt s.nfields) ↔
      (next c).ok = true ∧
      (v7BatchChallenger.sampleExt c).1 = ((ideal init f).sampleExt s).1 := by
  rw [field_step,←typed_field]
  split
  · next live =>
    rw [live,Option.some.injEq,eq_self,true_and]
    exact model.injective.eq_iff
  · next dead => simp only [dead,reduceCtorEq,false_and]

theorem fields_iff (n : ℕ) (s : Typed) (c : State) :
    ¬ FieldBad (answer init f s) s.nfields n c ↔
      s.nfields+n ≤ 32 ∧ (step c n).ok = true ∧
      (sampleExtMany v7BatchChallenger n c).1 = (sampleExtMany (ideal init f) n s).1 := by
  induction n generalizing s c with
  | zero =>
    rw [fields_clean]
    simp [step,sampleExtMany]
  | succ n ih =>
    have tail := ih (moreField s) (next c)
    rw [answer_field] at tail
    change (¬ FieldBad (answer init f s) (s.nfields+1) n (next c)) ↔ _ at tail
    rw [clean_succ,first_iff,tail,step_tail]
    change (_ ∧ (s.nfields+1+n ≤ 32 ∧ _)) ↔
      (_ ∧ _ ∧
      (v7BatchChallenger.sampleExt c).1 :: (sampleExtMany v7BatchChallenger n (next c)).1 =
      ((ideal init f).sampleExt s).1 :: (sampleExtMany (ideal init f) n (moreField s)).1)
    rw [List.cons.injEq,show s.nfields+1+n = s.nfields+(n+1) by omega]
    exact ⟨fun ⟨⟨_,eq⟩,fit,live,rest⟩ => ⟨fit,live,eq,rest⟩,
      fun ⟨fit,live,eq,rest⟩ =>
        ⟨⟨live_before live (Nat.zero_le _),eq⟩,fit,live,rest⟩⟩

theorem typed_advance (n : ℕ) (s : Typed) :
    (sampleExtMany (ideal init f) n s).2 =
      {s with squeezed := s.squeezed || decide (0 < n),nfields := s.nfields+n} := by
  induction n generalizing s with
  | zero => simp [sampleExtMany]
  | succ n ih =>
    change (sampleExtMany (ideal init f) n (moreField s)).2 = _
    rw [ih]
    simp [moreField,Nat.add_assoc,Nat.add_comm 1]

theorem real_fields (n : ℕ) (c : State) :
    (sampleExtMany v7BatchChallenger n c).1 =
      List.ofFn fun i : Fin n => (v7BatchChallenger.sampleExt (step c i.val)).1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [sampleExtMany,List.ofFn_succ]
    dsimp only
    rw [ih]
    simp only [Fin.val_succ,step_tail,Fin.val_zero,show step c 0 = c from rfl,next]

/-- The complete ordered answer of a field run followed by bit reads.
Unused coordinates are potential projections of the same stream, not
claims of independent samples. -/
def projected (slots : ℕ) (c : State) (n : ℕ) : Answer slots :=
  (fun i => (v7BatchChallenger.sampleExt (step c i.val)).1.toModel,
   fun i => pad32 (wordAt i.val (step c n).inner))

theorem projected_fields (slots n : ℕ) (c : State) (fit : n ≤ 32)
    (live : (step c n).ok = true) : ¬ FieldBad (projected slots c n) 0 n c := by
  rw [fields_clean,Nat.zero_add]
  refine ⟨fit,live_before live (Nat.zero_le _),?_⟩
  intro i hi
  have valid : (next (step c i)).ok = true := by rw [←step_succ];exact live_before live hi
  rw [field_step,ite_eq_left valid,Nat.zero_add,
    UTensorAns.fieldAt_of_lt _ (hi.trans_le fit)]
  rfl

theorem projected_bits (slots n : ℕ) (c : State) {i bits : ℕ} (fit : i < slots)
    (width : bits ≤ 32) :
    (projected slots c n).bits i bits = (wordAt (cursor c n+i) c.inner).toNat % 2^bits := by
  rw [UTensorAns.bits_of_lt _ fit,word_after,←cursor_state]
  exact pad_mod _ width

end Cryptix.CertiAkita.V7Duplex
