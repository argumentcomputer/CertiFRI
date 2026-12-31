import CryptixProofs.CertiAkita.V7SampleWords
import CryptixProofs.CertiFRI.P3.V7TranscriptSound

/-!
# Actual v7 squeeze inputs at a block boundary

Under the deterministic condition that no buffered words remain after
flushing, word i is word i mod 8 of the block at counter i / 8 relative
to the current counter. The bank describes the full worst-case prefix.
The sampler reads only what it needs and can leave unused words.

This replay gives no distributional claim for the concrete hash values.
-/

namespace Cryptix.CertiAkita.V7Sample

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7

def Boundary (c : V7Challenger) :=
  c.flushIfPending.outWords.size ≤ c.flushIfPending.outPos

theorem boundary_observe (c : V7Challenger) (message : ByteArray) :
    Boundary (c.observeBytes message) := by
  unfold Boundary V7Challenger.flushIfPending V7Challenger.observeBytes
  split <;> exact Nat.zero_le _

theorem boundary_init (seed : ByteArray) (a s : Blake2bDomain) :
    Boundary (V7Challenger.init seed a s) := by
  exact Nat.zero_le _

/-- The precise 80-byte squeeze input, with the v7 counter arithmetic. -/
def address (s : V7Challenger) (n : ℕ) :=
  squeezeMsg s.round s.state (s.squeezeCtr + n.toUInt64)

theorem address_size (s : V7Challenger) (n : ℕ) : (address s n).size = 80 :=
  squeezeMsg_size ..

/-- Distinct positions within a bank are distinct input bytes even if
the initial counter is close to wrapping. This is local to one state. -/
theorem address_injective (s : V7Challenger) {m : ℕ} (bound : m ≤ 2^64) :
    Function.Injective (fun i : Fin m => address s i.val) := by
  intro i j same
  have eq : s.squeezeCtr + i.val.toUInt64 = s.squeezeCtr + j.val.toUInt64 :=
    (pushU64LE_injective_both same).2
  rw [UInt64.add_right_inj] at eq
  have nat := congrArg UInt64.toNat eq
  change i.val % 2^64 = j.val % 2^64 at nat
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le bound),Nat.mod_eq_of_lt (j.isLt.trans_le bound)] at nat
  exact Fin.ext nat

def block (s : V7Challenger) (n : ℕ) := s.squeezeDomain.hashBytes (address s n)

def physical (m : ℕ) (c : V7Challenger) : Blocks m :=
  fun i => block c.flushIfPending i.val

private def buffered (s : V7Challenger) (i : ℕ) : V7Challenger :=
  { s with squeezeCtr := s.squeezeCtr + 1, outWords := digest64Words (block s 0), outPos := i }

private theorem pending (c : V7Challenger) : c.flushIfPending.pending.size = 0 := by
  unfold V7Challenger.flushIfPending
  split
  · next clear => exact beq_iff_eq.mp clear
  · rfl

private theorem flushed {c : V7Challenger} (h : c.pending.size = 0) : c.flushIfPending = c :=
  ite_eq_left (beq_iff_eq.mpr h)

private theorem first {c : V7Challenger} (h : Boundary c) :
    c.sampleU64 = (buffered c.flushIfPending 1,(digest64Words (block c.flushIfPending 0)).getD 0 0) := by
  unfold V7Challenger.sampleU64
  dsimp only
  rw [dite_eq_right (Nat.not_lt.mpr h)]
  simp only [V7Challenger.squeezeBlock,flushed (pending c),buffered,block,address,squeezeMsg,
    show (0 : ℕ).toUInt64 = 0 from rfl,UInt64.add_zero]

private theorem inside {s : V7Challenger} (clear : s.pending.size = 0) {i : ℕ} (hi : i < 8) :
    (buffered s i).sampleU64 = (buffered s (i+1),(digest64Words (block s 0)).getD i 0) := by
  have clear' : (buffered s i).pending.size = 0 := clear
  have bound : (buffered s i).outPos < (buffered s i).outWords.size := hi
  unfold V7Challenger.sampleU64
  rw [flushed clear']
  dsimp only
  rw [dite_eq_left bound,←Array.getElem_eq_getD (h := hi)]
  rfl

/-- State after n raw reads. -/
def after : ℕ → V7Challenger → V7Challenger
  | 0,c => c
  | n+1,c => after n c.sampleU64.1

theorem after_add (a b : ℕ) (c : V7Challenger) :
    after (a+b) c = after b (after a c) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add,after]
  | succ a ih => rw [Nat.succ_add,after,after,ih]

theorem word_after (a b : ℕ) (c : V7Challenger) :
    wordAt (a+b) c = wordAt b (after a c) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add,after]
  | succ a ih => rw [Nat.succ_add,wordAt,after,ih]

private theorem shifted {c : V7Challenger} (h : Boundary c) {i : ℕ} (hi : i < 8) :
    after (i+1) c = buffered c.flushIfPending (i+1) := by
  induction i with
  | zero => rw [after,first h];rfl
  | succ i ih =>
    rw [after_add (i+1) 1,ih (by omega),after,inside (pending c) hi]
    rfl

private theorem bumped (s : V7Challenger) (j : ℕ) :
    block (buffered s 8) j = block s (j+1) := by
  have shift : s.squeezeCtr + 1 + j.toUInt64 = s.squeezeCtr + (j+1).toUInt64 := by
    change _ = s.squeezeCtr + UInt64.ofNat (j+1)
    rw [UInt64.add_assoc,UInt64.add_comm 1,UInt64.ofNat_add]
    rfl
  simp only [block,address,buffered,shift]

theorem word_at_block {c : V7Challenger} (h : Boundary c) (j : ℕ) {i : ℕ} (hi : i < 8) :
    wordAt (8*j+i) c = (digest64Words (block c.flushIfPending j)).getD i 0 := by
  induction j generalizing c with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    cases i with
    | zero => rw [wordAt,first h]
    | succ i =>
      rw [word_after (i+1) 0,shifted h (by omega),wordAt,inside (pending c) hi]
  | succ j ih =>
    have clean := flushed (c := buffered c.flushIfPending 8) (pending c)
    have next : Boundary (buffered c.flushIfPending 8) := by rw [Boundary,clean];exact Nat.le_refl _
    rw [show 8*(j+1)+i = 8 + (8*j+i) by omega,word_after,shifted h (i := 7) (by decide),
      ih next,clean,bumped]

theorem physical_words {c : V7Challenger} (h : Boundary c) (m : ℕ) :
    words (physical m c) = stream (m*8) c := by
  funext i
  have eq := word_at_block h (i.val/8) (Nat.mod_lt i.val (by decide : 0 < 8))
  rw [Nat.div_add_mod] at eq
  exact eq.symm

theorem physical_base {c : V7Challenger} (h : Boundary c) :
    base 64 (words (physical 8 c)) = (V7Challenger.sampleBaseAux 64 c).2 := by
  rw [physical_words h]
  exact base_replay 64 c

theorem physical_ext {c : V7Challenger} (h : Boundary c) :
    ext 64 (words (physical 40 c)) = (V7Challenger.sampleExt5Aux 64 c).2 := by
  rw [physical_words h]
  exact ext_replay 64 c

theorem physical_model {c : V7Challenger} (h : Boundary c) :
    extModel (physical 40 c) = (V7Challenger.sampleExt5Aux 64 c).2.map GoldilocksExt5.toModel := by
  rw [extModel,physical_ext h]

end Cryptix.CertiAkita.V7Sample
