import CryptixProofs.CertiAkita.DirectExtractMeterCompare
import CryptixProofs.CertiAkita.ReprogramBound

/-!
# Realizing a refreshed direct challenge on the physical XOR oracle

Once the address is observed, one classical query fetches its old
answer. A refreshed call uses the ordinary oracle followed by a
reversible equality ladder, two 512-bit conditional XOR banks and
the reverse ladder. The old and new masks are classical inputs held
across all calls of a trial. No query-key test is a free primitive.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractMeter

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open scoped Classical

abbrev Reg (W : Type) := Space × Digest64 × W
abbrev Tape (W : Type) := List (Step Space Digest64 W)

def word (x : Digest64) (j : Fin 8) : UInt64 :=
  match j.val with
  | 0 => x.w0 | 1 => x.w1 | 2 => x.w2 | 3 => x.w3
  | 4 => x.w4 | 5 => x.w5 | 6 => x.w6 | _ => x.w7

def bit (x : Digest64) (j : Fin 8 × Fin 64) :=
  (word x j.1).toBitVec.getLsbD j.2.val

def pulse (enabled : Bool) (mask y : Digest64) :=
  if enabled then Qrom.xor mask y else y

/-- The bank admits exactly one controlled bit operation at every
physical answer bit, including zero controls (padded execution). -/
theorem pulse_bit (enabled : Bool) (mask y : Digest64) (j : Fin 8 × Fin 64) :
    bit (pulse enabled mask y) j = ((enabled && bit mask j) ^^ bit y j) := by
  cases enabled
  · simp [pulse]
  · have eq : word (Qrom.xor mask y) j.1 = word mask j.1 ^^^ word y j.1 := by
      unfold word
      split <;> rfl
    simp only [pulse,ite_true,bit,eq,UInt64.toBitVec_xor,BitVec.getLsbD_xor,Bool.true_and]

theorem pulse_twice (enabled : Bool) (mask y : Digest64) :
    pulse enabled mask (pulse enabled mask y) = y := by
  cases enabled
  · rfl
  · exact (Qrom.xor mask).symm_apply_apply y

structure Refresh where
  key : Space
  old : Digest64
  fresh : Digest64

/-- This is an ordinary oracle instruction on a copied classical
address and a clear answer word. -/
def fetch (H : Hash) (k : Space) (d : Digest64) : Refresh :=
  ⟨k,Qrom.xor (H k) Digest64.zero,d⟩

theorem fetch_old (H : Hash) (k : Space) (d : Digest64) :
    (fetch H k d).old = H k := Qrom.xor_blank _

def banks {n : ℕ} (input target : Word n) (old fresh y : Digest64) :=
  let list := Compare.ladder n
  let s := Compare.forward input target list (Compare.blank n)
  let flag := s (Fin.last n)
  let output := pulse flag fresh (pulse flag old y)
  (output,Compare.backward input target list s)

theorem banks_eq {n : ℕ} (input target : Word n) (old fresh y : Digest64) :
    banks input target old fresh y =
      (if input = target then Qrom.xor fresh (Qrom.xor old y) else y, Compare.blank n) := by
  unfold banks
  dsimp only
  rw [Compare.restore]
  by_cases same : input = target
  · simp only [pulse,ite_eq_left same,ite_eq_left ((Compare.test input target).mpr same)]
  · simp only [pulse,ite_eq_right same,ite_eq_right (mt (Compare.test input target).mp same)]

def query (H : Hash) (r : Refresh) (key : Space) (y : Digest64) :=
  banks (encode key) (encode r.key) r.old r.fresh (Qrom.xor (H key) y)

attribute [local irreducible] banks Compare.blank encode

theorem query_exact (H : Hash) (k : Space) (d : Digest64) (x : Space) (y : Digest64) :
    query H (fetch H k d) x y =
      (Qrom.xor (Function.update H k d x) y,Compare.blank keyWidth) := by
  rw [query,banks_eq,fetch_old,show (fetch H k d).key = k from rfl]
  by_cases h : x = k
  · rw [ite_eq_left (congrArg encode h),h,Function.update_self]
    exact congrArg (fun t => (Qrom.xor d t,Compare.blank keyWidth))
      ((Qrom.xor (H k)).symm_apply_apply y)
  · rw [ite_eq_right (mt (@encode_injective x k) h),Function.update_of_ne h]

def refreshTicks (n : ℕ) : ℕ :=
  1 + (Compare.ladder n).length + 2*(8*64) + (Compare.ladder n).length

theorem refresh_cost (n : ℕ) :
    refreshTicks n = 1 + 2*n + 2*512 := by
  rw [refreshTicks,Compare.length]
  omega

variable {W : Type}

/-- The pullback is reversible because its basis permutation is
exactly XOR, with no garbage left entangled in scratch. -/
def applyQuery (H : Hash) (r : Refresh) (ψ : QState (Reg W)) : QState (Reg W) :=
  fun s => ψ (s.1,(query H r s.1 s.2.1).1,s.2.2)

theorem applyQuery_eq (H : Hash) (k : Space) (d : Digest64) :
    applyQuery (W := W) H (fetch H k d) =
      Qrom.Reprogram.ask Qrom.xor (Function.update H k d) := by
  funext ψ s
  rw [applyQuery,query_exact]
  rfl

theorem applyQuery_unitary [Fintype W] (H : Hash) (k : Space) (d : Digest64) :
    IsUnitary (applyQuery (W := W) H (fetch H k d)) := by
  rw [applyQuery_eq]
  exact Qrom.Reprogram.ask_unitary ..

end Cryptix.CertiAkita.Direct.ExtractMeter
