import CryptixProofs.CertiAkita.MeterBits
import CryptixProofs.CertiAkita.DirectTraceBinding

/-!
# Comparing a full direct oracle address on reversible wires

The measured address is held in a classical bit register. Each step
flips one previously unused scratch bit conditioned on the previous
flag and one query bit matching the corresponding measured bit. The
first bit of scratch starts at one. Reversal clears all work bits.
The length encoding distinguishes all suffixes, including zero bytes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractMeter

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open scoped Classical

def byteLimit : ℕ := 16 + (2^20+380)
def keyWidth : ℕ := byteLimit * 9
def bytes (z : Space) := z.personal ++ z.message

def encode (z : Space) : Word keyWidth :=
  Meter.Packet.bit (bytes z) ∘ finProdFinEquiv.symm

theorem emits (z : Space) :
    Meter.Packet.Emits (finProdFinEquiv (m := byteLimit) (n := 9)).toEmbedding
      (encode z) (bytes z) := by
  refine ⟨?_,?_⟩
  · rw [bytes,ByteArray.size_append,z.personalSize]
    exact Nat.add_le_add_left z.messageBound 16
  intro i
  change Meter.Packet.bit (bytes z) (finProdFinEquiv.symm (finProdFinEquiv i)) =
    Meter.Packet.bit (bytes z) i
  rw [Equiv.symm_apply_apply]

theorem encode_injective : Function.Injective encode := by
  intro a b h
  have same := Meter.Packet.unique (emits a) (h.symm ▸ emits b)
  unfold bytes at same
  have per := ByteArray.append_inj_left same (a.personalSize.trans b.personalSize.symm)
  rw [per,ByteArray.append_right_inj] at same
  exact Space.label_injective (Prod.ext per same)

namespace Compare

variable {n : ℕ}

/-- Mixed-polarity Toffoli. The two controls and target are distinct.
The target is the next element of the scratch register. -/
def gate (input target : Word n) (i : Fin n) (s : Word (n+1)) :=
  Function.update s i.succ (s i.succ ^^ (s i.castSucc && (input i == target i)))

theorem involutive (input target : Word n) (i : Fin n) :
    Function.Involutive (gate input target i) := by
  have ne : i.castSucc ≠ i.succ := fun h => by
    have := congrArg Fin.val h
    simp at this
  intro s
  funext j
  by_cases eq : j = i.succ
  · subst j
    simp [gate,ne]
  · simp [gate,eq]

def ladder (n : ℕ) : List (Fin n) := List.finRange n

def forward (input target : Word n) (l : List (Fin n)) (s : Word (n+1)) :=
  l.foldl (fun state i => gate input target i state) s

def backward (input target : Word n) (l : List (Fin n)) (s : Word (n+1)) :=
  l.foldr (gate input target) s

theorem restore (input target : Word n) (l : List (Fin n)) (s : Word (n+1)) :
    backward input target l (forward input target l s) = s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    change gate input target i (backward _ _ l (forward _ _ l (gate _ _ i s))) = _
    rw [ih,involutive input target i s]

def blank (n : ℕ) : Word (n+1) := fun j => j == 0

private def part (n k : ℕ) (ok : k ≤ n) : List (Fin n) :=
  (List.finRange k).map fun j => ⟨j.val,j.isLt.trans_le ok⟩

private theorem advance (k : ℕ) (hk : k+1 ≤ n) :
    part n (k+1) hk = part n k (by omega) ++ [⟨k,hk⟩] := by
  rw [part,List.finRange_succ_last,List.map_append,List.map_map]
  rfl

private theorem partial_correct (input target : Word n) (k : ℕ) (ok : k ≤ n) :
    let s := forward input target (part n k ok) (blank n)
    (s ⟨k,by omega⟩ = true ↔ ∀ i : Fin n, i.val < k → input i = target i) ∧
      ∀ j : Fin (n+1), k < j.val → s j = false := by
  induction k with
  | zero =>
    simp [forward,part,blank]
    intro j hj
    exact fun h => by subst j; simp at hj
  | succ k ih =>
    rw [advance,forward,List.foldl_append]
    obtain ⟨current,later⟩ := ih (by omega)
    let j : Fin n := ⟨k,ok⟩
    let initial := forward input target (part n k (by omega)) (blank n)
    change ((gate input target j initial) j.succ = true ↔ _) ∧
      ∀ w, k+1 < w.val → gate input target j initial w = false
    constructor
    · have before : initial j.succ = false := later _ (by simp [j])
      have now : initial j.castSucc = true ↔ _ := current
      rw [gate,Function.update_self,before,Bool.false_xor,Bool.and_eq_true,beq_iff_eq,now]
      constructor
      · rintro ⟨prefixEq,here⟩ i hi
        by_cases lt : i.val < k
        · exact prefixEq i lt
        · have eq : i = j := Fin.ext (by change i.val = k;omega)
          exact eq.symm ▸ here
      · intro h
        exact ⟨fun i hi => h i (by omega),h j (by simp [j])⟩
    · intro i hi
      have h : i ≠ j.succ := by intro h;subst i;simp [j] at hi
      rw [gate,Function.update_of_ne h]
      exact later i (by omega)

theorem test (input target : Word n) :
    forward input target (ladder n) (blank n) (Fin.last n) = true ↔ input = target := by
  have all : part n n le_rfl = ladder n := by
    simp [part,ladder]
  rw [← all]
  exact (partial_correct input target n le_rfl).1.trans
    ⟨fun h => funext fun i => h i i.isLt, fun h _ _ => congrFun h _⟩

theorem length (n : ℕ) : (ladder n).length = n := List.length_finRange

end Compare
end Cryptix.CertiAkita.Direct.ExtractMeter
