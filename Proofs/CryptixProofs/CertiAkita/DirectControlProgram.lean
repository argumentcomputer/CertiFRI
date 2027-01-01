import CryptixProofs.CertiAkita.DirectControlState

/-!
# Fixed-query experiments with an explicit final projection

All members of an indexed family use one finite register type.
The classical interpretation maps the final work word to a result.
Any use of this interpretation in a measured comparison is subject
to the corresponding CPU implementation and resource checks.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical

abbrev Law (I α : Type) := I → Hash → (α → ℝ) → ℝ

variable {I α J β : Type}

structure Machine (I α : Type) (q : ℕ) where
  mem : Type
  finite : Fintype mem
  circuit : I → Strategy mem
  calls : ∀ i, (circuit i).calls = q
  read : I → mem → α

attribute [instance] Machine.finite

def Machine.law {q : ℕ} (A : Machine I α q) : Law I α :=
  fun i H f => expect (A.circuit i) H (f ∘ A.read i)

def Can (q : ℕ) (P : Law I α) := ∃ A : Machine I α q, A.law = P

variable {q : ℕ} {P : Law I α}

theorem Can.congr {T : Law I α} (ok : Can q P)
    (eq : ∀ i H f, P i H f = T i H f) : Can q T :=
  (funext fun i => funext fun H => funext (eq i H)) ▸ ok

theorem Can.map (ok : Can q P) (g : J → I) (f : J → α → β) :
    Can q (fun j H r => P (g j) H (r ∘ f j)) := by
  obtain ⟨A,rfl⟩ := ok
  exact ⟨⟨A.mem,A.finite,A.circuit ∘ g,fun j => A.calls (g j),
    fun j => f j ∘ A.read (g j)⟩,rfl⟩

def pureLaw (g : I → α) : Law I α := fun i _ f => f (g i)

def emptyKey : Space := ⟨"IX.Akita.PLane03".toUTF8,.empty,rfl,by decide⟩

def idle (q : ℕ) : Strategy Unit := ⟨(emptyKey,Digest64.zero,()),q,fun _ => []⟩

theorem pure_can (q : ℕ) (g : I → α) : Can q (pureLaw g) := by
  refine ⟨⟨Unit,inferInstance,fun _ => idle q,fun _ => rfl,fun i _ => g i⟩,?_⟩
  funext i H f
  exact expect_const (idle q) H (f (g i))

theorem Can.constant (ok : Can q P) (i : I) (H : Hash) (c : ℝ) :
    P i H (fun _ => c) = c := by
  obtain ⟨M,rfl⟩ := ok
  exact expect_const (M.circuit i) H c

theorem Can.strategy {W : Type} [Fintype W] (A : I → Strategy W) (length : ∀ i, (A i).calls = q) :
    Can q (fun i H f => expect (A i) H f) :=
  ⟨⟨W,inferInstance,A,length,fun _ w => w⟩,rfl⟩

end Cryptix.CertiAkita.Direct.Control
