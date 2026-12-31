import CryptixProofs.CertiAkita.OracleWindow
import CryptixProofs.CertiAkita.V7PhysicalWindow
import CryptixProofs.CertiAkita.ResponseEquivDigest

/-!
# Simultaneous rejection bound for counter-mode BLAKE2b-512

Fix any round, chaining digest, initial 64-bit counter and word
offset. The 320-word window uses at most 41 consecutive digest
addresses. Within the window the 41 addresses are distinct even
across counter wrap. Averaging the table therefore gives precisely
the independent uniform sampler tape. Union over all 2^643 starting
positions removes any assumption on how these positions were found.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Window

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiBlake2b.P3Bridge
open scoped Classical

set_option exponentiation.threshold 2048

abbrev Reply := Cryptix.CertiBlake2b.Digest64
abbrev Start := UInt64 × Digest64 × UInt64 × Fin 8

theorem count : Fintype.card Start = 2^643 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,card_uint64,card_digest64,
    Fintype.card_fin]
  decide +kernel

theorem distinct (i : UInt64) : Function.Injective (fun t : Fin 41 => i + t.val.toUInt64) := by
  intro a b h
  change i + a.val.toUInt64 = i + b.val.toUInt64 at h
  rw [UInt64.add_right_inj] at h
  have e := congrArg UInt64.toNat h
  change a.val % 2^64 = b.val % 2^64 at e
  rw [Nat.mod_eq_of_lt (a.isLt.trans (by decide)),Nat.mod_eq_of_lt (b.isLt.trans (by decide))] at e
  exact Fin.ext e

variable {X : Type} [Fintype X] [DecidableEq X]
  (addr : UInt64 → Digest64 → UInt64 ↪ X) (eval : (X → Reply) → Physical.Hash)
  (reads : ∀ H r d i, eval H (.squeeze r d i) = toP3Digest (H (addr r d i)))

include reads

theorem uniform (r : UInt64) (d : Digest64) (i : UInt64) (j : Fin 8)
    (test : V7Sample.Tape 320 → ℝ) :
    avg (fun H => test (Physical.window (eval H) r d i j)) = avg test := by
  let e : Fin 41 ↪ X := ⟨fun t => addr r d (i+t.val.toUInt64),
    (addr r d).injective.comp (distinct i)⟩
  let convert : (Fin 41 → Reply) ≃ (Fin 41 → Digest64) :=
    Equiv.piCongrRight fun _ => Qrom.ResponseEquiv.digest
  let F := fun v : Fin 41 → Digest64 => test (Physical.gather j v)
  simp only [Physical.window,reads]
  exact (Qrom.Window.uniform e (fun v => F (convert v))).trans
    ((avg_equiv convert F).trans (Physical.gather_average j test))

def flag (P : Prop) : ℝ := if P then 1 else 0

def loss : ℝ := 5 / ((2^2048 : ℕ) : ℝ)

omit reads in
private theorem rate (n : ℕ) (positive : n ≠ 0) :
    avg (fun t : V7Sample.Tape (5*n) => flag (V7Sample.ext n t = none)) <
      5 / 2^(32*n) := by
  refine lt_of_eq_of_lt ?_ (V7Sample.ext_lt positive)
  apply congrArg avg
  funext t
  by_cases yes : V7Sample.ext n t = none
  · simp only [flag,yes,ite_true]
  · simp only [flag,ite_eq_right yes]

omit reads in
private theorem transfer {D T : Type} [Fintype D] [Fintype T] (f : T → Prop) (g : D → T)
    (uniform : ∀ test : T → ℝ, avg (fun x => test (g x)) = avg test)
    (δ : ℝ) (small : avg (fun t => flag (f t)) < δ) :
    avg (fun x => flag (f (g x))) < δ :=
  (uniform (fun t => flag (f t))).trans_lt small

def fails (a : Start) (H : X → Reply) := V7Sample.ext 64
  (Physical.window (eval H) a.1 a.2.1 a.2.2.1 a.2.2.2) = none

theorem single (a : Start) :
    avg (fun H => flag (fails eval a H)) < loss := by
  let g := fun H => Physical.window (eval H) a.1 a.2.1 a.2.2.1 a.2.2.2
  refine transfer (fun t : V7Sample.Tape 320 => V7Sample.ext 64 t = none) g
    (uniform addr eval reads a.1 a.2.1 a.2.2.1 a.2.2.2) loss ?_
  rw [loss,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2048 : ℕ) = 32*64 from rfl]
  change avg (fun t : V7Sample.Tape (5*64) => flag (V7Sample.ext 64 t = none)) < 5 / 2^(32*64)
  generalize h : (64 : ℕ) = n
  exact rate n (by omega)

theorem simultaneous :
    avg (fun H => if Physical.Exhausted (eval H) then (1:ℝ) else 0) ≤ 1/2^1402 := by
  have eq : ∀ H, Physical.Exhausted (eval H) ↔ ∃ a, fails eval a H := by
    intro H
    exact ⟨fun ⟨r,d,i,j,lost⟩ => ⟨(r,d,i,j),lost⟩,
      fun ⟨⟨r,d,i,j⟩,lost⟩ => ⟨r,d,i,j,lost⟩⟩
  simp only [eq]
  refine (Qrom.Window.union (fails eval) (ε := loss) (fun a => (single addr eval reads a).le)).trans ?_
  rw [count,Nat.cast_pow,Nat.cast_ofNat,loss,Nat.cast_pow,Nat.cast_ofNat]
  norm_num

theorem adaptive {W : Type} [Fintype W] (A : Qrom.Prover X Reply W) (Q : ℕ)
    (event : W → (X → Reply) → Prop)
    (lost : ∀ w H, event w H → Physical.Exhausted (eval H)) :
    Qrom.probability A Qrom.xor Q event ≤ 1/2^1402 :=
  (Qrom.Window.table_bound A Qrom.xor Q event _ lost).trans (simultaneous addr eval reads)

end Cryptix.CertiAkita.V7.Window
