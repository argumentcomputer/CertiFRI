import CryptixProofs.CertiAkita.V7RecoverTensorLimit
import CryptixProofs.CertiAkita.V7Fair

/-!
# Counting the two tensor vectors on a fresh physical digest row

The first tape split reserves the opening suffix for the second split.
Both are permutations, even on rejection. The successful output is
subuniform under a uniform row, with no conditioning on its success.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TensorProjection

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri
open Cryptix.CertiBlake2b.P3Bridge
open Oracle (FractionLE Balanced)
open PcsRbr (TensorChal)
open V7Duplex.Pack (collect)
open V7Sample (Tape)
open RecoverTensor (Row)
open scoped Classical

def draw (t : Tape 320) := (V7Sample.ext 64 t).map GoldilocksExt5.toModel

theorem draw_rate : Fair.Subuniform draw := by
  apply Fair.of_avg
  intro x
  exact (V7Sample.words_average 40 (fun t => if draw t = some x then (1:ℝ) else 0)).symm.trans_le
    (V7Sample.extModel_le x)

abbrev Windows (c o : ℕ) := (Fin c → Tape 320) × (Fin o → Tape 320)

def windows (c o : ℕ) (xs : Tape (0+320*o+320*c)) : Windows c o :=
  let split := collect (0+320*o) c c xs
  (split.1,(collect 0 o o split.2).1)

theorem windows_balanced (c o : ℕ) : Balanced (windows c o) := by
  have second : Balanced (fun xs => (collect 0 o o xs).1) :=
    Balanced.fst.comp (Balanced.of_equiv (collect 0 o o))
  exact (Balanced.id.prodMap second).comp (Balanced.of_equiv (collect (0+320*o) c c))

def raw (n : ℕ) (row : Row) := RecoverTensor.tape (RecoverTensor.extend row) n

theorem raw_eq {n : ℕ} (fit : n ≤ 1280 * 8) (row : Row) :
    raw n row = V7Sample.unpack 1280 (toP3Digest ∘ row) ∘ Fin.castLE fit := by
  funext i
  have limit : (i.val/8).toUInt64.toNat = i.val/8 :=
    Nat.mod_eq_of_lt (by omega : i.val/8 < 2^64)
  have ok : (i.val/8).toUInt64.toNat < 1280 := by omega
  rw [raw,RecoverTensor.tape,RecoverTensor.extend,dite_eq_left ok]
  simp only [limit]
  rfl

theorem raw_balanced {n : ℕ} (fit : n ≤ 1280 * 8) : Balanced (raw n) := by
  rw [show raw n = fun row =>
    V7Sample.unpack 1280 (toP3Digest ∘ row) ∘ Fin.castLE fit from funext (raw_eq fit)]
  exact (Balanced.precomp_injective (Fin.castLE_injective fit)).comp
    ((Balanced.of_equiv (V7Sample.unpack 1280)).comp
      (Balanced.of_equiv Qrom.ResponseEquiv.digest).postcomp)

def vector (c o : ℕ) (row : Row) :=
  Fair.prod (Fair.collect c draw) (Fair.collect o draw)
    (windows c o (raw (0+320*o+320*c) row))

theorem vector_rate {c o : ℕ} (fit : c+o ≤ 32) : Fair.Subuniform (vector c o) := by
  have small : 0+320*o+320*c ≤ 1280 * 8 := by omega
  exact ((draw_rate.collect c).prod (draw_rate.collect o)).precomp
    ((windows_balanced c o).comp (raw_balanced small))

end Cryptix.CertiAkita.V7.TensorProjection
