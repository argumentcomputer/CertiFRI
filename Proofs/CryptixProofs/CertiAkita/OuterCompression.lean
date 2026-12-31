import Cryptix.CertiAkita.OuterCompression
import CryptixProofs.CertiAkita.OuterBlake

/-!
# Exactness of all twelve BLAKE2b rounds

Accepted traces have the prescribed order, carries, intermediate bits
and message schedule. The final digest is the output of CertiBlake2b.
-/

namespace Cryptix.CertiAkita.OuterBlake.Compression

open Cryptix.CertiBlake2b

theorem col_iff (t : Four) (s : Working) (m : Block) :
    t.colOK s m = true ↔ t = columns s m := by
  cases t
  simp only [Four.colOK, Bool.and_eq_true, Row.check_iff, columns, Four.mk.injEq, and_assoc]

theorem diag_iff (t : Four) (s : Working) (m : Block) :
    t.diagOK s m = true ↔ t = diagonals s m := by
  cases t
  simp only [Four.diagOK, Bool.and_eq_true, Row.check_iff, diagonals, Four.mk.injEq, and_assoc]

theorem col_out (s : Working) (m : Block) :
    (columns s m).colOut = roundCol s m := by
  simp only [columns, Four.colOut, witness_result, roundCol]

theorem diag_out (s : Working) (m : Block) :
    (diagonals s m).diagOut = roundDiag s m := by
  simp only [diagonals, Four.diagOut, witness_result, roundDiag]

theorem Round.check_iff (t : Round) (i : Nat) (s : Working) (m : Block) :
    t.check i s m = true ↔ t =
      ⟨Compression.columns s (sigmaBlock i m),Compression.diagonals (roundCol s (sigmaBlock i m)) (sigmaBlock i m)⟩ := by
  cases t
  simp only [check, Bool.and_eq_true, col_iff, diag_iff, Round.mk.injEq]
  constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,by simpa only [col_out] using h⟩

theorem replay_iff (i : Nat) (ts : List Round) (s : Working) (m : Block) (v : Working) :
    replay i ts s m = some v ↔
      ts = generate i ts.length s m ∧ roundsFrom i ts.length s m = v := by
  induction ts generalizing i s with
  | nil => simp [replay, generate, roundsFrom]
  | cons t ts ih =>
    rw [replay, List.length_cons, generate, roundsFrom, List.cons.injEq]
    split
    · next h =>
      rw [ih, (t.check_iff i s m).mp h]
      simp only [diag_out, round, true_and]
    · next h =>
      rw [t.check_iff] at h
      simp only [h, false_and, reduceCtorEq]

/-- A fixed compression input uniquely specifies all 96 checked rows
and the output, including the high counter word and final-block flag. -/
theorem check_iff (h : Digest64) (m : Block) (lo hi : UInt64) (last : Bool)
    (ts : List Round) (expected : Digest64) :
    check h m lo hi last ts expected = true ↔
      ts = trace h m lo hi last ∧ compress h m lo hi last = expected := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, replay_iff,
    decide_eq_true_eq, compress, rounds12, trace]
  constructor
  · rintro ⟨len,v,⟨he,ho⟩,hv⟩
    rw [len] at he ho
    exact ⟨he, by rw [ho,hv]⟩
  · rintro ⟨rfl,hv⟩
    rw [length]
    exact ⟨rfl,_,⟨rfl,rfl⟩,hv⟩

end Cryptix.CertiAkita.OuterBlake.Compression
