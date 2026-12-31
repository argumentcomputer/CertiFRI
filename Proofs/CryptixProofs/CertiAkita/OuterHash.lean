import Cryptix.CertiAkita.OuterHash
import Cryptix.CertiAkita.OuterChain
import CryptixProofs.CertiAkita.OuterCompression

/-! # Exact BLAKE2b block boundaries and counters in the outer trace -/

namespace Cryptix.CertiAkita.OuterBlake.Hash

open Cryptix.CertiBlake2b

theorem Blocks.check_iff (p : Blocks) (s : Counter) (i n : Nat)
    (ts : List Segment) (out : Digest64) :
    p.check s i out n ts = true ↔ ts = p.emit s i n ∧
      p.finish (chainBlocks s.1 p.full s.2.1 s.2.2 i n) = out := by
  induction n generalizing s i ts with
  | zero =>
    match ts with
    | [] => simp [check, emit]
    | _ :: _ :: _ => simp [check, emit]
    | [⟨rows,d⟩] =>
      simp only [check, emit, chainBlocks, Bool.and_eq_true, decide_eq_true_eq,
        Compression.check_iff, List.cons.injEq, Segment.mk.injEq, and_true, finish]
      constructor
      · rintro ⟨rfl,hr,hd⟩
        exact ⟨⟨hr,hd.symm⟩,hd⟩
      · rintro ⟨⟨hr,rfl⟩,rfl⟩
        exact ⟨rfl,hr,rfl⟩
  | succ n ih =>
    match ts with
    | [] => simp [check, emit]
    | ⟨rows,d⟩ :: zs =>
      simp only [check, emit, Bool.and_eq_true, Compression.check_iff, ih, chainBlocks,
        List.cons.injEq, Segment.mk.injEq]
      constructor
      · rintro ⟨⟨hr,rfl⟩,hz,h⟩
        exact ⟨⟨⟨hr,rfl⟩,hz⟩,h⟩
      · rintro ⟨⟨⟨hr,rfl⟩,hz⟩,h⟩
        exact ⟨⟨hr,rfl⟩,hz,h⟩

theorem check_iff (init : Digest64) (b : ByteArray) (ts : List Segment) (out : Digest64) :
    check init b ts out = true ↔ ts = trace init b ∧ hashWithInit init b = out := by
  rw [check, Blocks.check_iff, trace, hashWithInit, hashBlocksFrom]
  split
  · next h =>
    simp only [Blocks.finish, blocks, count, h, ↓reduceIte, Nat.zero_sub, Nat.zero_div,
      Nat.mul_zero, chainBlocks]
    rfl
  · next h =>
    simp only [Blocks.finish, blocks, count, h, ↓reduceIte]

/-- The endpoint of an accepted trace for a framed challenge is precisely
the digest the concrete sum-check verifier uses. -/
theorem key_iff {s : OuterRound.Stage} {n : Nat} (k : OuterRound.Key s n)
    (ts : List Segment) (d : Digest64) :
    let init := initState512 ByteArray.empty OuterRound.personal
    check init k.input ts d = true ↔ ts = trace init k.input ∧ k.blake = d :=
  check_iff _ _ _ _

end Cryptix.CertiAkita.OuterBlake.Hash
