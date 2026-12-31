import CryptixProofs.CertiAkita.V7MainDrawSize

/-!
# Executable decoders for the round-four and round-five observations

For the singleton route, the shard-index word must be zero. The number
of 40-byte accumulators is derived from the remaining byte length. All
quintic coordinates are decoded canonically and the entire input must
be consumed. Validation of the accumulator count for a particular
shard belongs to the verifier's shape check.
-/

namespace Cryptix.CertiAkita.V7.MainDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Stark
open Physical (Hash Sys State Key bytes Aborted)
open LookupDraw (shared streamAt Phase gammaKey)
open V7Duplex (Attempt Shard)
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder

abbrev Alpha := GoldilocksExt5 × Digest64 × Array GoldilocksExt5

def alphaDecoder (n : ℕ) : Decoder Alpha := do
  let γ ← DrawPins.quintic
  let i ← u64
  ensure (i == 0)
  let d ← Prefix.digest64
  let xs ← many DrawPins.quintic n
  return (γ,d,xs)

def readAlpha? (bs : ByteArray) : Option Alpha :=
  if 112 ≤ bs.size ∧ (bs.size-112)%40 = 0 then
    run (alphaDecoder ((bs.size-112)/40)) bs
  else none

def readZeta? (bs : ByteArray) : Option Digest64 :=
  if bs.size = 64 then run Prefix.digest64 bs else none

private theorem digest_roundtrip : Inverts Prefix.digest64 Prefix.words (fun _ => True) := by
  intro d _ tail
  have word (w : UInt64) := bind_enc (β := Digest64) u64_inverts (UInt64.toNat_lt w)
  simp only [Prefix.digest64,Prefix.words,List.append_assoc,word]
  simp [pure,Decoder.pure,Nat.toUInt64]

theorem alpha_words (γ : GoldilocksExt5) (π : DrawPins.Shard) :
    (alphaBytes γ 0 π).data.toList =
      DrawPins.scalar γ ++ (encU64 0 ++ (Prefix.words π.stage2Commit ++
        encMany DrawPins.scalar π.intermediateAccumulators)) := by
  rw [alpha_layout]
  simp only [ByteArray.data_append,Array.toList_append,DrawPins.scalar_bytes,
    DrawLabel.natural (by decide : 0 < Goldilocks.order),DrawLabel.digest]
  exact congrArg (fun xs => DrawPins.scalar γ ++ (encU64 0 ++ (Prefix.words π.stage2Commit ++ xs)))
    (DrawLabel.list_map _ _ _ (fun x _ => DrawPins.scalar_bytes x))

private theorem parse (γ : GoldilocksExt5) (d : Digest64) (xs : Array GoldilocksExt5)
    (tail : List UInt8) :
    alphaDecoder xs.size
      ((DrawPins.scalar γ ++ (encU64 0 ++ (Prefix.words d ++ encMany DrawPins.scalar xs))) ++ tail)
      = some ((γ,d,xs),tail) := by
  simp only [alphaDecoder,List.append_assoc,bind_enc DrawPins.read_scalar trivial,
    bind_enc u64_inverts (show 0 < 18446744073709551616 by decide),BEq.rfl,
    ensure_true_bind,bind_enc digest_roundtrip trivial,
    bind_many DrawPins.read_scalar (xs := xs) (fun _ _ => trivial) rfl]
  rfl

theorem read_alpha (γ : GoldilocksExt5) (π : DrawPins.Shard) :
    readAlpha? (alphaBytes γ 0 π) = some (γ,π.stage2Commit,π.intermediateAccumulators) := by
  rw [readAlpha?,alpha_length]
  rw [ite_eq_left (by omega),run,alpha_words]
  rw [show (112+40*π.intermediateAccumulators.size-112)/40 = π.intermediateAccumulators.size
    by omega]
  exact runList_of (parse _ _ _ [])

theorem read_zeta (π : DrawPins.Shard) :
    readZeta? (zetaBytes π) = some π.quotientCommit := by
  rw [readZeta?,zeta_length,ite_eq_left rfl,run,zetaBytes,bytes,bytes,ByteArray.append_empty,
    DrawLabel.digest]
  exact runList_of (digest_roundtrip _ trivial [])

theorem alpha_inj {x y : GoldilocksExt5} {π ρ : DrawPins.Shard}
    (h : alphaBytes x 0 π = alphaBytes y 0 ρ) :
    x = y ∧ π.stage2Commit = ρ.stage2Commit ∧
      π.intermediateAccumulators = ρ.intermediateAccumulators := by
  have eq := congrArg readAlpha? h
  simpa only [read_alpha,Option.some.injEq,Prod.mk.injEq] using eq

theorem zeta_inj {π ρ : DrawPins.Shard} (h : zetaBytes π = zetaBytes ρ) :
    π.quotientCommit = ρ.quotientCommit := by
  have eq := congrArg readZeta? h
  simpa only [read_zeta,Option.some.injEq] using eq

end Cryptix.CertiAkita.V7.MainDraw
