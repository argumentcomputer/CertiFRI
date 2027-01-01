import CryptixProofs.CertiAkita.LinkDigestKey
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced
import Cryptix.CertiAkita.Fp128Codec
import Cryptix.CertiBlake2b.Proofs

/-!
# Counting a linked scalar draw

A successful trial forces the first two words of its digest. The
remaining six words are free. The bound is over the original space
of sixteen independent digest answers and includes exhaustion.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkDigest

open Cryptix.CertiBlake2b (Digest64 word64 word64_append_left)
open Cryptix.CertiFRI.Oracle
open Fp128 (F le readScalar?)
open Qrom (Word packWord unpack words)

attribute [local irreducible] readScalar? Digest64.toBytes word64 le

private theorem prefix_word (d : Digest64) (i : ℕ) (hi : i + 8 ≤ 16) :
    word64 (d.toBytes.extract 0 16) i = word64 d.toBytes i := by
  have len := d.toBytes_size
  have join := ByteArray.extract_eq_extract_append_extract
    (a := d.toBytes) (i := 0) (k := d.toBytes.size) 16 (by decide) (by omega)
  rw [ByteArray.extract_zero_size] at join
  have got := word64_append_left (a := d.toBytes.extract 0 16)
    (b := d.toBytes.extract 16 d.toBytes.size) (i := i)
    (by rw [ByteArray.size_extract]; omega)
  rw [← join] at got
  exact got.symm

private def encoded (x : F) : Word :=
  packWord (word64 (le 16 x.val) 0) (word64 (le 16 x.val) 8)

theorem digest_rate (x : F) :
    FractionLE (fun d : Digest64 => readScalar? d.toBytes 0 = some x) (1/(2:ℝ)^128) := by
  have low : Balanced (fun d : Digest64 => (unpack d).1) :=
    Balanced.fst.comp (Balanced.of_equiv words)
  have rate := (FractionLE.eq (encoded x)).comap low
  have card : Fintype.card Word = 2^128 := Fintype.card_fin _
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at rate
  refine rate.mono_left ?_
  intro d hd
  have bytes : d.toBytes.extract 0 16 = le 16 x.val := (Fp128.readScalar?_iff ..).mp hd
  rw [encoded,← bytes,prefix_word d 0 (by decide),prefix_word d 8 (by decide),
    (Digest64.word64_toBytes d).1,(Digest64.word64_toBytes d).2.1]
  rfl

theorem trial_rate (x : F) (i : ℕ) (hi : i < 16) :
    FractionLE (fun v : Row => trial v i = some x) (1/(2:ℝ)^128) := by
  simp only [trial,dite_eq_left hi]
  exact (digest_rate x).comap (Balanced.eval (⟨i,hi⟩ : Fin 16))

theorem read_rate (x : F) :
    FractionLE (fun v : Row => read v = some x) (16/(2:ℝ)^128) := by
  have h := FractionLE.exists_mem_list (p := fun i (v : Row) => trial v i = some x)
    (List.range 16) (fun i hi => trial_rate x i (List.mem_range.mp hi))
  refine (h.mono_left (fun _ hv => List.exists_of_findSome?_eq_some hv)).mono_right ?_
  rw [List.length_range,Nat.cast_ofNat,← mul_div_assoc,mul_one]

end Cryptix.CertiAkita.LinkDigest
