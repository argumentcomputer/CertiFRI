import CryptixProofs.CertiAkita.V7RowLocalFrame
import CryptixProofs.CertiAkita.V7FoldHistoryRead
import CryptixProofs.CertiAkita.V7TensorHistoryRead

/-!
# The commitment roots named by a single recorded absorption

The round selects a preamble, stage-two, or single digest decoder.
Even for malformed bytes each parent names at most one root in
addition to the optional fixed commitment of the public key.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLink

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open DrawPins (Header Shard)
open WireHash (Table)
open Physical (Key)
open PrefixChain (Parent parent x₁ x₂ x₃ x₄)
open Recovery (Witness target)

def stageOne (sys : System5) (vk : Digest64) (q : Key) : Option Digest64 :=
  ((DrawLabel.readKey? (Profile.capped sys) vk q).bind fun pre => pre.headers[0]?).map
    (fun hdr => hdr.stage1Commit)

def decode (sys : System5) (vk : Digest64) : Key → Option Digest64
  | .absorb r prev bs =>
    if r = 1 then stageOne sys vk (.absorb r prev bs)
    else if r = 4 then (MainDraw.readAlpha? bs).map (fun x => x.2.1)
    else MainDraw.readZeta? bs
  | .squeeze _ _ _ => none

def refs (sys : System5) (extra : ℕ) (vk : Digest64) (m : Parent sys extra) : List Digest64 :=
  sys.preprocessedCommit.toList ++ (decode sys vk (parent sys extra m)).toList

private theorem len (v : Option Digest64) : v.toList.length ≤ 1 := by
  cases v <;> simp

theorem refs_length (sys : System5) (extra : ℕ) (vk : Digest64) (m : Parent sys extra) :
    (refs sys extra vk m).length ≤ 2 := by
  rw [refs,List.length_append]
  exact Nat.add_le_add (len _) (len _)

variable {sys : System5} {extra : ℕ} {vk : Digest64} {b : BatchBounds}
  {m : Parent sys extra} {r : Digest64}

theorem fixed (h : r ∈ (Profile.capped sys).preprocessedCommit.toList) :
    r ∈ refs sys extra vk m := List.mem_append_left _ h

theorem selected (h : decode sys vk (parent sys extra m) = some r) :
    r ∈ refs sys extra vk m := by
  rw [refs]
  apply List.mem_append_right
  rw [h]
  exact List.mem_singleton_self _

theorem first {a : Sponge.Attempt} {hdr : Header} {H : Physical.Hash}
    (key : FixedKey.check (Profile.capped sys) b = true)
    (valid : PinDraw.Valid sys b a.batch.preamble)
    (hh : a.batch.preamble.headers[0]? = some hdr)
    (eq : parent sys extra m = Physical.nextKey H (Profile.capped sys) vk a) :
    hdr.stage1Commit ∈ refs sys extra vk m := by
  apply selected
  rw [eq,Physical.nextKey,decode,ite_eq_left rfl]
  change stageOne sys vk (Physical.nextKey H (Profile.capped sys) vk a) = _
  rw [stageOne,valid.parse (a := a) vk key H]
  simp only [Option.bind_some,hh,Option.map_some]

theorem second {π : Shard} {d : Digest64} {γ : GoldilocksExt5}
    (eq : parent sys extra m = .absorb 4 d (MainDraw.alphaBytes γ 0 π)) :
    π.stage2Commit ∈ refs sys extra vk m := by
  apply selected
  rw [eq,decode,ite_eq_right (by decide),ite_eq_left rfl,MainDraw.read_alpha,Option.map_some]

theorem quotient {π : Shard} {d : Digest64}
    (eq : parent sys extra m = .absorb 5 d (MainDraw.zetaBytes π)) :
    π.quotientCommit ∈ refs sys extra vk m := by
  apply selected
  rw [eq,decode,ite_eq_right (by decide),ite_eq_right (by decide),MainDraw.read_zeta]

theorem commitment {T : Physical.Hash} {d : Digest64} {cs : Array Digest64}
    {ws : Array Goldilocks} {i : ℕ} (bound : i ≤ 32)
    (eq : parent sys extra m = RecoverLoop.key T d cs ws i) :
    cs.getD i default ∈ refs sys extra vk m := by
  have value : (7+i:ℕ).toUInt64.toNat = 7+i := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat_of_lt' (by change 7+i < 2^64;omega)]
  have ne (j : UInt64) (lt : j.toNat < 7) : (7+i:ℕ).toUInt64 ≠ j := by
    intro same
    rw [same] at value
    omega
  apply selected
  rw [eq,RecoverLoop.key,decode,ite_eq_right (ne 1 (by decide)),ite_eq_right (ne 4 (by decide))]
  exact RecoverLoop.decode_msg cs ws i

end Cryptix.CertiAkita.V7.RowLink
