import CryptixProofs.CertiAkita.DirectExtractMeterCompare

/-!
# Fixed windows of the physical query register

A comparison needs only 16 or 32 bytes, including a presence wire
for every byte. The personalization starts at byte zero. Message
offsets are measured after the 16-byte personalization. A truncated
message has absent slots even if some target bytes are zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open LinkDigest (Space)
open Meter (Word)
open ExtractMeter (byteLimit bytes encode keyWidth)

structure Pattern (n : ℕ) where
  wire : Fin n → Fin keyWidth
  target : Word n

namespace Pattern

variable {n m : ℕ}

def input (p : Pattern n) (x : Word keyWidth) : Word n := x ∘ p.wire

def Hit (p : Pattern n) (x : Word keyWidth) := p.input x = p.target

def both (p : Pattern n) (q : Pattern m) : Pattern (n+m) where
  wire := Sum.elim p.wire q.wire ∘ finSumFinEquiv.symm
  target := Sum.elim p.target q.target ∘ finSumFinEquiv.symm

theorem both_hit (p : Pattern n) (q : Pattern m) (x : Word keyWidth) :
    (both p q).Hit x ↔ p.Hit x ∧ q.Hit x := by
  constructor
  · intro h
    constructor
    · funext i
      have e := congrFun h (finSumFinEquiv (.inl i))
      simpa only [input,both,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using e
    · funext i
      have e := congrFun h (finSumFinEquiv (.inr i))
      simpa only [input,both,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] using e
  · rintro ⟨h,k⟩
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=m)).surjective i
    cases j with
    | inl j =>
      simpa only [input,both,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
        using congrFun h j
    | inr j =>
      simpa only [input,both,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
        using congrFun k j

abbrev Width := 16*9

def raw (b : ByteArray) : Word Width :=
  Meter.Packet.bit b ∘ (finProdFinEquiv (m:=16) (n:=9)).symm

private theorem raw_emits (b : ByteArray) (len : b.size ≤ 16) :
    Meter.Packet.Emits (finProdFinEquiv (m:=16) (n:=9)).toEmbedding (raw b) b := by
  refine ⟨len,?_⟩
  intro p
  change Meter.Packet.bit b (finProdFinEquiv.symm (finProdFinEquiv p)) = _
  rw [Equiv.symm_apply_apply]

theorem raw_eq {a b : ByteArray} (ha : a.size ≤ 16) (hb : b.size ≤ 16) :
    raw a = raw b ↔ a = b :=
  ⟨fun h => Meter.Packet.unique (raw_emits a ha) (h.symm ▸ raw_emits b hb),congrArg raw⟩

def window (off : ℕ) (room : off+16 ≤ byteLimit) (tag : ByteArray) : Pattern Width where
  wire i :=
    let p := (finProdFinEquiv (m:=16) (n:=9)).symm i
    finProdFinEquiv (m:=byteLimit) (n:=9) (⟨off+p.1.val,by omega⟩,p.2)
  target := raw tag

private theorem read_bit (b : ByteArray) (off : ℕ) (room : off+16 ≤ byteLimit)
    (i : Fin 16) (j : Fin 9) :
    Meter.Packet.bit b ((⟨off+i.val,by omega⟩ : Fin byteLimit),j) =
      Meter.Packet.bit (b.extract off (off+16)) (i,j) := by
  have present : i.val < (b.extract off (off+16)).size ↔ off+i.val < b.size := by
    rw [ByteArray.size_extract]
    omega
  by_cases hi : off+i.val < b.size
  · simp only [Meter.Packet.bit,dite_eq_left hi,dite_eq_left (present.mpr hi),
      ByteArray.getElem_extract]
  · simp only [Meter.Packet.bit,dite_eq_right hi,dite_eq_right (mt present.mp hi)]

theorem read_window (off : ℕ) (room : off+16 ≤ byteLimit) (tag : ByteArray) (z : Space) :
    (window off room tag).input (encode z) = raw ((bytes z).extract off (off+16)) := by
  funext i
  let p := (finProdFinEquiv (m:=16) (n:=9)).symm i
  let r : Fin byteLimit := ⟨off+p.1.val,by omega⟩
  change encode z (finProdFinEquiv (r,p.2)) = Meter.Packet.bit ((bytes z).extract off (off+16)) p
  exact ((ExtractMeter.emits z).2 (r,p.2)).trans (read_bit _ off room p.1 p.2)

theorem window_hit (off : ℕ) (room : off+16 ≤ byteLimit)
    {tag : ByteArray} (len : tag.size = 16) (z : Space) :
    (window off room tag).Hit (encode z) ↔ (bytes z).extract off (off+16) = tag := by
  rw [Hit,read_window]
  exact raw_eq (by rw [ByteArray.size_extract];omega) len.le

def personal (tag : ByteArray) := window 0 (by decide) tag
def message (off : ℕ) (room : 16+off+16 ≤ byteLimit) (tag : ByteArray) :=
  window (16+off) room tag

theorem personal_hit {tag : ByteArray} (len : tag.size = 16) (z : Space) :
    (personal tag).Hit (encode z) ↔ z.personal = tag := by
  rw [personal,window_hit _ _ len,bytes,ByteArray.extract_append_eq_left z.personalSize.symm]

theorem message_hit (off : ℕ) (room : 16+off+16 ≤ byteLimit)
    {tag : ByteArray} (len : tag.size = 16) (z : Space) :
    (message off room tag).Hit (encode z) ↔ z.message.extract off (off+16) = tag := by
  rw [message,window_hit _ _ len,bytes,ByteArray.extract_append,z.personalSize,
    ByteArray.extract_eq_empty_iff.mpr (by rw [z.personalSize];omega),ByteArray.empty_append,
    show 16+off-16=off by omega,show 16+off+16-16=off+16 by omega]

end Pattern
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
