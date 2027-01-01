import CryptixProofs.CertiAkita.DirectPairWireBits

/-!
# Decoding uniqueness of the two paired evidence payloads

A row carries one setup-width bit, 24 bits each for dimension and
column count, a 48-bit bound, then both full vectors. A digest pair
carries the 16-byte personalization and both complete input frames.
Each byte slot is self-delimiting. Padding fills the unused tail.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F)
open Meter (Word)
open QuadSuccessor (Columns)

namespace Wire

def RowFits (d n bound : ℕ) := d < 2^24 ∧ n < 2^24 ∧ bound < 2^48 ∧ n*d ≤ cells

instance (d n b : ℕ) : Decidable (RowFits d n b) := by unfold RowFits; infer_instance

def DigestFits (tag a b : ByteArray) :=
  tag.size = 16 ∧ a.size ≤ message ∧ b.size ≤ message

instance (tag a b : ByteArray) : Decidable (DigestFits tag a b) := by
  unfold DigestFits
  infer_instance

def row (wide : Bool) (d n bound : ℕ) (left right : Columns d n) : Word dataBits :=
  cat (m:=1) (fun _ => wide)
    (cat (number 24 d) (cat (number 24 n) (cat (number 48 bound)
      (cat (columns left) (columns right)))))

def digest (tag left right : ByteArray) : Word dataBits :=
  pad dataBits (cat (bytes 16 tag) (cat (bytes message left) (bytes message right)))

theorem row_unique {wide wide' : Bool} {d n b d' n' b' : ℕ}
    {x y : Columns d n} {x' y' : Columns d' n'}
    (left : RowFits d n b) (right : RowFits d' n' b')
    (same : row wide d n b x y = row wide' d' n' b' x' y') :
    Output.row wide d n b x y = Output.row wide' d' n' b' x' y' := by
  unfold row at same
  obtain ⟨hflag,body⟩ := halves same
  obtain ⟨hd,tail⟩ := halves body
  obtain ⟨hn,values⟩ := halves tail
  obtain ⟨hb,rest⟩ := halves values
  have flag : wide = wide' := congrFun hflag 0
  have dim := number_inj left.1 right.1 hd
  have count := number_inj left.2.1 right.2.1 hn
  have bound := number_inj left.2.2.1 right.2.2.1 hb
  subst wide' d' n' b'
  obtain ⟨h₁,h₂⟩ := halves rest
  rw [columns_inj left.2.2.2 h₁,columns_inj left.2.2.2 h₂]

theorem digest_unique {tag tag' x y x' y' : ByteArray}
    (left : DigestFits tag x y) (right : DigestFits tag' x' y')
    (same : digest tag x y = digest tag' x' y') :
    Output.digest tag x y = Output.digest tag' x' y' := by
  have fit : 16*9 + (message*9 + message*9) ≤ dataBits := by decide +kernel
  obtain ⟨head,rest⟩ := halves (pad_inj fit same)
  obtain ⟨h₁,h₂⟩ := halves rest
  rw [bytes_inj left.1.le right.1.le head,bytes_inj left.2.1 right.2.1 h₁,
    bytes_inj left.2.2 right.2.2 h₂]

end Wire
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
