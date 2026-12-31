import Cryptix.CertiAkita.OuterKey

/-!
# Fixed-width layer framing for the indexed GKR verifier

Keep the original chain and child encoding. Each mixing or folding draw
adds exactly one four-byte work nonce. A binary layer has no high draw.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128

def layerSize (fan : Fan) (n : Nat) := 4 + fan.size n + 4 * fan.bits

def byteSize : Nat → Nat
  | 0 => 32
  | 1 => 32 + layerSize .two 0
  | d+2 => byteSize d + layerSize .four d

structure Packet (fan : Fan) where
  chain : ByteArray
  children : Children
  mc : Nonce
  lo : Nonce
  hi : Nonce
  shape : children.fan = fan

def zeroNonce : Nonce := ⟨ByteArray.mk #[0,0,0,0],rfl⟩

def nonce? (b : ByteArray) (i : Nat) : Option Nonce :=
  let x := b.extract i (i+4)
  if h : x.size = 4 then some ⟨x,h⟩ else none

def parse? (fan : Fan) (n : Nat) (b : ByteArray) : Option (Packet fan) := do
  if b.size != layerSize fan n then return ← none
  let cut := 4 + fan.size n
  let mc ← nonce? b 0
  let (proof,c) ← parseLayer? fan n (b.extract 4 cut)
  let lo ← nonce? b cut
  let hi ← if fan = .four then nonce? b (cut+4) else some zeroNonce
  if h : c.fan = fan then return ⟨proof,c,mc,lo,hi,h⟩ else none

/-- The binary fan transmits only the low folding nonce. The parser
fills the high slot with `zeroNonce` so the decoded record is canonical. -/
def Packet.encode {fan : Fan} (x : Packet fan) : ByteArray :=
  (x.mc.val ++ (x.chain ++ x.children.encode)) ++
    (x.lo.val ++ if fan = .four then x.hi.val else ByteArray.empty)

private theorem head_size {fan : Fan} (x : Packet fan) (n : Nat)
    (len : x.chain.size = n * fan.stage.size) :
    (x.mc.val ++ (x.chain ++ x.children.encode)).size = 4 + fan.size n := by
  rw [ByteArray.size_append, ByteArray.size_append, x.mc.property, len, Children.size, x.shape]
  rfl

theorem Packet.encode_size {fan : Fan} (x : Packet fan) (n : Nat)
    (len : x.chain.size = n * fan.stage.size) : x.encode.size = layerSize fan n := by
  rw [encode, ByteArray.size_append, head_size x n len, ByteArray.size_append, x.lo.property]
  cases fan <;> simp [layerSize, Fan.bits, x.hi.property]

theorem nonce_iff (b : ByteArray) (i : Nat) (x : Nonce) :
    nonce? b i = some x ↔ b.extract i (i+4) = x.val := by
  unfold nonce?
  dsimp only
  split
  · rw [Option.some.injEq]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · next h =>
    exact iff_of_false (by simp) (fun eq => h ((congrArg ByteArray.size eq).trans x.property))

private theorem split_bytes (b : ByteArray) (i j k : Nat) (a c : ByteArray)
    (ij : i ≤ j) (jk : j ≤ k) (endp : k ≤ b.size) (len : a.size = j-i) :
    b.extract i k = a ++ c ↔ b.extract i j = a ∧ b.extract j k = c := by
  rw [ByteArray.extract_eq_extract_append_extract j ij jk]
  constructor
  · intro h
    have left := ByteArray.append_inj_left h (by rw [ByteArray.size_extract, len]; omega)
    rw [left, ByteArray.append_right_inj] at h
    exact ⟨left,h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem bind_pair {α β : Type} (p : Prop) [Decidable p]
    (u v : Option α) (f : α → Option β) :
    (if p then u.bind f else v.bind f) = (if p then u else v).bind f := by
  split <;> rfl

private theorem parse_parts (fan : Fan) (n : Nat) (b : ByteArray) (x : Packet fan) :
    parse? fan n b = some x ↔
      b.size = layerSize fan n ∧ nonce? b 0 = some x.mc ∧
      parseLayer? fan n (b.extract 4 (4+fan.size n)) = some (x.chain,x.children) ∧
      nonce? b (4+fan.size n) = some x.lo ∧
      (if fan = .four then nonce? b (4+fan.size n+4) else some zeroNonce) = some x.hi := by
  constructor
  · intro h
    unfold parse? at h
    split at h
    · cases h
    next size =>
      obtain ⟨mc,hmc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨proof,c⟩,body,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lo,hlo,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only [bind] at h
      rw [bind_pair] at h
      obtain ⟨hi,hhi,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        exact ⟨by simpa using size,hmc,body,hlo,hhi⟩
      · cases h
  · rintro ⟨size,hmc,body,hlo,hhi⟩
    simp only [parse?, size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hmc, body, hlo, bind, pure]
    rw [Option.bind_some, Option.bind_some, Option.bind_some, bind_pair, hhi,
      Option.bind_some, dite_eq_left x.shape]

private theorem suffix_iff (fan : Fan) (n : Nat) (b : ByteArray) (x : Packet fan)
    (size : b.size = layerSize fan n) :
    let cut := 4 + fan.size n
    nonce? b cut = some x.lo ∧
      (if fan = .four then nonce? b (cut+4) else some zeroNonce) = some x.hi ↔
      (fan = .two → x.hi = zeroNonce) ∧
      b.extract cut b.size = x.lo.val ++ (if fan = .four then x.hi.val else ByteArray.empty) := by
  intro cut
  cases fan with
  | two =>
    have endp : b.size = cut + 4 := size
    simp [nonce_iff, endp, and_comm, eq_comm]
  | four =>
    have endp : b.size = cut + 4 + 4 := by
      rw [size, layerSize]
      change cut + 4 * 2 = _
      omega
    simp only [nonce_iff, ↓reduceIte, reduceCtorEq, false_implies, true_and, endp]
    rw [split_bytes _ _ (cut+4) _ _ _ (by omega) (by omega) (by omega)
      (by rw [x.lo.property]; omega)]

/-- Exact layer framing. The nested chain verifier is responsible for
checking its own messages. The child values and nonce slices are canonical. -/
theorem parse_iff (fan : Fan) (n : Nat) (b : ByteArray) (x : Packet fan) :
    parse? fan n b = some x ↔
      b.size = layerSize fan n ∧ x.chain.size = n * fan.stage.size ∧
      (fan = .two → x.hi = zeroNonce) ∧ b = x.encode := by
  rw [parse_parts, nonce_iff, parseLayer_iff]
  refine and_congr_right fun size => ?_
  have tail := suffix_iff fan n b x size
  dsimp only at tail
  rw [tail]
  have cut : 4 + fan.size n ≤ b.size := by rw [size, layerSize]; omega
  have encoded (len : x.chain.size = n * fan.stage.size) :
      b = x.encode ↔
      (b.extract 0 4 = x.mc.val ∧ b.extract 4 (4+fan.size n) = x.chain ++ x.children.encode) ∧
      b.extract (4+fan.size n) b.size =
        x.lo.val ++ (if fan = .four then x.hi.val else ByteArray.empty) := by
    unfold Packet.encode
    conv => lhs; lhs; rw [← ByteArray.extract_zero_size (b := b)]
    rw [split_bytes _ _ (4+fan.size n) _ _ _ (Nat.zero_le _) cut (Nat.le_refl _)
      (head_size x n len), split_bytes _ _ 4 _ _ _ (by decide) (by omega) cut x.mc.property]
  constructor
  · rintro ⟨mc,⟨len,_,body⟩,hi,tail⟩
    exact ⟨len,hi,(encoded len).mpr ⟨⟨mc,body⟩,tail⟩⟩
  · rintro ⟨len,hi,h⟩
    have ⟨⟨mc,body⟩,tail⟩ := (encoded len).mp h
    exact ⟨mc,⟨len,x.shape,body⟩,hi,tail⟩

theorem parse_encode {fan : Fan} (x : Packet fan) (n : Nat)
    (len : x.chain.size = n * fan.stage.size) (hi : fan = .two → x.hi = zeroNonce) :
    parse? fan n x.encode = some x :=
  (parse_iff ..).mpr ⟨x.encode_size n len, len, hi, rfl⟩

theorem encode_parse {fan : Fan} {n : Nat} {b : ByteArray} {x : Packet fan}
    (h : parse? fan n b = some x) : x.encode = b :=
  ((parse_iff ..).mp h).2.2.2.symm

/-- Equal encodings determine the whole canonical packet, including
the implicit high nonce of a binary layer. -/
theorem Packet.encode_injective {fan : Fan} {x y : Packet fan} (n : Nat)
    (hx : x.chain.size = n * fan.stage.size) (hy : y.chain.size = n * fan.stage.size)
    (zx : fan = .two → x.hi = zeroNonce) (zy : fan = .two → y.hi = zeroNonce)
    (same : x.encode = y.encode) : x = y :=
  Option.some.inj ((parse_encode x n hx zx).symm.trans
    ((congrArg (parse? fan n) same).trans (parse_encode y n hy zy)))

end Cryptix.CertiAkita.OuterGkr.V2
