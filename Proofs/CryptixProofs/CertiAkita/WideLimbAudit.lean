import CryptixProofs.CertiAkita.WideLimbBridge
import CryptixProofs.CertiAkita.WideLimbExt

/-! High-byte reconstruction for the wide CPU verifier trace. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.WideLimb.Scale.bits : Cryptix.CertiAkita.WideLimb.Scale → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.WideLimb.Scale.address => 16
  | Cryptix.CertiAkita.WideLimb.Scale.clock => 24
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Scale.bits

/--
info: def Cryptix.CertiAkita.WideLimb.Scale.radix : Cryptix.CertiAkita.WideLimb.Scale → ℕ :=
fun s => 2 ^ s.bits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Scale.radix

/--
info: def Cryptix.CertiAkita.WideLimb.Scale.inverse : Cryptix.CertiAkita.WideLimb.Scale → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.WideLimb.Scale.address => 18446462594437939201
  | Cryptix.CertiAkita.WideLimb.Scale.clock => 18446742969902956801
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Scale.inverse

/--
info: def Cryptix.CertiAkita.WideLimb.xorEntry : ℕ →
  Cryptix.CertiFRI.P3.GoldilocksField →
    Cryptix.CertiFRI.P3.GoldilocksField → Cryptix.CertiFRI.P3.GoldilocksField → Prop :=
fun tag x y z => tag = Cryptix.CertiWHIR.Ext5Air.tagXor ∧ ∃ a b, a < 256 ∧ b < 256 ∧ x = ↑a ∧ y = ↑b ∧ z = ↑(a ^^^ b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.xorEntry

/--
info: def Cryptix.CertiAkita.WideLimb.high : Cryptix.CertiAkita.WideLimb.Scale →
  Cryptix.CertiFRI.P3.GoldilocksField → ℕ → Cryptix.CertiFRI.P3.GoldilocksField :=
fun s x lo => (x - ↑lo) * ↑s.inverse
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.high

/--
info: def Cryptix.CertiAkita.WideLimb.lookup : Cryptix.CertiAkita.WideLimb.Scale →
  Cryptix.CertiFRI.P3.GoldilocksField → ℕ → Prop :=
fun s x lo =>
  Cryptix.CertiAkita.WideLimb.xorEntry Cryptix.CertiWHIR.Ext5Air.tagXor (Cryptix.CertiAkita.WideLimb.high s x lo) 0
    (Cryptix.CertiAkita.WideLimb.high s x lo)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.lookup

/--
info: def Cryptix.CertiAkita.WideLimb.rowBits : ℕ → Array Cryptix.CertiFRI.P3.Goldilocks :=
fun g => Array.ofFn fun i => Cryptix.CertiFRI.P3.Goldilocks.ofNat (g >>> ↑i % 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.rowBits

/--
info: def Cryptix.CertiAkita.WideLimb.supplied : Cryptix.CertiFRI.P3.Goldilocks → Prop :=
fun x =>
  ∃ g < 4096, ∃ j, Cryptix.CertiWHIR.Blake2b512Air.xorLutTriple (Cryptix.CertiAkita.WideLimb.rowBits g) j = (x, 0, x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.supplied

/--
info: def Cryptix.CertiAkita.WideLimb.wordHigh : Cryptix.CertiAkita.WideLimb.Scale →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks :=
fun s full low => (full - low) * Cryptix.CertiFRI.P3.Goldilocks.ofNat s.inverse
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.wordHigh

/--
info: def Cryptix.CertiAkita.WideLimb.pack2 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks :=
fun a b => a + Cryptix.CertiFRI.P3.Goldilocks.ofNat 256 * b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.pack2

/--
info: def Cryptix.CertiAkita.WideLimb.pack3 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks :=
fun a b c => Cryptix.CertiAkita.WideLimb.pack2 a b + Cryptix.CertiFRI.P3.Goldilocks.ofNat 65536 * c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.pack3

/--
info: def Cryptix.CertiAkita.WideLimb.Clock : Cryptix.CertiFRI.P3.Goldilocks → Prop :=
fun x =>
  ∃ a b c,
    Cryptix.CertiAkita.WideLimb.supplied a ∧
      Cryptix.CertiAkita.WideLimb.supplied b ∧
        Cryptix.CertiAkita.WideLimb.supplied c ∧
          Cryptix.CertiAkita.WideLimb.supplied
            (Cryptix.CertiAkita.WideLimb.wordHigh Cryptix.CertiAkita.WideLimb.Scale.clock x
              (Cryptix.CertiAkita.WideLimb.pack3 a b c))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Clock

/--
info: def Cryptix.CertiAkita.WideLimb.Prior : Cryptix.CertiFRI.P3.Goldilocks → Prop :=
fun prev => prev = 0 ∨ ∃ step, Cryptix.CertiAkita.WideLimb.Clock step ∧ prev = step + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Prior

/--
info: def Cryptix.CertiAkita.WideLimb.inverseWord : Cryptix.CertiAkita.WideLimb.Scale → UInt64 :=
fun s =>
  have p := 18446744069414584321;
  p - (p - 1) >>> s.bits.toUInt64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.inverseWord

/--
info: def Cryptix.CertiAkita.WideLimb.addressHigh : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks :=
fun x a b =>
  (x - (a + Cryptix.CertiFRI.P3.Goldilocks.ofUInt64 256 * b)) *
    Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      (Cryptix.CertiAkita.WideLimb.inverseWord Cryptix.CertiAkita.WideLimb.Scale.address)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.addressHigh

/--
info: def Cryptix.CertiAkita.WideLimb.upperByte32 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks →
    Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks :=
fun x a b c =>
  (x - (a + Cryptix.CertiFRI.P3.Goldilocks.ofUInt64 256 * b + Cryptix.CertiFRI.P3.Goldilocks.ofUInt64 65536 * c)) *
    Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      (Cryptix.CertiAkita.WideLimb.inverseWord Cryptix.CertiAkita.WideLimb.Scale.clock)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.upperByte32

/--
info: def Cryptix.CertiAkita.WideLimb.Checked24 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Prop :=
fun x a b =>
  Cryptix.CertiAkita.WideLimb.supplied a ∧
    Cryptix.CertiAkita.WideLimb.supplied b ∧
      Cryptix.CertiAkita.WideLimb.supplied (Cryptix.CertiAkita.WideLimb.addressHigh x a b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Checked24

/--
info: def Cryptix.CertiAkita.WideLimb.Checked32 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → Prop :=
fun x a b c =>
  Cryptix.CertiAkita.WideLimb.supplied a ∧
    Cryptix.CertiAkita.WideLimb.supplied b ∧
      Cryptix.CertiAkita.WideLimb.supplied c ∧
        Cryptix.CertiAkita.WideLimb.supplied (Cryptix.CertiAkita.WideLimb.upperByte32 x a b c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.Checked32

/--
info: def Cryptix.CertiAkita.WideLimb.extHigh : Cryptix.CertiAkita.WideLimb.Scale →
  Cryptix.CertiFRI.P3.Fp5Model → ℕ → Cryptix.CertiFRI.P3.Fp5Model :=
fun s x lo => (x - ↑lo) * ↑s.inverse
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.extHigh

/--
info: def Cryptix.CertiAkita.WideLimb.extLookup : Cryptix.CertiAkita.WideLimb.Scale →
  Cryptix.CertiFRI.P3.Fp5Model → ℕ → Prop :=
fun s x lo =>
  ∃ z,
    Cryptix.CertiAkita.WideLimb.xorEntry Cryptix.CertiWHIR.Ext5Air.tagXor z 0 z ∧
      Cryptix.CertiAkita.WideLimb.extHigh s x lo = Cryptix.CertiFRI.P3.Fp5Model.embedHom z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.extLookup

/--
info: def Cryptix.CertiAkita.WideLimb.extWordHigh : Cryptix.CertiAkita.WideLimb.Scale →
  Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun s full low =>
  (full - low) * Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat s.inverse)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.extWordHigh

/--
info: def Cryptix.CertiAkita.WideLimb.extSupplied : Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun x => ∃ b, Cryptix.CertiAkita.WideLimb.supplied b ∧ x = Cryptix.CertiFRI.P3.GoldilocksExt5.embed b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideLimb.extSupplied

/--
info: Cryptix.CertiAkita.WideLimb.constants : Cryptix.CertiAkita.WideLimb.Scale.address.inverse = 18446462594437939201 ∧
  Cryptix.CertiAkita.WideLimb.Scale.clock.inverse = 18446742969902956801 ∧ Cryptix.CertiWHIR.Ext5Air.tagXor = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.constants

/--
info: Cryptix.CertiAkita.WideLimb.inverse_canonical : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale),
  s.inverse < Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.inverse_canonical

/--
info: Cryptix.CertiAkita.WideLimb.inverse_exec : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale),
  Cryptix.CertiFRI.P3.Goldilocks.ofNat s.inverse * Cryptix.CertiFRI.P3.Goldilocks.ofNat s.radix = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.inverse_exec

/--
info: Cryptix.CertiAkita.WideLimb.inverse_mul : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale), ↑s.inverse * ↑s.radix = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.inverse_mul

/--
info: Cryptix.CertiAkita.WideLimb.inverse_eq : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale), ↑s.inverse = (↑s.radix)⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.inverse_eq

/--
info: Cryptix.CertiAkita.WideLimb.below_order : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale),
  2 ^ (s.bits + 8) < Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.below_order

/--
info: Cryptix.CertiAkita.WideLimb.bound : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale) {lo b : ℕ},
  lo < s.radix → b < 256 → lo + s.radix * b < 2 ^ (s.bits + 8)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.bound

/--
info: Cryptix.CertiAkita.WideLimb.xor_zero_iff : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  Cryptix.CertiAkita.WideLimb.xorEntry Cryptix.CertiWHIR.Ext5Air.tagXor x 0 x ↔ ∃ b < 256, x = ↑b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.xor_zero_iff

/--
info: Cryptix.CertiAkita.WideLimb.high_eq : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (x : Cryptix.CertiFRI.P3.GoldilocksField) (lo b : ℕ),
  Cryptix.CertiAkita.WideLimb.high s x lo = ↑b ↔ x = ↑(lo + s.radix * b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.high_eq

/--
info: Cryptix.CertiAkita.WideLimb.reconstruct : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (x : Cryptix.CertiFRI.P3.GoldilocksField) {lo : ℕ},
  lo < s.radix → (Cryptix.CertiAkita.WideLimb.lookup s x lo ↔ ∃ b < 256, ZMod.val x = lo + s.radix * b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.reconstruct

/--
info: Cryptix.CertiAkita.WideLimb.lookup_iff : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (x : Cryptix.CertiFRI.P3.GoldilocksField) {lo : ℕ},
  lo < s.radix → (Cryptix.CertiAkita.WideLimb.lookup s x lo ↔ ZMod.val x < 2 ^ (s.bits + 8) ∧ ZMod.val x % s.radix = lo)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.lookup_iff

/--
info: Cryptix.CertiAkita.WideLimb.high_val : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (x : Cryptix.CertiFRI.P3.GoldilocksField) {lo : ℕ},
  lo < s.radix →
    Cryptix.CertiAkita.WideLimb.lookup s x lo →
      ZMod.val (Cryptix.CertiAkita.WideLimb.high s x lo) = ZMod.val x / s.radix ∧
        ZMod.val (Cryptix.CertiAkita.WideLimb.high s x lo) < 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.high_val

/--
info: Cryptix.CertiAkita.WideLimb.inverse_formula : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale),
  s.inverse = Cryptix.CertiFRI.P3.Goldilocks.order - (Cryptix.CertiFRI.P3.Goldilocks.order - 1) >>> s.bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.inverse_formula

/--
info: Cryptix.CertiAkita.WideLimb.row_bit : ∀ (g i : ℕ),
  i < 12 → ((Cryptix.CertiAkita.WideLimb.rowBits g).getD i 0).toZMod = ↑(g >>> i % 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.row_bit

/--
info: @Cryptix.CertiAkita.WideLimb.row_zero : ∀ {b : ℕ},
  b < 256 →
    Cryptix.CertiWHIR.Blake2b512Air.xorLutTriple (Cryptix.CertiAkita.WideLimb.rowBits (b * 16)) 0 =
      (Cryptix.CertiFRI.P3.Goldilocks.ofNat b, 0, Cryptix.CertiFRI.P3.Goldilocks.ofNat b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.row_zero

/--
info: Cryptix.CertiAkita.WideLimb.supplied_iff : ∀ (x : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.supplied x ↔ ∃ b < 256, x.toZMod = ↑b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.supplied_iff

/--
info: Cryptix.CertiAkita.WideLimb.canonical : ∀ (x : Cryptix.CertiFRI.P3.Goldilocks), x.toZMod.val = x.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.canonical

/--
info: Cryptix.CertiAkita.WideLimb.byte_iff : ∀ (x : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.supplied x ↔ x.toNat < 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.byte_iff

/--
info: Cryptix.CertiAkita.WideLimb.word_model : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (full low : Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiAkita.WideLimb.wordHigh s full low).toZMod = Cryptix.CertiAkita.WideLimb.high s full.toZMod low.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.word_model

/--
info: Cryptix.CertiAkita.WideLimb.word_lookup : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (full low : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.supplied (Cryptix.CertiAkita.WideLimb.wordHigh s full low) ↔
    Cryptix.CertiAkita.WideLimb.lookup s full.toZMod low.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.word_lookup

/--
info: Cryptix.CertiAkita.WideLimb.word_iff : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (full low : Cryptix.CertiFRI.P3.Goldilocks),
  low.toNat < s.radix →
    (Cryptix.CertiAkita.WideLimb.supplied (Cryptix.CertiAkita.WideLimb.wordHigh s full low) ↔
      full.toNat < 2 ^ (s.bits + 8) ∧ full.toNat % s.radix = low.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.word_iff

/--
info: Cryptix.CertiAkita.WideLimb.word_reconstruct : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (full low : Cryptix.CertiFRI.P3.Goldilocks),
  low.toNat < s.radix →
    Cryptix.CertiAkita.WideLimb.supplied (Cryptix.CertiAkita.WideLimb.wordHigh s full low) →
      full.toNat = low.toNat + s.radix * (Cryptix.CertiAkita.WideLimb.wordHigh s full low).toNat ∧
        (Cryptix.CertiAkita.WideLimb.wordHigh s full low).toNat = full.toNat / s.radix ∧
          (Cryptix.CertiAkita.WideLimb.wordHigh s full low).toNat < 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.word_reconstruct

/--
info: Cryptix.CertiAkita.WideLimb.pack2_model : ∀ (a b : Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiAkita.WideLimb.pack2 a b).toZMod = ↑(a.toNat + 256 * b.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.pack2_model

/--
info: Cryptix.CertiAkita.WideLimb.pack3_model : ∀ (a b c : Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiAkita.WideLimb.pack3 a b c).toZMod = ↑(a.toNat + 256 * b.toNat + 65536 * c.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.pack3_model

/--
info: @Cryptix.CertiAkita.WideLimb.low16 : ∀ {a b : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.supplied a →
    Cryptix.CertiAkita.WideLimb.supplied b →
      (Cryptix.CertiAkita.WideLimb.pack2 a b).toNat = a.toNat + 256 * b.toNat ∧
        (Cryptix.CertiAkita.WideLimb.pack2 a b).toNat < 2 ^ 16
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.low16

/--
info: @Cryptix.CertiAkita.WideLimb.low24 : ∀ {a b c : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.supplied a →
    Cryptix.CertiAkita.WideLimb.supplied b →
      Cryptix.CertiAkita.WideLimb.supplied c →
        (Cryptix.CertiAkita.WideLimb.pack3 a b c).toNat = a.toNat + 256 * b.toNat + 65536 * c.toNat ∧
          (Cryptix.CertiAkita.WideLimb.pack3 a b c).toNat < 2 ^ 24
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.low24

/--
info: @Cryptix.CertiAkita.WideLimb.address_iff : ∀ {a b : Cryptix.CertiFRI.P3.Goldilocks}
  (full : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.supplied a →
    Cryptix.CertiAkita.WideLimb.supplied b →
      (Cryptix.CertiAkita.WideLimb.supplied
          (Cryptix.CertiAkita.WideLimb.wordHigh Cryptix.CertiAkita.WideLimb.Scale.address full
            (Cryptix.CertiAkita.WideLimb.pack2 a b)) ↔
        full.toNat < 2 ^ 24 ∧ full.toNat % 2 ^ 16 = a.toNat + 256 * b.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.address_iff

/--
info: @Cryptix.CertiAkita.WideLimb.clock_iff : ∀ {a b c : Cryptix.CertiFRI.P3.Goldilocks}
  (full : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.supplied a →
    Cryptix.CertiAkita.WideLimb.supplied b →
      Cryptix.CertiAkita.WideLimb.supplied c →
        (Cryptix.CertiAkita.WideLimb.supplied
            (Cryptix.CertiAkita.WideLimb.wordHigh Cryptix.CertiAkita.WideLimb.Scale.clock full
              (Cryptix.CertiAkita.WideLimb.pack3 a b c)) ↔
          full.toNat < 2 ^ 32 ∧ full.toNat % 2 ^ 24 = a.toNat + 256 * b.toNat + 65536 * c.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.clock_iff

/--
info: @Cryptix.CertiAkita.WideLimb.clock_lt : ∀ {x : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Clock x → x.toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.clock_lt

/--
info: @Cryptix.CertiAkita.WideLimb.next_time : ∀ {step : Cryptix.CertiFRI.P3.Goldilocks},
  step.toNat < 2 ^ 32 → (step + 1).toNat = step.toNat + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.next_time

/--
info: @Cryptix.CertiAkita.WideLimb.prior_le : ∀ {prev : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Prior prev → prev.toNat ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.prior_le

/--
info: Cryptix.CertiAkita.WideLimb.difference : ∀ (step prev dt : Cryptix.CertiFRI.P3.GoldilocksField),
  ZMod.val prev ≤ 2 ^ 32 → ZMod.val dt < 2 ^ 32 → dt = step - prev → ZMod.val step = ZMod.val prev + ZMod.val dt
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.difference

/--
info: @Cryptix.CertiAkita.WideLimb.ordering : ∀ {step prev : Cryptix.CertiFRI.P3.Goldilocks},
  prev.toNat ≤ 2 ^ 32 →
    (step - prev).toNat < 2 ^ 32 →
      step.toNat = prev.toNat + (step - prev).toNat ∧
        prev.toNat ≤ step.toNat ∧ (step - prev).toNat = step.toNat - prev.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ordering

/--
info: @Cryptix.CertiAkita.WideLimb.edge : ∀ {step memPrev dt tsNew : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Prior memPrev →
    Cryptix.CertiAkita.WideLimb.Clock step →
      dt = step - memPrev →
        Cryptix.CertiAkita.WideLimb.Clock dt →
          tsNew = step + 1 →
            step.toNat = memPrev.toNat + dt.toNat ∧
              dt.toNat = step.toNat - memPrev.toNat ∧
                memPrev.toNat ≤ step.toNat ∧
                  tsNew.toNat = step.toNat + 1 ∧
                    memPrev.toNat < tsNew.toNat ∧ tsNew.toNat ≤ 2 ^ 32 ∧ Cryptix.CertiAkita.WideLimb.Prior tsNew
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.edge

/--
info: @Cryptix.CertiAkita.WideLimb.final_edge : ∀ {step memPrev tsNew : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Prior memPrev →
    Cryptix.CertiAkita.WideLimb.Clock step →
      Cryptix.CertiAkita.WideLimb.Clock (step - memPrev) →
        tsNew = step + 1 →
          Cryptix.CertiAkita.WideLimb.Clock tsNew →
            memPrev.toNat < tsNew.toNat ∧ tsNew.toNat < 2 ^ 32 ∧ step.toNat < 2 ^ 32 - 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.final_edge

/--
info: Cryptix.CertiAkita.WideLimb.word_inverse : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale),
  Cryptix.CertiFRI.P3.Goldilocks.ofUInt64 (Cryptix.CertiAkita.WideLimb.inverseWord s) =
    Cryptix.CertiFRI.P3.Goldilocks.ofNat s.inverse
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.word_inverse

/--
info: Cryptix.CertiAkita.WideLimb.address_eq : ∀ (x a b : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.addressHigh x a b =
    Cryptix.CertiAkita.WideLimb.wordHigh Cryptix.CertiAkita.WideLimb.Scale.address x
      (Cryptix.CertiAkita.WideLimb.pack2 a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.address_eq

/--
info: Cryptix.CertiAkita.WideLimb.upper_eq : ∀ (x a b c : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.upperByte32 x a b c =
    Cryptix.CertiAkita.WideLimb.wordHigh Cryptix.CertiAkita.WideLimb.Scale.clock x
      (Cryptix.CertiAkita.WideLimb.pack3 a b c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.upper_eq

/--
info: @Cryptix.CertiAkita.WideLimb.Checked24.spec : ∀ {x a b : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Checked24 x a b → x.toNat < 2 ^ 24 ∧ x.toNat % 2 ^ 16 = a.toNat + 256 * b.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.Checked24.spec

/--
info: @Cryptix.CertiAkita.WideLimb.Checked32.spec : ∀ {x a b c : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Checked32 x a b c →
    x.toNat < 2 ^ 32 ∧ x.toNat % 2 ^ 24 = a.toNat + 256 * b.toNat + 65536 * c.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.Checked32.spec

/--
info: @Cryptix.CertiAkita.WideLimb.Checked32.clock : ∀ {x a b c : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Checked32 x a b c → Cryptix.CertiAkita.WideLimb.Clock x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.Checked32.clock

/--
info: Cryptix.CertiAkita.WideLimb.address_range : ∀ (full : Cryptix.CertiFRI.P3.Goldilocks),
  (∃ a b, Cryptix.CertiAkita.WideLimb.Checked24 full a b) ↔ full.toNat < 2 ^ 24
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.address_range

/--
info: Cryptix.CertiAkita.WideLimb.time_range : ∀ (full : Cryptix.CertiFRI.P3.Goldilocks),
  (∃ a b c, Cryptix.CertiAkita.WideLimb.Checked32 full a b c) ↔ full.toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.time_range

/--
info: Cryptix.CertiAkita.WideLimb.clock_range : ∀ (full : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideLimb.Clock full ↔ full.toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.clock_range

/--
info: @Cryptix.CertiAkita.WideLimb.memory_record : ∀ {addr finalTs a₀ a₁ f₀ f₁ f₂ : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Checked24 addr a₀ a₁ →
    Cryptix.CertiAkita.WideLimb.Checked32 finalTs f₀ f₁ f₂ → addr.toNat < 2 ^ 24 ∧ finalTs.toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.memory_record

/--
info: @Cryptix.CertiAkita.WideLimb.enabled_edge : ∀ {step memPrev s₀ s₁ s₂ d₀ d₁ d₂ : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.WideLimb.Checked32 step s₀ s₁ s₂ →
    Cryptix.CertiAkita.WideLimb.Prior memPrev →
      Cryptix.CertiAkita.WideLimb.Checked32 (step - memPrev) d₀ d₁ d₂ →
        step.toNat = memPrev.toNat + (step - memPrev).toNat ∧
          memPrev.toNat ≤ step.toNat ∧
            (step + 1).toNat = step.toNat + 1 ∧
              memPrev.toNat < (step + 1).toNat ∧ Cryptix.CertiAkita.WideLimb.Prior (step + 1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.enabled_edge

/--
info: Cryptix.CertiAkita.WideLimb.ext_inverse_mul : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale), ↑s.inverse * ↑s.radix = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_inverse_mul

/--
info: Cryptix.CertiAkita.WideLimb.ext_project : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (z : Cryptix.CertiFRI.P3.GoldilocksField) (lo : ℕ),
  Cryptix.CertiAkita.WideLimb.extHigh s (Cryptix.CertiFRI.P3.Fp5Model.embedHom z) lo =
    Cryptix.CertiFRI.P3.Fp5Model.embedHom (Cryptix.CertiAkita.WideLimb.high s z lo)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_project

/--
info: Cryptix.CertiAkita.WideLimb.ext_base_iff : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (z : Cryptix.CertiFRI.P3.GoldilocksField) (lo : ℕ),
  Cryptix.CertiAkita.WideLimb.extLookup s (Cryptix.CertiFRI.P3.Fp5Model.embedHom z) lo ↔
    Cryptix.CertiAkita.WideLimb.lookup s z lo
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_base_iff

/--
info: Cryptix.CertiAkita.WideLimb.ext_base : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale) {x : Cryptix.CertiFRI.P3.Fp5Model}
  {lo : ℕ}, Cryptix.CertiAkita.WideLimb.extLookup s x lo → x = Cryptix.CertiFRI.P3.Fp5Model.embedHom x.c0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_base

/--
info: Cryptix.CertiAkita.WideLimb.ext_iff : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale) (x : Cryptix.CertiFRI.P3.Fp5Model)
  {lo : ℕ},
  lo < s.radix →
    (Cryptix.CertiAkita.WideLimb.extLookup s x lo ↔
      x = Cryptix.CertiFRI.P3.Fp5Model.embedHom x.c0 ∧ ZMod.val x.c0 < 2 ^ (s.bits + 8) ∧ ZMod.val x.c0 % s.radix = lo)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_iff

/--
info: Cryptix.CertiAkita.WideLimb.ext_supplied : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5),
  Cryptix.CertiAkita.WideLimb.extSupplied x ↔
    ∃ z,
      Cryptix.CertiAkita.WideLimb.xorEntry Cryptix.CertiWHIR.Ext5Air.tagXor z 0 z ∧
        x.toModel = Cryptix.CertiFRI.P3.Fp5Model.embedHom z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_supplied

/--
info: Cryptix.CertiAkita.WideLimb.ext_word_model : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (full : Cryptix.CertiFRI.P3.GoldilocksExt5) (low : Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiAkita.WideLimb.extWordHigh s full (Cryptix.CertiFRI.P3.GoldilocksExt5.embed low)).toModel =
    Cryptix.CertiAkita.WideLimb.extHigh s full.toModel low.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_word_model

/--
info: Cryptix.CertiAkita.WideLimb.ext_word_iff : ∀ (s : Cryptix.CertiAkita.WideLimb.Scale)
  (full : Cryptix.CertiFRI.P3.GoldilocksExt5) (low : Cryptix.CertiFRI.P3.Goldilocks),
  low.toNat < s.radix →
    (Cryptix.CertiAkita.WideLimb.extSupplied
        (Cryptix.CertiAkita.WideLimb.extWordHigh s full (Cryptix.CertiFRI.P3.GoldilocksExt5.embed low)) ↔
      full = Cryptix.CertiFRI.P3.GoldilocksExt5.embed full.c0 ∧
        full.c0.toNat < 2 ^ (s.bits + 8) ∧ full.c0.toNat % s.radix = low.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideLimb.ext_word_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.constants' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.constants

/--
info: 'Cryptix.CertiAkita.WideLimb.inverse_canonical' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.inverse_canonical

/--
info: 'Cryptix.CertiAkita.WideLimb.inverse_exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.inverse_exec

/--
info: 'Cryptix.CertiAkita.WideLimb.inverse_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.inverse_mul

/--
info: 'Cryptix.CertiAkita.WideLimb.inverse_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.inverse_eq

/--
info: 'Cryptix.CertiAkita.WideLimb.below_order' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.below_order

/--
info: 'Cryptix.CertiAkita.WideLimb.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.bound

/--
info: 'Cryptix.CertiAkita.WideLimb.xor_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.xor_zero_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.high_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.high_eq

/--
info: 'Cryptix.CertiAkita.WideLimb.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.reconstruct

/--
info: 'Cryptix.CertiAkita.WideLimb.lookup_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.lookup_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.high_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.high_val

/--
info: 'Cryptix.CertiAkita.WideLimb.inverse_formula' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.inverse_formula

/--
info: 'Cryptix.CertiAkita.WideLimb.row_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.row_bit

/--
info: 'Cryptix.CertiAkita.WideLimb.row_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.row_zero

/--
info: 'Cryptix.CertiAkita.WideLimb.supplied_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.supplied_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.canonical

/--
info: 'Cryptix.CertiAkita.WideLimb.byte_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.byte_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.word_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.word_model

/--
info: 'Cryptix.CertiAkita.WideLimb.word_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.word_lookup

/--
info: 'Cryptix.CertiAkita.WideLimb.word_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.word_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.word_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.word_reconstruct

/--
info: 'Cryptix.CertiAkita.WideLimb.pack2_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.pack2_model

/--
info: 'Cryptix.CertiAkita.WideLimb.pack3_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.pack3_model

/--
info: 'Cryptix.CertiAkita.WideLimb.low16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.low16

/--
info: 'Cryptix.CertiAkita.WideLimb.low24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.low24

/--
info: 'Cryptix.CertiAkita.WideLimb.address_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.address_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.clock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.clock_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.clock_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.clock_lt

/--
info: 'Cryptix.CertiAkita.WideLimb.next_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.next_time

/--
info: 'Cryptix.CertiAkita.WideLimb.prior_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.prior_le

/--
info: 'Cryptix.CertiAkita.WideLimb.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.difference

/--
info: 'Cryptix.CertiAkita.WideLimb.ordering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ordering

/--
info: 'Cryptix.CertiAkita.WideLimb.edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.edge

/--
info: 'Cryptix.CertiAkita.WideLimb.final_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.final_edge

/--
info: 'Cryptix.CertiAkita.WideLimb.word_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.word_inverse

/--
info: 'Cryptix.CertiAkita.WideLimb.address_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.address_eq

/--
info: 'Cryptix.CertiAkita.WideLimb.upper_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.upper_eq

/--
info: 'Cryptix.CertiAkita.WideLimb.Checked24.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.Checked24.spec

/--
info: 'Cryptix.CertiAkita.WideLimb.Checked32.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.Checked32.spec

/--
info: 'Cryptix.CertiAkita.WideLimb.Checked32.clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.Checked32.clock

/--
info: 'Cryptix.CertiAkita.WideLimb.address_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.address_range

/--
info: 'Cryptix.CertiAkita.WideLimb.time_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.time_range

/--
info: 'Cryptix.CertiAkita.WideLimb.clock_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.clock_range

/--
info: 'Cryptix.CertiAkita.WideLimb.memory_record' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.memory_record

/--
info: 'Cryptix.CertiAkita.WideLimb.enabled_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.enabled_edge

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_inverse_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_inverse_mul

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_project

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_base_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_base

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_iff

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_supplied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_supplied

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_word_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_word_model

/--
info: 'Cryptix.CertiAkita.WideLimb.ext_word_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideLimb.ext_word_iff
