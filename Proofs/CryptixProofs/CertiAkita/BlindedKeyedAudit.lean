import CryptixProofs.CertiAkita.BlindedKeyedBytes

/-!
# The keyed M22 salt experiment

The post-processing test sees the complete single-tree salt vector.
The reduction adds exactly the gap of that test against the keyed
prover. No computational bound for this gap is assumed.
-/

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
  Cryptix.CertiWHIR Cryptix.CertiWHIR.WhirZk Cryptix.CertiAkita.BlindedHop

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Keyed.Key : Type :=
Fin 32 → Fin 256
-/
#guard_msgs (whitespace := lax) in
#print Keyed.Key

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Keyed.Bytes : Type :=
{ bs // bs.size = 32 }
-/
#guard_msgs (whitespace := lax) in
#print Keyed.Bytes

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Keyed.Salts : Type :=
Fin (2 ^ 24) → Salt64
-/
#guard_msgs (whitespace := lax) in
#print Keyed.Salts

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.codec : Keyed.Key ≃ Keyed.Bytes :=
{ toFun := fun k => ⟨{ data := Array.ofFn fun i => UInt8.ofFin (k i) }, ⋯⟩, invFun := fun b i => (↑b).data[↑i].toFin,
  left_inv := Keyed.codec._proof_4, right_inv := Keyed.codec._proof_6 }
-/
#guard_msgs (whitespace := lax) in
#print Keyed.codec

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.derive : Keyed.Key → Keyed.Salts :=
fun k i => Leaf.saltDigest.symm ((Prover.SaltDeriver.init ↑(Keyed.codec k)).deriveDigest (2 ^ 24) ↑i)
-/
#guard_msgs (whitespace := lax) in
#print Keyed.derive

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.Bounded : (Keyed.Salts → ℝ) → Prop :=
fun test => ∀ (σ : Keyed.Salts), 0 ≤ test σ ∧ test σ ≤ 1
-/
#guard_msgs (whitespace := lax) in
#print Keyed.Bounded

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.prfGap : (Keyed.Salts → ℝ) → ℝ :=
fun test => |(avg fun k => test (Keyed.derive k)) - avg test|
-/
#guard_msgs (whitespace := lax) in
#print Keyed.prfGap

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.split : {I J : Type} →
  I ⊕ J ≃ Fin (2 ^ 24) → Keyed.Salts ≃ (J → Salt64) × (I → Salt64) :=
fun {I J} packing =>
  (packing.symm.arrowCongr (Equiv.refl Salt64)).trans
    ((Equiv.sumArrowEquivProdArrow I J Salt64).trans (Equiv.prodComm (I → Salt64) (J → Salt64)))
-/
#guard_msgs (whitespace := lax) in
#print Keyed.split

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.observe : {I J : Type} →
  I ⊕ J ≃ Fin (2 ^ 24) → ((J → Salt64) → (I → Salt64) → ℝ) → Keyed.Salts → ℝ :=
fun {I J} packing f σ => f (fun j => σ (packing (Sum.inr j))) fun i => σ (packing (Sum.inl i))
-/
#guard_msgs (whitespace := lax) in
#print Keyed.observe

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Keyed.Output : Type :=
Fin (2 ^ 24) → Leaf.Bytes
-/
#guard_msgs (whitespace := lax) in
#print Keyed.Output

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.encode : Keyed.Salts ≃ Keyed.Output :=
(Equiv.refl (Fin (2 ^ 24))).arrowCongr Leaf.codec
-/
#guard_msgs (whitespace := lax) in
#print Keyed.encode

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.prover : Keyed.Bytes → Keyed.Output :=
fun key i => ⟨Prover.deriveZkLeafSalt (↑key) leaves ↑i, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Keyed.prover

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.byteGap : (Keyed.Output → ℝ) → ℝ :=
fun test => |(avg fun key => test (Keyed.prover key)) - avg test|
-/
#guard_msgs (whitespace := lax) in
#print Keyed.byteGap

/--
info: def Cryptix.CertiAkita.BlindedHop.Keyed.byteTest : (Keyed.Salts → ℝ) → Keyed.Output → ℝ :=
fun test output => test (Keyed.encode.symm output)
-/
#guard_msgs (whitespace := lax) in
#print Keyed.byteTest

/--
info: Keyed.codec_size : ∀ (k : Keyed.Key), (↑(Keyed.codec k)).size = 32
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.codec_size

/--
info: Keyed.card_key : Fintype.card Keyed.Key = 2 ^ 256
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.card_key

/--
info: Keyed.derive_bytes : ∀ (k : Keyed.Key) (i : Fin (2 ^ 24)),
  Leaf.encode (Keyed.derive k i) = Prover.deriveZkLeafSalt (↑(Keyed.codec k)) (2 ^ 24) ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.derive_bytes

/--
info: Keyed.derive_m22 : ∀ (k : Keyed.Key) (i : Fin (2 ^ 24)),
  ↑(Leaf.codec (Keyed.derive k i)) = Prover.deriveZkLeafSalt (↑(Keyed.codec k)) leaves ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.derive_m22

/--
info: @Keyed.bounded : ∀ {I J : Type} (packing : I ⊕ J ≃ Fin (2 ^ 24)) (f : (J → Salt64) → (I → Salt64) → ℝ),
  (∀ (shown : J → Salt64) (hidden : I → Salt64), 0 ≤ f shown hidden ∧ f shown hidden ≤ 1) →
    Keyed.Bounded (Keyed.observe packing f)
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.bounded

/--
info: @Keyed.uniform_eq : ∀ {I J : Type} (packing : I ⊕ J ≃ Fin (2 ^ 24)) (f : (J → Salt64) → (I → Salt64) → ℝ)
  [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : DecidableEq J],
  avg (Keyed.observe packing f) = avg fun shown => avg fun hidden => f shown hidden
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.uniform_eq

/--
info: @Keyed.transfer : ∀ {I J : Type} (packing : I ⊕ J ≃ Fin (2 ^ 24)) (f : (J → Salt64) → (I → Salt64) → ℝ)
  [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : DecidableEq J],
  |(avg fun k => Keyed.observe packing f (Keyed.derive k)) - avg fun shown => avg fun hidden => f shown hidden| =
    Keyed.prfGap (Keyed.observe packing f)
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.transfer

/--
info: @Keyed.reduce : ∀ {I J : Type} (packing : I ⊕ J ≃ Fin (2 ^ 24)) (f : (J → Salt64) → (I → Salt64) → ℝ) [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : DecidableEq J] {z ε : ℝ},
  |(avg fun shown => avg fun hidden => f shown hidden) - z| ≤ ε →
    |(avg fun k => Keyed.observe packing f (Keyed.derive k)) - z| ≤ Keyed.prfGap (Keyed.observe packing f) + ε
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.reduce

/--
info: Keyed.prover_size : ∀ (key : Keyed.Bytes) (i : Fin (2 ^ 24)), (Prover.deriveZkLeafSalt (↑key) leaves ↑i).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.prover_size

/--
info: Keyed.prover_codec : ∀ (k : Keyed.Key), Keyed.prover (Keyed.codec k) = Keyed.encode (Keyed.derive k)
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.prover_codec

/--
info: @Keyed.byteTest_bounded : ∀ {test : Keyed.Salts → ℝ},
  Keyed.Bounded test → ∀ (output : Keyed.Output), 0 ≤ Keyed.byteTest test output ∧ Keyed.byteTest test output ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.byteTest_bounded

/--
info: Keyed.operational : ∀ (test : Keyed.Salts → ℝ), Keyed.prfGap test = Keyed.byteGap (Keyed.byteTest test)
-/
#guard_msgs (whitespace := lax) in
#check @Keyed.operational

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.codec_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.codec_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.card_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.card_key

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.derive_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.derive_bytes

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.derive_m22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.derive_m22

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.bounded

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.uniform_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.uniform_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.transfer

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.reduce

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.prover_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.prover_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.prover_codec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.prover_codec

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.byteTest_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.byteTest_bounded

/--
info: 'Cryptix.CertiAkita.BlindedHop.Keyed.operational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Keyed.operational
