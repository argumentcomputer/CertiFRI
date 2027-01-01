import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkCoin

/-! All signs selected from the two digest banks. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkCoin.cost

/--
info: def Cryptix.CertiAkita.LinkCoin.signStream : Cryptix.CertiAkita.LinkCoin.Stream 262143 :=
{ label := Cryptix.CertiAkita.LinkCoin.signPlace,
  injective := fun {d e} {i j} => Cryptix.CertiAkita.LinkCoin.signPlace_inj,
  apart := Cryptix.CertiAkita.LinkCoin.signStream._proof_2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signStream

/--
info: def Cryptix.CertiAkita.LinkCoin.takeSigns : (n : ℕ) →
  Cryptix.CertiAkita.LinkCoin.SignRow → Cryptix.CertiAkita.LinkSign.Signs (Fin n) (Fin n) :=
fun n v =>
  if size : n ≤ 65536 then Cryptix.CertiAkita.LinkCoin.signs size v else fun x => (fun x => false, fun x => false)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.takeSigns

/--
info: def Cryptix.CertiAkita.LinkCoin.probes : (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow) →
  (t : Cryptix.CertiAkita.LinkWire.Transcript) → Cryptix.CertiAkita.LinkCombined.Draws t :=
fun S t => Cryptix.CertiAkita.LinkCoin.takeSigns (2 ^ (t.nv / 2)) (S (Cryptix.CertiAkita.LinkDigest.toDigest t.seed))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.probes

/--
info: def Cryptix.CertiAkita.LinkCoin.signMatrix : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiAkita.LinkDigest.Seed →
    (nv : ℕ) → Fin (2 ^ (nv / 2)) → Fin (2 ^ (nv / 2)) → Cryptix.CertiAkita.LinkSign.K :=
fun X s nv i j => X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) ↑i ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signMatrix

/--
info: def Cryptix.CertiAkita.LinkCoin.SignBad : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.LinkCoin.SignRow → Prop :=
fun X A x s v =>
  ∃ o nv,
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o ∧
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv ∧
        Cryptix.CertiAkita.LinkCombined.SignMiss (Cryptix.CertiAkita.LinkCoin.signMatrix X s nv)
          (Cryptix.CertiAkita.LinkCoin.takeSigns (2 ^ (nv / 2)) v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.SignBad

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.SignRow : Type :=
Cryptix.CertiAkita.Qrom.Chain.Row 262143
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.SignRow

/--
info: def Cryptix.CertiAkita.LinkCoin.signIndex : Bool → Fin 65536 → Fin 2 → Fin 262144 :=
fun side index block =>
  ⟨(if side = true then 131072 else 0) + ↑index * 2 + ↑block,
    Cryptix.CertiAkita.LinkCoin.signIndex._proof_3 side index block⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signIndex

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.Bit : Type :=
Fin 64 × Fin 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Bit

/--
info: def Cryptix.CertiAkita.LinkCoin.unpackBits : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.Bit → Bool :=
fun d ij => (d.toBytes[↑ij.1]?.getD 0).toNat.testBit ↑ij.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.unpackBits

/--
info: def Cryptix.CertiAkita.LinkCoin.block : Fin 704 → Fin 2 :=
fun k => ⟨↑k / 512, Cryptix.CertiAkita.LinkCoin.block._proof_2 k⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.block

/--
info: def Cryptix.CertiAkita.LinkCoin.within : Fin 704 → Cryptix.CertiAkita.LinkCoin.Bit :=
fun k =>
  (⟨↑k / 8 % 64, Cryptix.CertiAkita.LinkCoin.within._proof_3 k⟩,
    ⟨↑k % 8, Cryptix.CertiAkita.LinkCoin.within._proof_4 k⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.within

/--
info: def Cryptix.CertiAkita.LinkCoin.signAt : Cryptix.CertiAkita.LinkCoin.SignRow → Bool → Fin 65536 → Fin 704 → Bool :=
fun v side i k =>
  Cryptix.CertiAkita.LinkCoin.unpackBits
    (v (Cryptix.CertiAkita.LinkCoin.signIndex side i (Cryptix.CertiAkita.LinkCoin.block k)))
    (Cryptix.CertiAkita.LinkCoin.within k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signAt

/--
info: def Cryptix.CertiAkita.LinkCoin.signs : {n : ℕ} →
  n ≤ 65536 → Cryptix.CertiAkita.LinkCoin.SignRow → Cryptix.CertiAkita.LinkSign.Signs (Fin n) (Fin n) :=
fun {n} size v k =>
  (fun i => Cryptix.CertiAkita.LinkCoin.signAt v false (Fin.castLE size i) k, fun i =>
    Cryptix.CertiAkita.LinkCoin.signAt v true (Fin.castLE size i) k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signs

/--
info: def Cryptix.CertiAkita.LinkCoin.signPayload : Cryptix.CertiBlake2b.Digest64 → Bool → Fin 65536 → Fin 2 → ByteArray :=
fun d side i b =>
  Cryptix.CertiAkita.LinkDigest.payload
    [d.toBytes, Cryptix.CertiAkita.Fp128.le 1 side.toNat, Cryptix.CertiAkita.Fp128.le 4 ↑i,
      Cryptix.CertiAkita.Fp128.le 4 ↑b]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signPayload

/--
info: def Cryptix.CertiAkita.LinkCoin.signPlace : Cryptix.CertiBlake2b.Digest64 →
  Fin 262144 → Cryptix.CertiAkita.LinkDigest.Space :=
fun d j =>
  { personal := "IX.Akita.LSign01".toUTF8,
    message :=
      Cryptix.CertiAkita.LinkCoin.signPayload d (Cryptix.CertiAkita.LinkCoin.rightSide✝ j)
        (Cryptix.CertiAkita.LinkCoin.position✝ j) (Cryptix.CertiAkita.LinkCoin.part✝ j),
    personalSize := Cryptix.CertiAkita.LinkCoin.signPlace._proof_1,
    messageBound := Cryptix.CertiAkita.LinkCoin.signPlace._proof_2 d j }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signPlace

/--
info: def Cryptix.CertiAkita.LinkCoin.signBuffer : (Fin 2 → Cryptix.CertiBlake2b.Digest64) → ByteArray :=
fun d => (d 0).toBytes ++ (d 1).toBytes.extract 0 24
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.signBuffer

/--
info: Cryptix.CertiAkita.LinkCoin.sign_code : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.LinkCoin.signPlace d i) = 271
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_code

/--
info: @Cryptix.CertiAkita.LinkCoin.takeSigns_eq : ∀ {n : ℕ} (size : n ≤ 65536) (v : Cryptix.CertiAkita.LinkCoin.SignRow),
  Cryptix.CertiAkita.LinkCoin.takeSigns n v = Cryptix.CertiAkita.LinkCoin.signs size v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.takeSigns_eq

/--
info: @Cryptix.CertiAkita.LinkCoin.sign_width : ∀ {nv : ℕ}, nv = 30 ∨ nv = 32 → 2 ^ (nv / 2) ≤ 65536
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_width

/--
info: Cryptix.CertiAkita.LinkCoin.probes_blake : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    Cryptix.CertiAkita.LinkCoin.probes (Cryptix.CertiAkita.LinkCoin.signStream.view Cryptix.CertiAkita.LinkDigest.blake)
        t =
      Cryptix.CertiAkita.LinkCombined.sampleSigns t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.probes_blake

/--
info: Cryptix.CertiAkita.LinkCoin.sign_bad_rate : ∀ (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (s : Cryptix.CertiAkita.LinkDigest.Seed),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.SignBad X A x s) (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_bad_rate

/--
info: @Cryptix.CertiAkita.LinkCoin.sign_bad : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {s : Cryptix.CertiAkita.LinkDigest.Seed} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {v : Cryptix.CertiAkita.LinkCoin.SignRow},
  Cryptix.CertiAkita.LinkCombined.SignMiss
      (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
      (Cryptix.CertiAkita.LinkCoin.takeSigns (2 ^ (t.nv / 2)) v) →
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some t.nv → Cryptix.CertiAkita.LinkCoin.SignBad X A x s v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_bad

/--
info: @Cryptix.CertiAkita.LinkCoin.sign_bad_probes : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {s : Cryptix.CertiAkita.LinkDigest.Seed} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {S : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow},
  Cryptix.CertiAkita.LinkCombined.SignMiss
      (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
      (Cryptix.CertiAkita.LinkCoin.probes S t) →
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some t.nv →
        Cryptix.CertiAkita.LinkCoin.SignBad X A x s (S (Cryptix.CertiAkita.LinkDigest.toDigest t.seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_bad_probes

/--
info: @Cryptix.CertiAkita.LinkCoin.sign_bad_blake : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {s : Cryptix.CertiAkita.LinkDigest.Seed} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkCombined.SignMiss
      (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
      (Cryptix.CertiAkita.LinkCombined.sampleSigns t) →
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some t.nv →
        Cryptix.CertiAkita.LinkCoin.SignBad X A x s
          (Cryptix.CertiAkita.LinkCoin.signStream.view Cryptix.CertiAkita.LinkDigest.blake
            (Cryptix.CertiAkita.LinkDigest.toDigest t.seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_bad_blake

/--
info: @Cryptix.CertiAkita.LinkCoin.signIndex_inj : ∀ {s t : Bool} {i j : Fin 65536} {u v : Fin 2},
  Cryptix.CertiAkita.LinkCoin.signIndex s i u = Cryptix.CertiAkita.LinkCoin.signIndex t j v → s = t ∧ i = j ∧ u = v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signIndex_inj

/--
info: Cryptix.CertiAkita.LinkCoin.unpackBits_injective : Function.Injective Cryptix.CertiAkita.LinkCoin.unpackBits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.unpackBits_injective

/--
info: Cryptix.CertiAkita.LinkCoin.unpackBits_balanced : Cryptix.CertiFRI.Oracle.Balanced
  Cryptix.CertiAkita.LinkCoin.unpackBits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.unpackBits_balanced

/--
info: @Cryptix.CertiAkita.LinkCoin.probe_inj : ∀ {k l : Fin 704},
  Cryptix.CertiAkita.LinkCoin.block k = Cryptix.CertiAkita.LinkCoin.block l →
    Cryptix.CertiAkita.LinkCoin.within k = Cryptix.CertiAkita.LinkCoin.within l → k = l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.probe_inj

/--
info: Cryptix.CertiAkita.LinkCoin.signPayload_size : ∀ (d : Cryptix.CertiBlake2b.Digest64) (side : Bool) (i : Fin 65536)
  (b : Fin 2), (Cryptix.CertiAkita.LinkCoin.signPayload d side i b).size = 105
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signPayload_size

/--
info: Cryptix.CertiAkita.LinkCoin.signPlace_tag : ∀ (d : Cryptix.CertiBlake2b.Digest64) (j : Fin 262144),
  (Cryptix.CertiAkita.LinkCoin.signPlace d j).personal = "IX.Akita.LSign01".toUTF8
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signPlace_tag

/--
info: Cryptix.CertiAkita.LinkCoin.signPlace_index : ∀ (d : Cryptix.CertiBlake2b.Digest64) (side : Bool) (i : Fin 65536)
  (b : Fin 2),
  (Cryptix.CertiAkita.LinkCoin.signPlace d (Cryptix.CertiAkita.LinkCoin.signIndex side i b)).message =
    Cryptix.CertiAkita.LinkDigest.payload
      [d.toBytes, Cryptix.CertiAkita.Fp128.le 1 side.toNat, Cryptix.CertiAkita.Fp128.le 4 ↑i,
        Cryptix.CertiAkita.Fp128.le 4 ↑b]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signPlace_index

/--
info: @Cryptix.CertiAkita.LinkCoin.signPlace_inj : ∀ {d e : Cryptix.CertiBlake2b.Digest64} {i j : Fin 262144},
  Cryptix.CertiAkita.LinkCoin.signPlace d i = Cryptix.CertiAkita.LinkCoin.signPlace e j → d = e ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signPlace_inj

/--
info: Cryptix.CertiAkita.LinkCoin.signPlace_hash : ∀ (d : Cryptix.CertiBlake2b.Digest64) (side : Bool) (i : Fin 65536)
  (b : Fin 2),
  Cryptix.CertiAkita.LinkDigest.blake
      (Cryptix.CertiAkita.LinkCoin.signPlace d (Cryptix.CertiAkita.LinkCoin.signIndex side i b)) =
    Cryptix.CertiAkita.LinkDigest.toDigest
      (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LSign01"
        [d.toBytes, Cryptix.CertiAkita.Fp128.le 1 side.toNat, Cryptix.CertiAkita.Fp128.le 4 ↑i,
          Cryptix.CertiAkita.Fp128.le 4 ↑b])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signPlace_hash

/--
info: Cryptix.CertiAkita.LinkCoin.signAt_blake : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : Bool) (i : Fin 65536)
  (k : Fin 704),
  Cryptix.CertiAkita.LinkCoin.signAt
      (Cryptix.CertiAkita.LinkDigest.blake ∘
        Cryptix.CertiAkita.LinkCoin.signPlace (Cryptix.CertiAkita.LinkDigest.toDigest seed))
      side i k =
    (Cryptix.CertiAkita.LinkWire.sign? seed side.toNat ↑i ↑k).getD false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signAt_blake

/--
info: @Cryptix.CertiAkita.LinkCoin.signs_balanced : ∀ {n : ℕ} (size : n ≤ 65536),
  Cryptix.CertiFRI.Oracle.Balanced (Cryptix.CertiAkita.LinkCoin.signs size)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signs_balanced

/--
info: @Cryptix.CertiAkita.LinkCoin.sign_rate : ∀ {n : ℕ} (size : n ≤ 65536)
  (X : Fin n → Fin n → Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun v =>
      Cryptix.CertiAkita.LinkSign.Bad X ∧
        ∀ (j : Fin 704), Cryptix.CertiAkita.LinkSign.Good X (Cryptix.CertiAkita.LinkCoin.signs size v j))
    (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_rate

/--
info: Cryptix.CertiAkita.LinkCoin.selected_bit : ∀ (d : Fin 2 → Cryptix.CertiBlake2b.Digest64) (k : Fin 704),
  Cryptix.CertiAkita.LinkCoin.unpackBits (d (Cryptix.CertiAkita.LinkCoin.block k))
      (Cryptix.CertiAkita.LinkCoin.within k) =
    ((Cryptix.CertiAkita.LinkCoin.signBuffer d)[↑k / 8]?.getD 0).toNat.testBit (↑k % 8)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.selected_bit

/--
info: Cryptix.CertiAkita.LinkCoin.signAt_hash : ∀ (seed : Cryptix.CertiFRI.P3.Digest64)
  (v : Cryptix.CertiAkita.LinkCoin.SignRow) (side : Bool) (i : Fin 65536) (k : Fin 704),
  (∀ (j : Fin 2),
      v (Cryptix.CertiAkita.LinkCoin.signIndex side i j) =
        Cryptix.CertiAkita.LinkDigest.toDigest
          (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LSign01"
            [seed.toBytes, Cryptix.CertiAkita.Fp128.le 1 side.toNat, Cryptix.CertiAkita.Fp128.le 4 ↑i,
              Cryptix.CertiAkita.Fp128.le 4 ↑j])) →
    Cryptix.CertiAkita.LinkCoin.signAt v side i k = (Cryptix.CertiAkita.LinkWire.sign? seed side.toNat ↑i ↑k).getD false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.signAt_hash

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_code

/--
info: 'Cryptix.CertiAkita.LinkCoin.takeSigns_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.takeSigns_eq

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_width' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_width

/--
info: 'Cryptix.CertiAkita.LinkCoin.probes_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.probes_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_bad_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_bad_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_bad

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_bad_probes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_bad_probes

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_bad_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_bad_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.signIndex_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signIndex_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.unpackBits_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.unpackBits_injective

/--
info: 'Cryptix.CertiAkita.LinkCoin.unpackBits_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.unpackBits_balanced

/--
info: 'Cryptix.CertiAkita.LinkCoin.probe_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.probe_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.signPayload_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signPayload_size

/--
info: 'Cryptix.CertiAkita.LinkCoin.signPlace_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signPlace_tag

/--
info: 'Cryptix.CertiAkita.LinkCoin.signPlace_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signPlace_index

/--
info: 'Cryptix.CertiAkita.LinkCoin.signPlace_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signPlace_inj

/--
info: 'Cryptix.CertiAkita.LinkCoin.signPlace_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signPlace_hash

/--
info: 'Cryptix.CertiAkita.LinkCoin.signAt_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signAt_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.signs_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signs_balanced

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.selected_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.selected_bit

/--
info: 'Cryptix.CertiAkita.LinkCoin.signAt_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.signAt_hash
