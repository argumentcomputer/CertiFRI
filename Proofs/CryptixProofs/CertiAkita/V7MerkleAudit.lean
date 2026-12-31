import CryptixProofs.CertiAkita.V7MerkleBatch

/-!
# Transparent v7 Merkle message and verifier locks

These checks cover the exact personalized row and node messages and
substitution of the two pruned commitment schemes. The challenge
answers in the STARK batch are still supplied independently.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Merkle.Query : Type :=
Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Merkle.Query

/--
info: def Cryptix.CertiAkita.V7.Merkle.base : Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Fp5Model :=
Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.base.toModel
-/
#guard_msgs (whitespace := lax) in
#print Merkle.base

/--
info: def Cryptix.CertiAkita.V7.Merkle.project : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Goldilocks :=
fun x => (Cryptix.CertiAkita.V7Sample.model.symm x).c0
-/
#guard_msgs (whitespace := lax) in
#print Merkle.project

/--
info: def Cryptix.CertiAkita.V7.Merkle.flatten : Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Array Cryptix.CertiFRI.P3.Goldilocks :=
fun xs => Array.flatMap Cryptix.CertiFRI.P3.GoldilocksExt5.toBasis xs
-/
#guard_msgs (whitespace := lax) in
#print Merkle.flatten

/--
info: def Cryptix.CertiAkita.V7.Merkle.rowBytes : Array Cryptix.CertiFRI.P3.Fp5Model → ByteArray :=
fun xs =>
  have ys := Array.map Merkle.project xs;
  if Array.map Merkle.base ys = xs then Cryptix.Merkle.Blake2b8Way.baseRowBytes ys
  else (Cryptix.Merkle.Blake2b8Way.ext5RowBytes (Array.map (⇑Cryptix.CertiAkita.V7Sample.model.symm) xs)).push 0
-/
#guard_msgs (whitespace := lax) in
#print Merkle.rowBytes

/--
info: def Cryptix.CertiAkita.V7.Merkle.domain : Merkle.Query → Cryptix.CertiFRI.P3.V7.Blake2bDomain :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Oracle.HashQuery.rows xs => Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf
  | Cryptix.CertiFRI.Oracle.HashQuery.node a b => Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleCompress
-/
#guard_msgs (whitespace := lax) in
#print Merkle.domain

/--
info: def Cryptix.CertiAkita.V7.Merkle.payload : Merkle.Query → ByteArray :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Oracle.HashQuery.rows xs => Merkle.rowBytes xs
  | Cryptix.CertiFRI.Oracle.HashQuery.node a b => a.toBytes ++ b.toBytes
-/
#guard_msgs (whitespace := lax) in
#print Merkle.payload

/--
info: def Cryptix.CertiAkita.V7.Merkle.preimage : Merkle.Query → ByteArray × ByteArray :=
fun q => ((Merkle.domain q).personalBytes, Merkle.payload q)
-/
#guard_msgs (whitespace := lax) in
#print Merkle.preimage

/--
info: def Cryptix.CertiAkita.V7.Merkle.physical : Merkle.Query → Cryptix.CertiFRI.P3.Digest64 :=
fun q => Cryptix.CertiFRI.P3.Blake2b.hashWithPersonal (Merkle.preimage q).1 (Merkle.preimage q).2
-/
#guard_msgs (whitespace := lax) in
#print Merkle.physical

/--
info: def Cryptix.CertiAkita.V7.Merkle.hasher : Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Fp5Model
  Cryptix.CertiFRI.P3.Digest64 :=
{ hashRows := fun xs => Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.rows xs),
  compress := fun a b => Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.node a b) }
-/
#guard_msgs (whitespace := lax) in
#print Merkle.hasher

/--
info: structure Cryptix.CertiAkita.V7.Merkle.Agrees
  (H : Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64) : Prop
number of parameters: 1
fields:
  Cryptix.CertiAkita.V7.Merkle.Agrees.rows : ∀ (xs : Array Cryptix.CertiFRI.P3.Goldilocks),
      H.hashRows (Array.map Merkle.base xs) =
        Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.rows (Array.map Merkle.base xs))
  Cryptix.CertiAkita.V7.Merkle.Agrees.node : ∀ (a b : Cryptix.CertiFRI.P3.Digest64),
      H.compress a b = Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.node a b)
constructor:
  Cryptix.CertiAkita.V7.Merkle.Agrees.mk
    {H : Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64}
    (rows :
      ∀ (xs : Array Cryptix.CertiFRI.P3.Goldilocks),
        H.hashRows (Array.map Merkle.base xs) =
          Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.rows (Array.map Merkle.base xs)))
    (node :
      ∀ (a b : Cryptix.CertiFRI.P3.Digest64),
        H.compress a b = Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.node a b)) :
    Merkle.Agrees H
-/
#guard_msgs (whitespace := lax) in
#print Merkle.Agrees

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Merkle.Answer : ℕ →
  ℕ →
    ℕ →
      Cryptix.CertiFRI.Oracle.SpongeQuery
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64)
          Cryptix.CertiFRI.P3.Digest64
          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64) →
        Type :=
fun fslots slots width =>
  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
    Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model fslots slots width
-/
#guard_msgs (whitespace := lax) in
#print Merkle.Answer

/--
info: def Cryptix.CertiAkita.V7.Merkle.withMerkle : {fslots slots width : ℕ} →
  ((i : ℕ) →
      (st : Cryptix.CertiFRI.P3.Digest64) →
        (msg :
            Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
              Cryptix.CertiFRI.P3.Digest64) →
          Merkle.Answer fslots slots width (Cryptix.CertiFRI.Oracle.SpongeQuery.chal i st msg)) →
    (x :
        Cryptix.CertiFRI.Oracle.SpongeQuery
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64)
          Cryptix.CertiFRI.P3.Digest64
          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
      Merkle.Answer fslots slots width x :=
fun {fslots slots width} challenge x =>
  match x with
  | Cryptix.CertiFRI.Oracle.SpongeQuery.chal i st msg => challenge i st msg
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other q => Merkle.physical q
-/
#guard_msgs (whitespace := lax) in
#print Merkle.withMerkle

/--
info: Merkle.project_base : ∀ (a : Cryptix.CertiFRI.P3.Goldilocks), Merkle.project (Merkle.base a) = a
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.project_base

/--
info: Merkle.base_length : ∀ (xs : Array Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.Merkle.Blake2b8Way.baseRowBytes xs).size = 8 * xs.size
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.base_length

/--
info: Merkle.ext_flatten : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  Cryptix.Merkle.Blake2b8Way.ext5RowBytes xs = Cryptix.Merkle.Blake2b8Way.baseRowBytes (Merkle.flatten xs)
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.ext_flatten

/--
info: Merkle.flatten_size : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5), (Merkle.flatten xs).size = 5 * xs.size
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.flatten_size

/--
info: Merkle.ext_length : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Cryptix.Merkle.Blake2b8Way.ext5RowBytes xs).size = 40 * xs.size
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.ext_length

/--
info: Merkle.flatten_injective : Function.Injective Merkle.flatten
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.flatten_injective

/--
info: Merkle.base_injective : Function.Injective Cryptix.Merkle.Blake2b8Way.baseRowBytes
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.base_injective

/--
info: Merkle.ext_injective : Function.Injective Cryptix.Merkle.Blake2b8Way.ext5RowBytes
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.ext_injective

/--
info: Merkle.row_base : ∀ (xs : Array Cryptix.CertiFRI.P3.Goldilocks),
  Merkle.rowBytes (Array.map Merkle.base xs) = Cryptix.Merkle.Blake2b8Way.baseRowBytes xs
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.row_base

/--
info: Merkle.row_fri : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  Merkle.rowBytes (Array.map Merkle.base (Array.flatMap Cryptix.CertiFRI.ExtensionOps.toBasis xs)) =
    Cryptix.Merkle.Blake2b8Way.ext5RowBytes xs
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.row_fri

/--
info: Merkle.row_injective : Function.Injective Merkle.rowBytes
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.row_injective

/--
info: Merkle.preimage_injective : Function.Injective Merkle.preimage
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.preimage_injective

/--
info: Merkle.initialized_injective : Function.Injective fun q => ((Merkle.domain q).initState, Merkle.payload q)
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.initialized_injective

/--
info: Merkle.physical_certi : ∀ (q : Merkle.Query),
  Merkle.physical q =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (Cryptix.CertiBlake2b.hashWithPersonal (Merkle.preimage q).1 (Merkle.preimage q).2)
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.physical_certi

/--
info: Merkle.physical_base : ∀ (xs : Array Cryptix.CertiFRI.P3.Goldilocks),
  Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.rows (Array.map Merkle.base xs)) =
    Cryptix.Merkle.Blake2b8Way.v7BaseHasher.hashRows xs
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.physical_base

/--
info: Merkle.physical_fri : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  Merkle.physical
      (Cryptix.CertiFRI.Oracle.HashQuery.rows
        (Array.map Merkle.base (Array.flatMap Cryptix.CertiFRI.ExtensionOps.toBasis xs))) =
    Cryptix.Merkle.Blake2b8Way.v7Ext5Hasher.hashRows xs
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.physical_fri

/--
info: Merkle.physical_node : ∀ (a b : Cryptix.CertiFRI.P3.Digest64),
  Merkle.physical (Cryptix.CertiFRI.Oracle.HashQuery.node a b) =
    Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleCompress.compressPair a b
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.physical_node

/--
info: Merkle.agrees : Merkle.Agrees Merkle.hasher
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.agrees

/--
info: @Merkle.Agrees.input : ∀ {H : Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64},
  Merkle.Agrees H →
    Cryptix.Merkle.Blake2b8Way.v7BaseHasher =
      Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel H
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.Agrees.input

/--
info: @Merkle.Agrees.fri : ∀ {H : Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64},
  Merkle.Agrees H →
    Cryptix.Merkle.Blake2b8Way.v7Ext5Hasher =
      Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel H
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.Agrees.fri

/--
info: Merkle.input_eq : Cryptix.Merkle.Blake2b8Way.v7InputMmcs =
  Cryptix.CertiFRI.P3.prunedMmcs
    (Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel Merkle.hasher)
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.input_eq

/--
info: Merkle.fri_eq : Cryptix.Merkle.Blake2b8Way.v7FriMmcs =
  Cryptix.CertiFRI.P3.prunedMmcs
    (Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel Merkle.hasher)
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.fri_eq

/--
info: @Merkle.batch_eq : ∀ {fslots slots width : ℕ} (s₀ : Cryptix.CertiFRI.P3.Digest64)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64) (multiArity : Bool)
  (f :
    (x :
        Cryptix.CertiFRI.Oracle.SpongeQuery
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64)
          Cryptix.CertiFRI.P3.Digest64
          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
      Merkle.Answer fslots slots width x)
  (a :
    Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64),
  Merkle.Agrees (Cryptix.CertiFRI.Oracle.hasherOf (Cryptix.CertiFRI.Exec.Stark.spongeToFS s₀ f)) →
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
        multiArity f a =
      Cryptix.CertiFRI.Stark.verifyBatchPinned multiArity Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs
        (Cryptix.CertiFRI.Exec.Stark.uChallengerTensor (Cryptix.CertiFRI.Exec.Stark.spongeToFS s₀ f)
          Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel)
        Cryptix.CertiFRI.Exec.Stark.UStateTensor.init sys a
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.batch_eq

/--
info: @Merkle.agrees_of_physical : ∀ {fslots slots width : ℕ} (s₀ : Cryptix.CertiFRI.P3.Digest64)
  (f :
    (x :
        Cryptix.CertiFRI.Oracle.SpongeQuery
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64)
          Cryptix.CertiFRI.P3.Digest64
          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
      Merkle.Answer fslots slots width x),
  (∀ (q : Merkle.Query), f (Cryptix.CertiFRI.Oracle.SpongeQuery.other q) = Merkle.physical q) →
    Merkle.Agrees (Cryptix.CertiFRI.Oracle.hasherOf (Cryptix.CertiFRI.Exec.Stark.spongeToFS s₀ f))
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.agrees_of_physical

/--
info: @Merkle.batch_physical : ∀ {fslots slots width : ℕ} (s₀ : Cryptix.CertiFRI.P3.Digest64)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64) (multiArity : Bool)
  (f :
    (x :
        Cryptix.CertiFRI.Oracle.SpongeQuery
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64)
          Cryptix.CertiFRI.P3.Digest64
          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
      Merkle.Answer fslots slots width x)
  (a :
    Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64),
  (∀ (q : Merkle.Query), f (Cryptix.CertiFRI.Oracle.SpongeQuery.other q) = Merkle.physical q) →
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
        multiArity f a =
      Cryptix.CertiFRI.Stark.verifyBatchPinned multiArity Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs
        (Cryptix.CertiFRI.Exec.Stark.uChallengerTensor (Cryptix.CertiFRI.Exec.Stark.spongeToFS s₀ f)
          Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel)
        Cryptix.CertiFRI.Exec.Stark.UStateTensor.init sys a
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.batch_physical

/--
info: @Merkle.batch_withMerkle : ∀ {fslots slots width : ℕ} (s₀ : Cryptix.CertiFRI.P3.Digest64)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64) (multiArity : Bool)
  (a :
    Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64)
  (challenge :
    (i : ℕ) →
      (st : Cryptix.CertiFRI.P3.Digest64) →
        (msg :
            Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
              Cryptix.CertiFRI.P3.Digest64) →
          Merkle.Answer fslots slots width (Cryptix.CertiFRI.Oracle.SpongeQuery.chal i st msg)),
  have g := Merkle.withMerkle challenge;
  Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
      multiArity g a =
    Cryptix.CertiFRI.Stark.verifyBatchPinned multiArity Cryptix.Merkle.Blake2b8Way.v7InputMmcs
      Cryptix.Merkle.Blake2b8Way.v7FriMmcs
      (Cryptix.CertiFRI.Exec.Stark.uChallengerTensor (Cryptix.CertiFRI.Exec.Stark.spongeToFS s₀ g)
        Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel)
      Cryptix.CertiFRI.Exec.Stark.UStateTensor.init sys a
-/
#guard_msgs (whitespace := lax) in
#check @Merkle.batch_withMerkle

/--
info: 'Cryptix.CertiAkita.V7.Merkle.project_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.project_base

/--
info: 'Cryptix.CertiAkita.V7.Merkle.base_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.base_length

/--
info: 'Cryptix.CertiAkita.V7.Merkle.ext_flatten' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.ext_flatten

/--
info: 'Cryptix.CertiAkita.V7.Merkle.flatten_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.flatten_size

/--
info: 'Cryptix.CertiAkita.V7.Merkle.ext_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.ext_length

/--
info: 'Cryptix.CertiAkita.V7.Merkle.flatten_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.flatten_injective

/--
info: 'Cryptix.CertiAkita.V7.Merkle.base_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.base_injective

/--
info: 'Cryptix.CertiAkita.V7.Merkle.ext_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.ext_injective

/--
info: 'Cryptix.CertiAkita.V7.Merkle.row_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.row_base

/--
info: 'Cryptix.CertiAkita.V7.Merkle.row_fri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.row_fri

/--
info: 'Cryptix.CertiAkita.V7.Merkle.row_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.row_injective

/--
info: 'Cryptix.CertiAkita.V7.Merkle.preimage_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.preimage_injective

/--
info: 'Cryptix.CertiAkita.V7.Merkle.initialized_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.initialized_injective

/--
info: 'Cryptix.CertiAkita.V7.Merkle.physical_certi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.physical_certi

/--
info: 'Cryptix.CertiAkita.V7.Merkle.physical_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.physical_base

/--
info: 'Cryptix.CertiAkita.V7.Merkle.physical_fri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.physical_fri

/--
info: 'Cryptix.CertiAkita.V7.Merkle.physical_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.physical_node

/--
info: 'Cryptix.CertiAkita.V7.Merkle.agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.agrees

/--
info: 'Cryptix.CertiAkita.V7.Merkle.Agrees.input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.Agrees.input

/--
info: 'Cryptix.CertiAkita.V7.Merkle.Agrees.fri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.Agrees.fri

/--
info: 'Cryptix.CertiAkita.V7.Merkle.input_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.input_eq

/--
info: 'Cryptix.CertiAkita.V7.Merkle.fri_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.fri_eq

/--
info: 'Cryptix.CertiAkita.V7.Merkle.batch_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.batch_eq

/--
info: 'Cryptix.CertiAkita.V7.Merkle.agrees_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.agrees_of_physical

/--
info: 'Cryptix.CertiAkita.V7.Merkle.batch_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.batch_physical

/--
info: 'Cryptix.CertiAkita.V7.Merkle.batch_withMerkle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Merkle.batch_withMerkle
