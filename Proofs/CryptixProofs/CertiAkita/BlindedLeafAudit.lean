import CryptixProofs.CertiAkita.BlindedLeafProfile

/-!
# Salted WHIR leaves at the unindexed query addresses

These locks cover fixed openings and fresh uniform 64-byte salts.
The keyed derivation and Fiat–Shamir transcript need separate arguments.
-/

open Cryptix.CertiAkita.BlindedHop.Leaf

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Leaf.Bytes : Type :=
{ bs // bs.size = 64 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.Bytes

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.saltDigest : Cryptix.CertiWHIR.WhirZk.Salt64 ≃ Cryptix.CertiFRI.P3.Digest64 :=
Fintype.equivOfCardEq saltDigest._proof_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.saltDigest

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.encode : Cryptix.CertiWHIR.WhirZk.Salt64 → ByteArray :=
fun σ => Cryptix.CertiWHIR.Qrom.digest64Bytes (saltDigest σ)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.encode

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.encoded : Cryptix.CertiWHIR.WhirZk.Salt64 → Bytes :=
fun σ => ⟨encode σ, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.encoded

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.codec : Cryptix.CertiWHIR.WhirZk.Salt64 ≃ Bytes :=
Equiv.ofBijective encoded codec._proof_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.codec

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Leaf.Payload : Type :=
{ bs // bs.size + 64 ≤ Cryptix.CertiWHIR.Qrom.whirMaxHashBytes }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.Payload

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.key : Payload →
  Cryptix.CertiWHIR.WhirZk.Salt64 → Cryptix.CertiWHIR.Qrom.WhirQromX :=
fun p σ =>
  Cryptix.CertiWHIR.Qrom.WhirQromX.hash Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirZkLeaf
    (Cryptix.CertiWHIR.Qrom.BoundedBytes.ofByteArray (↑p ++ encode σ) ⋯)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.key

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.node : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Qrom.WhirQromX :=
fun a b => Cryptix.CertiWHIR.Qrom.WhirQromX.compress Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirNode a b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.node

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Leaf.Oracle : Type :=
Cryptix.CertiWHIR.Qrom.WhirQromX → Cryptix.CertiWHIR.Qrom.WhirQromY
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.Oracle

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.active : Oracle →
  Cryptix.CertiFRI.MerkleHasher ByteArray Cryptix.CertiFRI.P3.Digest64 :=
fun H =>
  Cryptix.CertiWHIR.whirMerkleHasherWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 fun x => some (H x))
    Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirZkLeaf
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.active

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.Off.{u_1, u_2, u_3} : {I : Type u_1} →
  {J : Type u_2} →
    {B : Type u_3} →
      (I → Payload) →
        (J → Cryptix.CertiWHIR.WhirZk.Salt64) → (Oracle → (I → Cryptix.CertiWHIR.Qrom.WhirQromY) → B) → Prop :=
fun {I} {J} {B} rows shown view =>
  ∀ (σ : I → Cryptix.CertiWHIR.WhirZk.Salt64),
    Cryptix.CertiAkita.BlindedHop.Salt.Fresh shown σ →
      ∀ (G H : Oracle) (d : I → Cryptix.CertiWHIR.Qrom.WhirQromY),
        (∀ (x : Cryptix.CertiWHIR.Qrom.WhirQromX), (∀ (i : I), x ≠ key (rows i) (σ i)) → G x = H x) →
          view G d = view H d
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.Off

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.rate : ℝ :=
1 / 2 ^ 179 + 1 / 2 ^ 464
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.rate

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.address : Request → Cryptix.CertiWHIR.Qrom.WhirQromX :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Zk.UnindexedSaltedQuery.leaf p σ => key p σ
  | Cryptix.CertiFRI.Zk.UnindexedSaltedQuery.compress a b => node a b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.address

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.answer : Oracle → Request → Cryptix.CertiFRI.P3.Digest64 :=
fun H x => H (address x) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.answer

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.tree : {L : ℕ} →
  ℕ →
    (opened : Finset (Fin L)) →
      (Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload) →
        Cryptix.CertiAkita.BlindedHop.Merkle.Salts opened →
          Oracle →
            (Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened → Cryptix.CertiFRI.P3.Digest64) → Exposure opened :=
fun {L} depth opened known salts H d =>
  have shown :=
    Cryptix.CertiFRI.Oracle.OracleComp.run (answer H) (Cryptix.CertiFRI.Zk.queryFin (disclosed opened known salts));
  have leaves := List.ofFn (Cryptix.CertiFRI.Zk.combineLeafDigests opened shown d);
  { openedRows := known, openedSalts := fun i => salts ((Cryptix.CertiFRI.Zk.openedEquiv opened).symm i),
    layers :=
      Cryptix.CertiFRI.Oracle.OracleComp.run (answer H) (Cryptix.CertiFRI.Zk.buildUnindexedMerkleLayers depth leaves) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.tree

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.record : {L : ℕ} →
  ℕ →
    (opened : Finset (Fin L)) →
      (Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload) →
        Cryptix.CertiAkita.BlindedHop.Merkle.Salts opened →
          Oracle →
            (Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened → Cryptix.CertiWHIR.Qrom.WhirQromY) → Exposure opened :=
fun {L} depth opened known salts H d => tree depth opened known salts H fun i => d i 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.record

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.real.{u_1} : {L : ℕ} →
  {W : Type u_1} →
    [inst : Fintype W] →
      ℕ →
        (opened : Finset (Fin L)) →
          (Fin L → Payload) →
            (Exposure opened →
                Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
                  Cryptix.CertiWHIR.Qrom.WhirQromY) →
              (Exposure opened → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) →
                (Exposure opened → ℕ) → ℝ :=
fun {L} {W} [Fintype W] depth opened rows obs aux q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
    Cryptix.CertiFRI.Oracle.Program.avg fun σ =>
      Cryptix.CertiFRI.Oracle.Program.avg fun H =>
        have d := fun i => H (key (Cryptix.CertiAkita.BlindedHop.Leaf.hidden opened rows i) (σ i)) 0;
        have v := tree depth opened (fun i => rows ↑i) salts H d;
        Cryptix.CertiAkita.BlindedHop.Observer.accept (obs v) (aux v) (q v) H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.real

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.ideal.{u_1} : {L : ℕ} →
  {W : Type u_1} →
    [inst : Fintype W] →
      ℕ →
        (opened : Finset (Fin L)) →
          (Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload) →
            (Exposure opened →
                Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
                  Cryptix.CertiWHIR.Qrom.WhirQromY) →
              (Exposure opened → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) →
                (Exposure opened → ℕ) → ℝ :=
fun {L} {W} [Fintype W] depth opened known obs aux q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
    Cryptix.CertiFRI.Oracle.Program.avg fun H =>
      Cryptix.CertiFRI.Oracle.Program.avg fun d =>
        have v := tree depth opened known salts H d;
        Cryptix.CertiAkita.BlindedHop.Observer.accept (obs v) (aux v) (q v) H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.ideal

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.output.{u_1, u_2} : {L : ℕ} →
  ℕ →
    (opened : Finset (Fin L)) →
      {A : Type u_1} →
        {B : Type u_2} →
          (A → Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload) →
            (A → Exposure opened → B) →
              A →
                Cryptix.CertiAkita.BlindedHop.Merkle.Salts opened →
                  Oracle →
                    (Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened → Cryptix.CertiWHIR.Qrom.WhirQromY) → B :=
fun {L} depth opened {A} {B} known finish a salts H d => finish a (record depth opened (known a) salts H d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.output

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.partition : {L : ℕ} →
  (opened : Finset (Fin L)) → Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened ⊕ Fin opened.card ≃ Fin L :=
fun {L} opened =>
  (Equiv.sumComm (Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened) (Fin opened.card)).trans
    (((Cryptix.CertiFRI.Zk.openedEquiv opened).sumCongr
          ((Cryptix.CertiFRI.Zk.unopenedEquiv opened).trans (Equiv.subtypeEquivRight ⋯))).trans
      (Equiv.sumCompl fun i => i ∈ opened))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.partition

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.height : Fin 5 → ℕ :=
fun k => Cryptix.CertiAkita.BlindedHop.cert.params.activeParams.roundLeaves ↑k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.height

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.width : Fin 5 → ℕ :=
fun k =>
  have p := Cryptix.CertiAkita.BlindedHop.cert.params.activeParams;
  if (↑k == 0) = true then
    Cryptix.CertiWHIR.Exec.Refines.whirRound0Cols p.numCols (some Cryptix.CertiFRI.P3.GoldilocksExt5.zero) *
        2 ^ p.foldingFactor *
      8
  else 2 ^ p.foldingFactor * 40
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.width

/--
info: def Cryptix.CertiAkita.BlindedHop.Leaf.payload : {k : Fin 5} → Row k → Payload :=
fun {k} r => ⟨↑r, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Leaf.payload

/--
info: encode_size : ∀ (σ : Cryptix.CertiWHIR.WhirZk.Salt64), (encode σ).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.encode_size

/--
info: encode_injective : Function.Injective encode
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.encode_injective

/--
info: encoded_injective : Function.Injective encoded
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.encoded_injective

/--
info: codec_encode : ∀ (σ : Cryptix.CertiWHIR.WhirZk.Salt64), ↑(codec σ) = encode σ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.codec_encode

/--
info: prover_bytes : ∀ (sd : Cryptix.CertiWHIR.Prover.SaltDeriver) (n i : ℕ),
  encode (saltDigest.symm (sd.deriveDigest n i)) = sd.deriveBytes n i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.prover_bytes

/--
info: fits : ∀ (p : Payload) (σ : Cryptix.CertiWHIR.WhirZk.Salt64),
  (↑p ++ encode σ).size ≤ Cryptix.CertiWHIR.Qrom.whirMaxHashBytes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.fits

/--
info: @key_injective : ∀ {p p' : Payload} {σ τ : Cryptix.CertiWHIR.WhirZk.Salt64}, key p σ = key p' τ → p = p' ∧ σ = τ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.key_injective

/--
info: hash_leaf : ∀ (H : Oracle) (p : Payload) (σ : Cryptix.CertiWHIR.WhirZk.Salt64),
  (active H).hashRows #[↑p ++ encode σ] = H (key p σ) 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.hash_leaf

/--
info: compress : ∀ (H : Oracle) (a b : Cryptix.CertiFRI.P3.Digest64), (active H).compress a b = H (node a b) 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.compress

/--
info: @distinct : ∀ {I : Type u_1} {J : Type u_2} (rows : I → Payload) (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64)
  (σ : I → Cryptix.CertiWHIR.WhirZk.Salt64),
  Cryptix.CertiAkita.BlindedHop.Salt.Fresh shown σ → Function.Injective fun i => key (rows i) (σ i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.distinct

/--
info: @visible_key : ∀ {I : Type u_1} {J : Type u_2} (rows : I → Payload) (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64)
  (p : Payload) (σ : I → Cryptix.CertiWHIR.WhirZk.Salt64),
  Cryptix.CertiAkita.BlindedHop.Salt.Fresh shown σ → ∀ (i : I) (j : J), key p (shown j) ≠ key (rows i) (σ i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.visible_key

/--
info: @coupling : ∀ {I : Type u_1} {J : Type u_2} {B : Type u_3} {W : Type u_4} (rows : I → Payload)
  (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64) (view : Oracle → (I → Cryptix.CertiWHIR.Qrom.WhirQromY) → B)
  [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : Fintype W]
  (obs :
    B →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
        Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ),
  Fintype.card I + Fintype.card J ≤ 2 ^ 24 →
    (∀ (b : B), q b ≤ 2 ^ 64) →
      Off rows shown view →
        |Cryptix.CertiAkita.BlindedHop.Salt.real64 (fun i => key (rows i)) view obs aux q -
              Cryptix.CertiAkita.BlindedHop.Salt.ideal64 view obs aux q| ≤
          rate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.coupling

/--
info: answer_leaf : ∀ (H : Oracle) (p : Payload) (σ : Cryptix.CertiWHIR.WhirZk.Salt64),
  answer H (Cryptix.CertiFRI.Zk.UnindexedSaltedQuery.leaf p σ) = (active H).hashRows #[↑p ++ encode σ]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.answer_leaf

/--
info: answer_node : ∀ (H : Oracle) (a b : Cryptix.CertiFRI.P3.Digest64),
  answer H (Cryptix.CertiFRI.Zk.UnindexedSaltedQuery.compress a b) = (active H).compress a b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.answer_node

/--
info: @real_run : ∀ {L : ℕ} (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Payload)
  (salts : Cryptix.CertiAkita.BlindedHop.Merkle.Salts opened)
  (σ : Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64)
  (D :
    Exposure opened →
      Cryptix.CertiFRI.Oracle.OracleComp
        (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Payload Cryptix.CertiWHIR.WhirZk.Salt64 Cryptix.CertiFRI.P3.Digest64)
        Bool)
  (H : Oracle),
  Cryptix.CertiFRI.Oracle.OracleComp.run (answer H)
      (Cryptix.CertiFRI.Zk.realUnindexedMerkleComp depth rows opened salts σ D) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (answer H)
      (D
        (record depth opened (fun i => rows ↑i) salts H fun i =>
          H (key (Cryptix.CertiAkita.BlindedHop.Leaf.hidden opened rows i) (σ i))))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.real_run

/--
info: @invariant : ∀ {L : ℕ} (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Payload)
  (known : Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload)
  (salts : Cryptix.CertiAkita.BlindedHop.Merkle.Salts opened),
  Off (Cryptix.CertiAkita.BlindedHop.Leaf.hidden opened rows) salts (record depth opened known salts)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.invariant

/--
info: @avg_primary : ∀ {I : Type u_1} [inst : Fintype I] [inst_1 : DecidableEq I]
  (f : (I → Cryptix.CertiFRI.P3.Digest64) → ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun d => f fun i => d i 0) = Cryptix.CertiFRI.Oracle.Program.avg f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.avg_primary

/--
info: @real_eq : ∀ {L : ℕ} {W : Type u_1} [inst : Fintype W] (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Payload)
  (obs :
    Exposure opened →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
        Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : Exposure opened → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W)
  (q : Exposure opened → ℕ),
  real depth opened rows obs aux q =
    Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
      Cryptix.CertiAkita.BlindedHop.Salt.real64 (fun i => key (Cryptix.CertiAkita.BlindedHop.Leaf.hidden opened rows i))
        (record depth opened (fun i => rows ↑i) salts) obs aux q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.real_eq

/--
info: @ideal_eq : ∀ {L : ℕ} {W : Type u_1} [inst : Fintype W] (depth : ℕ) (opened : Finset (Fin L))
  (known : Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload)
  (obs :
    Exposure opened →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
        Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : Exposure opened → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W)
  (q : Exposure opened → ℕ),
  ideal depth opened known obs aux q =
    Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
      Cryptix.CertiAkita.BlindedHop.Salt.ideal64 (record depth opened known salts) obs aux q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.ideal_eq

/--
info: @size : ∀ {L : ℕ} (opened : Finset (Fin L)),
  L ≤ 2 ^ 24 →
    Fintype.card (Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened) + Fintype.card (Fin opened.card) ≤ 2 ^ 24
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.size

/--
info: @bound : ∀ {L : ℕ} {W : Type u_1} [inst : Fintype W] (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Payload)
  (obs :
    Exposure opened →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
        Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : Exposure opened → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W)
  (q : Exposure opened → ℕ),
  L ≤ 2 ^ 24 →
    (∀ (b : Exposure opened), q b ≤ 2 ^ 64) →
      |real depth opened rows obs aux q - ideal depth opened (fun i => rows ↑i) obs aux q| ≤ rate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.bound

/--
info: @partition_hidden : ∀ {L : ℕ} (opened : Finset (Fin L)) (i : Cryptix.CertiAkita.BlindedHop.Merkle.Hidden opened),
  (partition opened) (Sum.inl i) = ↑((Cryptix.CertiFRI.Zk.unopenedEquiv opened) i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.partition_hidden

/--
info: @partition_open : ∀ {L : ℕ} (opened : Finset (Fin L)) (i : Fin opened.card),
  (partition opened) (Sum.inr i) = ↑((Cryptix.CertiFRI.Zk.openedEquiv opened) i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.partition_open

/--
info: @output_off : ∀ {L : ℕ} (depth : ℕ) (opened : Finset (Fin L)) {A : Type u_1} {B : Type u_2}
  (known : A → Cryptix.CertiAkita.BlindedHop.Merkle.Shown opened → Payload) (finish : A → Exposure opened → B)
  (rows : Fin L → Payload) (a : A) (salts : Cryptix.CertiAkita.BlindedHop.Merkle.Salts opened),
  Off (Cryptix.CertiAkita.BlindedHop.Leaf.hidden opened rows) salts (output depth opened known finish a salts)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.output_off

/--
info: profile : ∀ (k : Fin 5),
  height k = 24 - ↑k ∧
    (width k = if (↑k == 0) = true then 1600 else 320) ∧
      width k + 64 ≤ Cryptix.CertiWHIR.Qrom.whirMaxHashBytes ∧
        Cryptix.CertiAkita.BlindedHop.cert.params.activeParams.mode.leafDomain =
          Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirZkLeaf
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.profile

/--
info: @leaf_bytes : ∀ {k : Fin 5} (r : Row k) (σ : Cryptix.CertiWHIR.WhirZk.Salt64),
  (↑(payload r) ++ encode σ).size = if (↑k == 0) = true then 1664 else 384
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.leaf_bytes

/--
info: @m22 : ∀ {W : Type u_1} [inst : Fintype W] (k : Fin 5) (opened : Finset (Fin (2 ^ height k)))
  (rows : Fin (2 ^ height k) → Row k)
  (obs :
    Exposure opened →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W
        Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : Exposure opened → Cryptix.CertiAkita.BlindedHop.Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W)
  (q : Exposure opened → ℕ),
  (∀ (b : Exposure opened), q b ≤ 2 ^ 64) →
    |real (height k) opened (fun i => payload (rows i)) obs aux q -
          ideal (height k) opened (fun i => payload (rows ↑i)) obs aux q| ≤
      rate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Leaf.m22

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.encode_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.encode_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.encode_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.encoded_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.encoded_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.codec_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.codec_encode

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.prover_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.prover_bytes

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.fits

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.key_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.key_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.hash_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.hash_leaf

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.compress

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.distinct

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.visible_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.visible_key

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.coupling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.coupling

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.answer_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.answer_leaf

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.answer_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.answer_node

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.real_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.real_run

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.invariant

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.avg_primary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.avg_primary

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.real_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.ideal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.ideal_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.partition_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.partition_hidden

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.partition_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.partition_open

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.output_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.output_off

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.profile

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.leaf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.leaf_bytes

/--
info: 'Cryptix.CertiAkita.BlindedHop.Leaf.m22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Leaf.m22
