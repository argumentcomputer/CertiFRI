import CryptixProofs.CertiAkita.WeightedAdaptiveSeedAligned

/-!
# The adaptive M22 seed and scope assignment

The recorded initialization recovers point and targets. The external
policy supplies only the sparse weights. No claim about the privacy of
the weighted execution is made.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiAkita.BlindedHop Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.Policy : Type :=
Array EF → Array EF → Array EF
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.Policy

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.Public : Type :=
Array EF × Array EF
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.Public

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.Encoded : ByteArray → Adaptive.Public → Prop :=
fun b a => a.1.size = 22 ∧ a.2.size = 20 ∧ whirSeedPreimage cert.params a.1 a.2 = b
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.Encoded

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.decode : ByteArray → Option Adaptive.Public :=
fun b => if h : ∃ a, Adaptive.Encoded b a then some h.choose else none
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.decode

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.tagged : WhirQromX → Option Adaptive.Public :=
fun x =>
  match x with
  | WhirQromX.hash dom bytes =>
    if (dom == Blake2bDomain.whirTranscriptInit) = true then Adaptive.decode bytes.toByteArray else none
  | WhirQromX.compress dom l r => none
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.tagged

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.lookup : Table → Digest64 → Option Adaptive.Public :=
fun D s =>
  (dbAbsorbInfo D s).bind fun info =>
    if (info.1 == 0 && info.2.1 == V7Challenger.zeroDigest) = true then
      (decodeDigest64 info.2.2.1).bind fun d => (dbPreimage D d).bind Adaptive.tagged
    else none
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.lookup

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.scope : Adaptive.Policy → Table → Scope :=
fun policy D s =>
  have a := (Adaptive.lookup D s).getD (#[], #[]);
  { point := a.1, targets := a.2, weights := policy a.1 a.2 }
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.scope

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.seedKey : (point targets : Array EF) →
  point.size = 22 → targets.size = 20 → WhirQromX :=
fun point targets hp ht =>
  WhirQromX.hash Blake2bDomain.whirTranscriptInit
    (BoundedBytes.ofByteArray (whirSeedPreimage cert.params point targets) ⋯)
-/
#guard_msgs (whitespace := lax) in
#print Adaptive.seedKey

/--
info: @Adaptive.seed_size : ∀ {point targets : Array EF},
  point.size = 22 → targets.size = 20 → (whirSeedPreimage cert.params point targets).size = 1804
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.seed_size

/--
info: @Adaptive.seed_injective : ∀ {p t q u : Array EF},
  p.size = q.size →
    t.size = u.size → whirSeedPreimage cert.params p t = whirSeedPreimage cert.params q u → p = q ∧ t = u
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.seed_injective

/--
info: Adaptive.decode_iff : ∀ (b : ByteArray) (a : Adaptive.Public), Adaptive.decode b = some a ↔ Adaptive.Encoded b a
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.decode_iff

/--
info: Adaptive.stable_lookup : ∀ (D : Table) (x : WhirQromX) (u : WhirQromY) (s : Digest64),
  ¬DbHasCollision whirObs D →
    D x = none → u 0 ∉ touched D → u 0 ≠ s → Adaptive.lookup (Function.update D x (some u)) s = Adaptive.lookup D s
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.stable_lookup

/--
info: Adaptive.stable_scope : ∀ (policy : Adaptive.Policy) (D : Table) (x : WhirQromX) (u : WhirQromY) (s : Digest64),
  ¬DbHasCollision whirObs D →
    D x = none →
      u 0 ∉ touched D → u 0 ≠ s → Adaptive.scope policy (Function.update D x (some u)) s = Adaptive.scope policy D s
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.stable_scope

/--
info: @Adaptive.init_keys : ∀ {D : Table} {H : Answers} {point targets : Array EF} (hp : point.size = 22)
  (ht : targets.size = 20),
  AllQueriesInDb H D (qInitChallenger cert.params point targets) →
    ∃ seed result,
      D (Adaptive.seedKey point targets hp ht) = some seed ∧
        D (absorb1Key 0 V7Challenger.zeroDigest (seed 0)) = some result ∧
          (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets).state = result 0
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.init_keys

/--
info: @Adaptive.lookup_init : ∀ {D : Table} {H : Answers} {point targets : Array EF},
  ¬DbHasCollision whirObs D →
    point.size = 22 →
      targets.size = 20 →
        AllQueriesInDb H D (qInitChallenger cert.params point targets) →
          Adaptive.lookup D (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets).state =
            some (point, targets)
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.lookup_init

/--
info: @Adaptive.lookup_accepted : ∀ {D : Table} {H : Answers} {i : Input} {root : Digest64} {mask : EF},
  ¬DbHasCollision whirObs D →
    verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets (some i.em) i.proof =
        some (root, mask) →
      AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) →
        Adaptive.lookup D (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets).state =
          some (i.point, i.targets)
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.lookup_accepted

/--
info: @Adaptive.aligned_iff : ∀ {D : Table} {H : Answers} {i : Input} {root : Digest64} {mask : EF}
  (policy : Adaptive.Policy),
  ¬DbHasCollision whirObs D →
    verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets (some i.em) i.proof =
        some (root, mask) →
      AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) →
        (Aligned (Adaptive.scope policy D) D i.point i.targets i.em ↔ policy i.point i.targets = i.em.msbWeights)
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.aligned_iff

/--
info: @Adaptive.aligned : ∀ {D : Table} {H : Answers} {i : Input} {root : Digest64} {mask : EF} (policy : Adaptive.Policy),
  ¬DbHasCollision whirObs D →
    policy i.point i.targets = i.em.msbWeights →
      verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets (some i.em) i.proof =
          some (root, mask) →
        AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) →
          Aligned (Adaptive.scope policy D) D i.point i.targets i.em
-/
#guard_msgs (whitespace := lax) in
#check @Adaptive.aligned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.seed_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.seed_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.seed_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.seed_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.decode_iff

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.stable_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.stable_lookup

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.stable_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.stable_scope

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.init_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.init_keys

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.lookup_init' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.lookup_init

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.lookup_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.lookup_accepted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.aligned_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.aligned_iff

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Adaptive.aligned
