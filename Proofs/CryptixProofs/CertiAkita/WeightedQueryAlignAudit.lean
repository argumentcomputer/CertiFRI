import CryptixProofs.CertiAkita.WeightedQueryAlign

/-!
# M22 shifted claim from the two observed streams

These locks concern the first weighted round. Later transitions and
the transfer to the full Ix verifier have separate obligations.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Query

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} (rd : Round D c t v root γ ρ) (keys : Keys rd) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.len : rd.nextOod.size = 2
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.scan : ∃ n,
      Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yRoot) 0 =
        some (n, rd.nextOod[0]!.1, rd.nextOod[1]!.1)
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.unique : ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad
        (Cryptix.CertiAkita.BlindedHop.Weighted.Peel.nextList D rd.nextRoot) rd.nextOod[0]!.1.toModel
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.pow : Cryptix.CertiWHIR.checkPowDigest 28 (keys.yPow 0) = true
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.size : rd.queries.size = 123
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.query : ∀ (i : Fin 123),
      rd.queries[↑i]! = ↑(indices keys.yPow i)
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.shift : ∀ (n : ℕ) (α : Cryptix.CertiFRI.P3.GoldilocksExt5),
      Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yPow) 123 = some (n, α) →
        α = rd.shiftRand
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment.mk {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
    {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
    {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
    {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {rd : Round D c t v root γ ρ} {keys : Keys rd}
    (len : rd.nextOod.size = 2)
    (scan :
      ∃ n,
        Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yRoot) 0 =
          some (n, rd.nextOod[0]!.1, rd.nextOod[1]!.1))
    (unique :
      ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad
          (Cryptix.CertiAkita.BlindedHop.Weighted.Peel.nextList D rd.nextRoot) rd.nextOod[0]!.1.toModel)
    (pow : Cryptix.CertiWHIR.checkPowDigest 28 (keys.yPow 0) = true) (size : rd.queries.size = 123)
    (query : ∀ (i : Fin 123), rd.queries[↑i]! = ↑(indices keys.yPow i))
    (shift :
      ∀ (n : ℕ) (α : Cryptix.CertiFRI.P3.GoldilocksExt5),
        Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yPow) 123 =
            some (n, α) →
          α = rd.shiftRand) :
    Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment

/--
info: @root_stream : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Round D c t v root γ ρ) (keys : Keys rd),
      Cryptix.CertiWHIR.Qrom.ChMeta rd.t1 5 rd.t1.state ByteArray.empty →
        rd.nextOod.size = 2 ∧
          (∀ (n : ℕ) (x z : Cryptix.CertiFRI.P3.GoldilocksExt5),
              Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yRoot) 0 =
                  some (n, x, z) →
                x = rd.nextOod[0]!.1 ∧ z = rd.nextOod[1]!.1) ∧
            Cryptix.CertiWHIR.Qrom.ChMeta rd.t3 6 (keys.yRoot 0)
              (Cryptix.CertiWHIR.Qrom.digest64PairBytes (keys.yOod0 0) (keys.yOod1 0))
-/
#guard_msgs (whitespace := lax) in
#check @root_stream

/--
info: @query_stream : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Round D c t v root γ ρ) (keys : Keys rd),
      Cryptix.CertiWHIR.Qrom.ChMeta rd.t3 6 (keys.yRoot 0)
          (Cryptix.CertiWHIR.Qrom.digest64PairBytes (keys.yOod0 0) (keys.yOod1 0)) →
        Cryptix.CertiWHIR.checkPowDigest 28 (keys.yPow 0) = true ∧
          rd.queries.size = 123 ∧
            (∀ (i : Fin 123), rd.queries[↑i]! = ↑(indices keys.yPow i)) ∧
              ∀ (n : ℕ) (α : Cryptix.CertiFRI.P3.GoldilocksExt5),
                Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yPow) 123 =
                    some (n, α) →
                  α = rd.shiftRand
-/
#guard_msgs (whitespace := lax) in
#check @query_stream

/--
info: @align : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Round D c t v root γ ρ) (keys : Keys rd),
      Cryptix.CertiWHIR.Qrom.ChMeta rd.t1 5 rd.t1.state ByteArray.empty →
        ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodAnswer
              (Cryptix.CertiAkita.BlindedHop.Weighted.Peel.nextList D rd.nextRoot) keys.yRoot →
          Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys
-/
#guard_msgs (whitespace := lax) in
#check @align

/--
info: @claim_out : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} (rd : Round D c t v root γ ρ)
  (keys : Keys rd),
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys →
    rd.claimOut.toModel =
      rd.claim1.toModel + rd.shiftRand.toModel * rd.nextOod[0]!.2.toModel +
          rd.shiftRand.toModel ^ 2 * rd.nextOod[1]!.2.toModel +
        ∑ j, rd.shiftRand.toModel ^ (3 + ↑j) * rd.foldedQueries[↑j]!.2.toModel
-/
#guard_msgs (whitespace := lax) in
#check @claim_out

/--
info: @folded_points : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} (rd : Round D c t v root γ ρ)
  (keys : Keys rd),
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      ∀ (u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates),
        rd.roundAlphas = u.alphas →
          ∀ (point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening)
            (mask : Cryptix.CertiAkita.BlindedHop.Weighted.EF) (j : Fin 123),
            have q := Cryptix.CertiAkita.BlindedHop.Weighted.Peel.pts (indices keys.yPow) j;
            have f :=
              Cryptix.CertiAkita.BlindedHop.Weighted.Peel.folded
                (Cryptix.CertiAkita.BlindedHop.Weighted.fromDb D root point targets em mask)
                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u;
            rd.foldedQueries[↑j]!.1.toModel = q ∧ rd.foldedQueries[↑j]!.2.toModel = f q
-/
#guard_msgs (whitespace := lax) in
#check @folded_points

/--
info: @shifted : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} (rd : Round D c t v root γ ρ)
  (keys : Keys rd),
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      ∀ (u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates),
        rd.roundAlphas = u.alphas →
          ∀ (point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening)
            (mask : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
            rd.claimOut.toModel =
              Cryptix.CertiAkita.BlindedHop.Weighted.Peel.shiftedClaim
                (Cryptix.CertiAkita.BlindedHop.Weighted.Peel.folded
                  (Cryptix.CertiAkita.BlindedHop.Weighted.fromDb D root point targets em mask)
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u)
                rd.claim1.toModel rd.nextOod[0]!.2.toModel rd.nextOod[1]!.2.toModel (indices keys.yPow)
                rd.shiftRand.toModel
-/
#guard_msgs (whitespace := lax) in
#check @shifted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.root_stream' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms root_stream

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.query_stream' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms query_stream

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.align' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms align

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.claim_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms claim_out

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.folded_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms folded_points

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted
