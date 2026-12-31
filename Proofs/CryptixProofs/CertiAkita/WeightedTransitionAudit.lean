import CryptixProofs.CertiAkita.WeightedTransitionSuffix

/-!
# Executed weighted M22 transitions from the seeded entry to the terminal check

These locks cover the conditional execution bridge. The marker error and
the transfer to the full Ix verifier have separate obligations.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Transition

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.out : {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} →
  {k m : ℕ} →
    {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} →
      {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
        {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
          Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs →
            Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3) → Cryptix.CertiWHIR.Qrom.InterSc3State m :=
fun {D} {k m} {t t'} {v v'} {xs} p e =>
  {
    s2 :=
      { s1 := { entry := e, c0_0 := p.a 0, c2_0 := p.b 0, α0 := xs[0]! }, c0_1 := p.a 1, c2_1 := p.b 1, α1 := xs[1]! },
    c0_2 := p.a 2, c2_2 := p.b 2, α2 := xs[2]! }
-/
#guard_msgs (whitespace := lax) in
#print Path.out

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Draws : {k : ℕ} →
  Array ℕ → Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Queries k → Prop :=
fun {k} qs q =>
  qs.size = Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k ∧
    ∀ (j : Fin (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k)), qs[↑j]! = ↑(q j)
-/
#guard_msgs (whitespace := lax) in
#print Draws

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Transition.oodState : {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} →
  {k m off : ℕ} →
    {c : Cryptix.CertiWHIR.TwoCursor} →
      {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
        {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
          {root : Cryptix.CertiFRI.P3.Digest64} →
            (rd : Round D k c t v root γ ρ off) →
              Keys rd → Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3) → Cryptix.CertiWHIR.Qrom.InterOodValState m :=
fun {D} {k m off} {c} {t} {v γ ρ} {root} rd keys e =>
  {
    s4 :=
      { s3 := (mid rd keys).out e, nextRoot := rd.nextRoot, oodPt0 := rd.nextOod[0]!.1, oodPt1 := rd.nextOod[1]!.1 },
    oodVal0 := rd.nextOod[0]!.2, oodVal1 := rd.nextOod[1]!.2 }
-/
#guard_msgs (whitespace := lax) in
#print oodState

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Transition.next : {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} →
  {k m off : ℕ} →
    {c : Cryptix.CertiWHIR.TwoCursor} →
      {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
        {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
          {root : Cryptix.CertiFRI.P3.Digest64} →
            Round D k c t v root γ ρ off →
              Cryptix.CertiAkita.BlindedHop.Weighted.Query.Weight (m + 3) → Cryptix.CertiWHIR.Qrom.RoundEntryState m :=
fun {D} {k m off} {c} {t} {v γ ρ} {root} rd w =>
  { root := rd.nextRoot, wt := Cryptix.CertiAkita.BlindedHop.Weighted.Query.shiftRound rd w,
    claim := rd.claimOut.toModel }
-/
#guard_msgs (whitespace := lax) in
#print next

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Transition.state : {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} →
  {c : Cryptix.CertiWHIR.TwoCursor} →
    {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
      {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
        {root : Cryptix.CertiFRI.P3.Digest64} →
          (rd : Last D c t v root) →
            LastKeys rd →
              Cryptix.CertiAkita.BlindedHop.Weighted.Query.Weight 11 → Cryptix.CertiWHIR.Qrom.InterSc3State 8 :=
fun {D} {c} {t} {v} {root} rd keys w =>
  (finalPath rd keys).out { root := root, wt := w, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v }
-/
#guard_msgs (whitespace := lax) in
#print state

/--
info: @Path.claim : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k m : ℕ}
  {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs)
  {e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3)},
  e.claim = Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v →
    (p.out e).claim3 = Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v'
-/
#guard_msgs (whitespace := lax) in
#check @Path.claim

/--
info: @Path.weight : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k m : ℕ}
  {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs)
  (e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3)),
  (p.out e).wt3 = Cryptix.CertiAkita.BlindedHop.Weighted.Query.threeFolds xs e.wt
-/
#guard_msgs (whitespace := lax) in
#check @Path.weight

/--
info: @Path.observed : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ}
  {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs) (j : Fin 3),
  D (Cryptix.CertiWHIR.Qrom.scHashKey (p.a j) (p.b j)) = some (p.msg j) ∧
    D
          (Cryptix.CertiWHIR.Qrom.absorb1Key ((6 * k + 2).toUInt64 + (↑j + 1).toUInt64) (p.ch j.castSucc).state
            (p.msg j 0)) =
        some (p.block j) ∧
      Cryptix.CertiWHIR.Qrom.ChMeta (p.ch j.succ) ((6 * k + 2).toUInt64 + (↑j + 1).toUInt64) (p.block j 0)
        ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Path.observed

/--
info: @Path.metadata : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ}
  {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs),
  Cryptix.CertiWHIR.Qrom.ChMeta t (6 * k + 2).toUInt64 t.state ByteArray.empty →
    ∀ (i : Fin 4),
      Cryptix.CertiWHIR.Qrom.ChMeta (p.ch i) ((6 * k + 2).toUInt64 + (↑i).toUInt64) (p.ch i).state ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Path.metadata

/--
info: @Path.scan : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    1 ≤ k →
      k < 5 →
        Cryptix.CertiWHIR.Qrom.ChMeta t (6 * k + 2).toUInt64 t.state ByteArray.empty →
          ∀ (j : Fin 3) {test : Cryptix.CertiFRI.P3.Fp5Model → Prop},
            ¬Cryptix.CertiAkita.BlindedHop.Weighted.Inter.answer test (p.block j) →
              ¬test (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel xs[↑j]!) ∧
                ∃ n,
                  Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf (p.block j)) 0 =
                    some (n, xs[↑j]!)
-/
#guard_msgs (whitespace := lax) in
#check @Path.scan

/--
info: @Path.triple : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs)
  {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {e : Cryptix.CertiWHIR.Qrom.RoundEntryState (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1) + 3)},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
      1 ≤ k →
        k < 5 →
          Cryptix.CertiWHIR.Qrom.ChMeta t (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) t.state
              ByteArray.empty →
            Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k D t.state = some e →
              Cryptix.CertiWHIR.Qrom.dbInterSc3 (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k)
                    (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) D t'.state =
                  some (p.out e) ∧
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Clean k D (p.out e) ∧
                  Cryptix.CertiWHIR.Qrom.ChMeta t' (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k + 3) t'.state
                    ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Path.triple

/--
info: @root_stream : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {k q off : ℕ} {r : UInt64},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀
      (rd :
        Cryptix.CertiWHIR.Exec.Refines.WhirInterRoundData (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
          Cryptix.CertiAkita.BlindedHop.Weighted.Query.active k c t v root γ (some ρ) q off)
      (keys :
        Cryptix.CertiWHIR.Qrom.InterRoundKeysInDbGen 5 D Cryptix.CertiAkita.BlindedHop.Weighted.Query.active k r c t v
          root γ (some ρ) q off rd),
      Cryptix.CertiWHIR.Qrom.ChMeta rd.t1 (r + 3) rd.t1.state ByteArray.empty →
        Cryptix.CertiWHIR.Qrom.isWhirAbsSqzRoundFor 5 (r + 4) = true →
          rd.nextOod.size = 2 ∧
            (∀ (n : ℕ) (x z : Cryptix.CertiFRI.P3.GoldilocksExt5),
                Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yRoot) 0 =
                    some (n, x, z) →
                  x = rd.nextOod[0]!.1 ∧ z = rd.nextOod[1]!.1) ∧
              Cryptix.CertiWHIR.Qrom.ChMeta rd.t3 (r + 4) (keys.yRoot 0)
                (Cryptix.CertiWHIR.Qrom.digest64PairBytes (keys.yOod0 0) (keys.yOod1 0))
-/
#guard_msgs (whitespace := lax) in
#check @root_stream

/--
info: @work_stream : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {leaves count : ℕ}
  {t tPow t₄ t₅ : Cryptix.CertiFRI.P3.V7.V7Challenger} {qs : Array ℕ} {r : UInt64}
  {nonce : Cryptix.CertiFRI.P3.Goldilocks} {st digest : Cryptix.CertiFRI.P3.Digest64}
  {y z : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (pos : 0 < count) (space : count ≤ 192),
      Cryptix.CertiWHIR.Qrom.isWhirPowRoundFor 5 (r + 1) = true →
        Cryptix.CertiWHIR.Qrom.ChMeta (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t) r
            st ByteArray.empty →
          D (Cryptix.CertiWHIR.Qrom.powKey nonce.val st) = some y →
            D (Cryptix.CertiWHIR.Qrom.absorb1Key (r + 1) st (y 0)) = some z →
              Cryptix.CertiWHIR.powDigestWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t nonce = (tPow, digest) ∧
                  Cryptix.CertiWHIR.checkPowDigest 28 digest = true ∧ t₄ = tPow.observeDigest64 digest →
                Cryptix.CertiWHIR.sampleQueryIndicesWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₄ leaves
                      count =
                    some (t₅, qs) →
                  Cryptix.CertiWHIR.checkPowDigest 28 (y 0) = true ∧
                    qs.size = count ∧
                      (∀ (j : Fin count),
                          qs[↑j]! =
                            Cryptix.CertiWHIR.Qrom.maskQueryWord leaves
                              (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y ⟨↑j, ⋯⟩)) ∧
                        Cryptix.CertiWHIR.Qrom.XofStreamAligned (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
                          (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y)
                          (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₅) count
-/
#guard_msgs (whitespace := lax) in
#check @work_stream

/--
info: @work : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ}
  {t tPow t₄ t₅ : Cryptix.CertiFRI.P3.V7.V7Challenger} {qs : Array ℕ} {r : UInt64}
  {nonce : Cryptix.CertiFRI.P3.Goldilocks} {st digest : Cryptix.CertiFRI.P3.Digest64}
  {y z : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (lo : 1 ≤ k) (hi : k < 5),
      Cryptix.CertiWHIR.Qrom.isWhirPowRoundFor 5 (r + 1) = true →
        Cryptix.CertiWHIR.Qrom.ChMeta (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t) r
            st ByteArray.empty →
          D (Cryptix.CertiWHIR.Qrom.powKey nonce.val st) = some y →
            D (Cryptix.CertiWHIR.Qrom.absorb1Key (r + 1) st (y 0)) = some z →
              Cryptix.CertiWHIR.powDigestWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t nonce = (tPow, digest) ∧
                  Cryptix.CertiWHIR.checkPowDigest 28 digest = true ∧ t₄ = tPow.observeDigest64 digest →
                Cryptix.CertiWHIR.sampleQueryIndicesWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₄
                      (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k)
                      (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k) =
                    some (t₅, qs) →
                  Cryptix.CertiWHIR.checkPowDigest (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.stage k).qpow (y 0) =
                      true ∧
                    Draws qs (positions lo hi y) ∧
                      Cryptix.CertiWHIR.Qrom.XofStreamAligned (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
                        (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y)
                        (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₅)
                        (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k)
-/
#guard_msgs (whitespace := lax) in
#check @work

/--
info: @leaf : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k m : ℕ} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {t' : Cryptix.CertiFRI.P3.V7.V7Challenger} {v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  (p : Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path D k t v t' v' xs)
  (e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3)),
  e.root = root →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      k < 5 →
        xs.size = 3 →
          ∀ {qs : Array ℕ} {rows : Array (Array (Array ByteArray))} {siblings : Array Cryptix.CertiFRI.P3.Digest64},
            (Cryptix.CertiFRI.P3.prunedMmcs
                      (Cryptix.CertiWHIR.whirMerkleHasherWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
                        Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.pAct.mode.leafDomain)).verifyMultiBatch
                  root #[{ width := 1, logHeight := Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k }] qs rows
                  { siblingHashes := siblings } =
                true →
              Cryptix.CertiWHIR.Qrom.merkleOpeningKeysInDbFor 5 D
                  Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.pAct.mode.leafDomain
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k) qs rows siblings →
                ∀ {i : ℕ} (q : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Leaf k),
                  qs[i]? = some ↑q →
                    ∀ {lf payload salt : ByteArray},
                      rows[i]? = some #[#[lf]] →
                        lf = payload ++ salt →
                          payload.size = 8 * 40 →
                            salt.size = 64 →
                              ∀ {vals : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
                                {x base : Cryptix.CertiFRI.P3.Goldilocks}
                                {a : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
                                Cryptix.CertiWHIR.decodeExt5Leaf payload 8 = some vals →
                                  Cryptix.CertiWHIR.cosetLeafPoint
                                        (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.logSize k)
                                        (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k) ↑q =
                                      some x →
                                    Cryptix.CertiWHIR.foldCosetLeaf vals x xs = some (a, base) →
                                      (Cryptix.CertiFRI.P3.GoldilocksExt5.embed base).toModel =
                                          Cryptix.CertiAkita.BlindedHop.Weighted.Inter.point k q ∧
                                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a =
                                          Cryptix.CertiAkita.BlindedHop.Weighted.Inter.thirdWord k D (p.out e)
                                            (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.point k q)
-/
#guard_msgs (whitespace := lax) in
#check @leaf

/--
info: @folded : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k m off : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
  (e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3)),
  e.root = root →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      1 ≤ k →
        k < 5 →
          ∀ {q : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Queries k},
            Draws rd.queries q →
              ∀ (j : Fin (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k)),
                rd.foldedQueries[↑j]!.1.toModel = Cryptix.CertiAkita.BlindedHop.Weighted.Inter.point k (q j) ∧
                  rd.foldedQueries[↑j]!.2.toModel =
                    Cryptix.CertiAkita.BlindedHop.Weighted.Inter.thirdWord k D ((mid rd keys).out e)
                      (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.point k (q j))
-/
#guard_msgs (whitespace := lax) in
#check @folded

/--
info: @agreement : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Last D c t v root) (keys : LastKeys rd)
  (e : Cryptix.CertiWHIR.Qrom.RoundEntryState 11),
  e.root = root →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      ∀ {q : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Queries 4},
        Draws rd.queries q →
          ∀ (j : Fin (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count 4)),
            Cryptix.CertiAkita.BlindedHop.Weighted.Inter.thirdWord 4 D ((finalPath rd keys).out e)
                (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.point 4 (q j)) =
              Polynomial.eval (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.point 4 (q j))
                (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 rd.residual)
-/
#guard_msgs (whitespace := lax) in
#check @agreement

/--
info: @shifted : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k m off : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
  (e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3)),
  e.root = root →
    e.claim = Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v →
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        1 ≤ k →
          k < 5 →
            ∀ {q : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Queries k},
              Draws rd.queries q →
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.out D (oodState rd keys e) q rd.shiftRand.toModel =
                  next rd e.wt
-/
#guard_msgs (whitespace := lax) in
#check @shifted

/--
info: @next_read : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k off : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
  {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (lo : 1 ≤ k) (hi : k < 5)
      {s : Cryptix.CertiWHIR.Qrom.InterOodValState (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1))},
      Cryptix.CertiWHIR.Qrom.dbInterOodVal (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k)
            (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) D (keys.yFl 0) =
          some s →
        ∀ {n : ℕ},
          Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf keys.yPow)
                (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k) =
              some (n, rd.shiftRand) →
            Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed (k + 1) D rd.t6.state =
              some
                (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.out D s (positions lo hi keys.yPow) rd.shiftRand.toModel)
-/
#guard_msgs (whitespace := lax) in
#check @next_read

/--
info: @ood : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k off : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
  {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {e : Cryptix.CertiWHIR.Qrom.RoundEntryState (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1) + 3)},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
      1 ≤ k →
        k + 1 < 5 →
          Cryptix.CertiWHIR.Qrom.ChMeta rd.t1 (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k + 3) rd.t1.state
              ByteArray.empty →
            Cryptix.CertiWHIR.Qrom.dbInterSc3 (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k)
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) D rd.t1.state =
                some ((mid rd keys).out e) →
              Cryptix.CertiWHIR.Qrom.dbInterOodVal (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k)
                    (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) D (keys.yFl 0) =
                  some (oodState rd keys e) ∧
                ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad
                      (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.candidates (k + 1) D rd.nextRoot)
                      rd.nextOod[0]!.1.toModel ∧
                  Cryptix.CertiWHIR.Qrom.ChMeta rd.t3 (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k + 4)
                    (keys.yRoot 0) (Cryptix.CertiWHIR.Qrom.digest64PairBytes (keys.yOod0 0) (keys.yOod1 0))
-/
#guard_msgs (whitespace := lax) in
#check @ood

/--
info: @shift : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k off : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
  {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {s : Cryptix.CertiWHIR.Qrom.InterOodValState (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1))},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
      1 ≤ k →
        k + 1 < 5 →
          Cryptix.CertiWHIR.Qrom.dbInterOodVal (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k)
                (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) D (keys.yFl 0) =
              some s →
            ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.candidates (k + 1) D s.s4.nextRoot)
                  s.s4.oodPt0.toModel →
              Cryptix.CertiWHIR.Qrom.ChMeta rd.t3 (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k + 4)
                  (keys.yRoot 0) (Cryptix.CertiWHIR.Qrom.digest64PairBytes (keys.yOod0 0) (keys.yOod1 0)) →
                ∃ q,
                  Draws rd.queries q ∧
                    Cryptix.CertiAkita.BlindedHop.Weighted.Inter.CleanShift D s q rd.shiftRand.toModel ∧
                      Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed (k + 1) D rd.t6.state =
                        some (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.out D s q rd.shiftRand.toModel)
-/
#guard_msgs (whitespace := lax) in
#check @shift

/--
info: @step : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k off : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Round D k c t v root γ ρ off) (keys : Keys rd)
  {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {w :
    Cryptix.CertiAkita.BlindedHop.Weighted.Query.Weight
      (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1) + 3)},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
      1 ≤ k →
        k + 1 < 5 →
          Cryptix.CertiWHIR.Qrom.ChMeta t (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base k) t.state
              ByteArray.empty →
            Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k D t.state =
                some { root := root, wt := w, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v } →
              have s :=
                oodState rd keys { root := root, wt := w, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v };
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Link k D s (next rd w) ∧
                Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed (k + 1) D rd.t6.state = some (next rd w) ∧
                  Cryptix.CertiWHIR.Qrom.ChMeta rd.t6 (Cryptix.CertiAkita.BlindedHop.Weighted.Later.base (k + 1))
                    rd.t6.state ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @step

/--
info: @chain : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c c' : Cryptix.CertiWHIR.TwoCursor}
  {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} {v v' γ ρ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root root' : Cryptix.CertiFRI.P3.Digest64} {xs xs' : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {gs gs' : Array Cryptix.CertiWHIR.GluedClaim} {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  (rest :
    Cryptix.CertiWHIR.Exec.Refines.WhirInterChain (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
      Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.pAct γ (some ρ)
      Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count 1 3 c t v root xs gs c' t' v' root' xs' gs')
  (keys :
    Cryptix.CertiWHIR.Qrom.InterChainKeysInDbGen 5 D Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.pAct γ (some ρ)
      Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count rest),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
      Cryptix.CertiWHIR.Qrom.ChMeta t 8 t.state ByteArray.empty →
        ∀ {w : Cryptix.CertiAkita.BlindedHop.Weighted.Query.Weight 20},
          Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed 1 D t.state =
              some { root := root, wt := w, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v } →
            have last :=
              { root := root', wt := Cryptix.CertiAkita.BlindedHop.Weighted.Query.carry rest w,
                claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v' };
            Cryptix.CertiWHIR.Qrom.ChMeta t' 26 t'.state ByteArray.empty ∧
              Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed 4 D t'.state = some last ∧
                (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Open 4 D last →
                  Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Open 1 D
                    { root := root, wt := w, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v })
-/
#guard_msgs (whitespace := lax) in
#check @chain

/--
info: @finalWork : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {root : Cryptix.CertiFRI.P3.Digest64} (rd : Last D c t v root) (keys : LastKeys rd),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Cryptix.CertiWHIR.Qrom.ChMeta rd.t1 29 rd.t1.state ByteArray.empty →
      Cryptix.CertiWHIR.checkPowDigest (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.stage 4).qpow (keys.yPow 0) =
          true ∧
        Draws rd.queries (positions ⋯ ⋯ keys.yPow)
-/
#guard_msgs (whitespace := lax) in
#check @finalWork

/--
info: @Cryptix.CertiAkita.BlindedHop.Weighted.Transition.residual : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64} (rd : Last D c t v root)
  (keys : LastKeys rd) {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {w : Cryptix.CertiAkita.BlindedHop.Weighted.Query.Weight 11},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
      Cryptix.CertiWHIR.Qrom.ChMeta t 26 t.state ByteArray.empty →
        Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed 4 D t.state =
            some { root := root, wt := w, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v } →
          have u := state rd keys w;
          Cryptix.CertiAkita.BlindedHop.Weighted.Entry.beforeTerminal seed D rd.t1.state = some u ∧
            (rd.claimOut.toModel =
                Cryptix.CertiWHIR.Qrom.whirClaimSum
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Query.threeFolds rd.roundAlphas w)
                  (Cryptix.CertiWHIR.Exec.Refines.polyTable 8
                    (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 rd.residual)) →
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Final D u rd.residual (positions ⋯ ⋯ keys.yPow))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BlindedHop.Weighted.Transition.residual

/--
info: @suffix : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t v root ρ γ β ξ oods)
  (k : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.Keys f)
  (rd : Cryptix.CertiAkita.BlindedHop.Weighted.Query.Round D c t v root γ ρ)
  (rest : Cryptix.CertiAkita.BlindedHop.Weighted.Query.Later f rd),
  f.inter = Cryptix.CertiWHIR.Exec.Refines.WhirInterChain.cons rd rest →
    ∀
      (kRest :
        Cryptix.CertiWHIR.Qrom.InterChainKeysInDbGen 5 D (Cryptix.CertiAkita.BlindedHop.context point targets).pAct γ
          (some ρ) (fun j => ((Cryptix.CertiAkita.BlindedHop.context point targets).rcAt j).numQueries) rest),
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        Cryptix.CertiWHIR.Qrom.ChMeta rd.t6 8 rd.t6.state ByteArray.empty →
          Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read seed 1 D rd.t6.state =
              some
                (Cryptix.CertiAkita.BlindedHop.Weighted.Query.firstEntry rd
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods)) →
            ¬Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit seed D →
              (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.terminal seed D f.rdFin.t5.state =
                    some
                      { wt := Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminalWeight f,
                        poly :=
                          Cryptix.CertiWHIR.Exec.Refines.polyTable 8
                            (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 f.rdFin.residual),
                        claim := f.rdFin.claimOut.toModel } →
                  f.rdFin.claimOut.toModel =
                    Cryptix.CertiWHIR.Qrom.whirClaimSum (Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminalWeight f)
                      (Cryptix.CertiWHIR.Exec.Refines.polyTable 8
                        (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 f.rdFin.residual))) →
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Open 1 D
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Query.firstEntry rd
                    (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods))
-/
#guard_msgs (whitespace := lax) in
#check @suffix

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Path.claim

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Path.weight

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Path.observed

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Path.metadata

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.scan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Path.scan

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.Path.triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Path.triple

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.root_stream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms root_stream

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.work_stream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms work_stream

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms work

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leaf

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.folded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms folded

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms agreement

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.next_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms next_read

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.ood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ood

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.finalWork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finalWork

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BlindedHop.Weighted.Transition.residual

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Transition.suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms suffix
