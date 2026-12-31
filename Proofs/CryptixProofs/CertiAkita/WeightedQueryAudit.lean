import CryptixProofs.CertiAkita.WeightedScope
import CryptixProofs.CertiAkita.WeightedQueryPath
import CryptixProofs.CertiAkita.WeightedQueryClassify

/-!
# Locks for the first transition and database-dependent public inputs

The work answer and its predecessor pin the selected positions and
shift. The opening implication takes a continuation on the recorded
execution. The complete theorem supplies that continuation.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.positions : (Fin 123 → UInt64) → Query.Positions :=
fun w i => ⟨Cryptix.CertiWHIR.Qrom.maskQueryWord 24 (w i), ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Query.positions

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.indices : Cryptix.CertiWHIR.Qrom.WhirQromY → Query.Positions :=
fun y => Query.positions fun i => wordsOf y ⟨↑i, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Query.indices

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.bad : Finset Query.Index →
  Query.Shift → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun B test y =>
  (Cryptix.CertiWHIR.checkPowDigest 28 (y 0) = true ∧ ∀ (j : Fin 123), Query.indices y j ∈ B) ∨
    match Cryptix.CertiWHIR.Qrom.xofScanExt5 (wordsOf y) 123 with
    | none => True
    | some (fst, α) => test (Query.indices y) α.toModel
-/
#guard_msgs (whitespace := lax) in
#print Query.bad

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Query.Third : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Third.word : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Third.weight : (Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Third.claim : Cryptix.CertiFRI.P3.Fp5Model
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Third.mk
    (word : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model)
    (weight : (Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) (claim : Cryptix.CertiFRI.P3.Fp5Model) : Query.Third
-/
#guard_msgs (whitespace := lax) in
#print Query.Third

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.finish : Steps.Start → StepTarget → EF → EF → EF → Query.Third :=
fun s t a b c =>
  {
    word :=
      Cryptix.CertiWHIR.Qrom.foldWordStep (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel c)
        (Peel.second s.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.rho)
          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.gamma) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a)
          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b))
        (Cryptix.CertiWHIR.Qrom.cosetRep3 27 24),
    weight :=
      Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel c)
        (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b)
          (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a) s.weight)),
    claim := (Updates.advance t.v t.a t.b c).toModel }
-/
#guard_msgs (whitespace := lax) in
#print Query.finish

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.readThird : Scope →
  Table → Cryptix.CertiFRI.P3.Digest64 → Option Query.Third :=
fun scope D st => do
  let __x ← Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st
  match __x with
    | (r, prev, bytes, snd) =>
      have __do_jp := fun __r => do
        let __x ← Steps.readAux scope D 2 prev bytes
        match __x with
          | (base, step) => do
            let __x ← FoldMarker.history D 3 st
            match __x with
              | [c, b, a] => pure (Query.finish base step a b c)
              | x => none;
      if (r != 5) = true then do
        let __r ← failure
        __do_jp __r
      else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print Query.readThird

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Query.NextRoot : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.NextRoot.third : Query.Third
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.NextRoot.root : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.NextRoot.x : EF
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.NextRoot.z : EF
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.NextRoot.mk (third : Query.Third) (root : Cryptix.CertiFRI.P3.Digest64)
    (x z : EF) : Query.NextRoot
-/
#guard_msgs (whitespace := lax) in
#print Query.NextRoot

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.readRoot : Scope →
  Table → Cryptix.CertiFRI.P3.Digest64 → Option Query.NextRoot :=
fun scope D st => do
  let __x ← Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st
  match __x with
    | (r, prev, bytes, y) =>
      have __do_jp := fun __r => do
        let root ← Cryptix.CertiWHIR.Qrom.decodeDigest64 bytes
        let third ← Query.readThird scope D prev
        let __x ← Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (wordsOf y) 0
        match __x with
          | (fst, x, z) => pure { third := third, root := root, x := x, z := z };
      if (r != 6) = true then do
        let __r ← failure
        __do_jp __r
      else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print Query.readRoot

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.next : Query.NextRoot
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.y : EF
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.t : EF
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.mk (next : Query.NextRoot) (y t : EF) : Query.ShiftInput
-/
#guard_msgs (whitespace := lax) in
#print Query.ShiftInput

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.values : Table → ByteArray → Option (EF × EF) :=
fun D bytes => do
  let __x ← Cryptix.CertiWHIR.Qrom.decodeDigest64Pair bytes
  match __x with
    | (d, e) => do
      let y ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod d
      let t ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod e
      pure (y, t)
-/
#guard_msgs (whitespace := lax) in
#print Query.values

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.attach : Option Query.NextRoot →
  Option (EF × EF) → Option Query.ShiftInput :=
fun root pair => do
  let next ← root
  let __x ← pair
  match __x with
    | (y, t) => pure { next := next, y := y, t := t }
-/
#guard_msgs (whitespace := lax) in
#print Query.attach

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.readShift : Scope →
  Table → Cryptix.CertiFRI.P3.Digest64 → Option Query.ShiftInput :=
fun scope D st =>
  (Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st).bind fun x =>
    match x with
    | (r, prev, bytes, snd) => if r = 7 then Query.attach (Query.readRoot scope D prev) (Query.values D bytes) else none
-/
#guard_msgs (whitespace := lax) in
#print Query.readShift

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.exception : Query.ShiftInput → Table → Finset Peel.Leaf :=
fun s D =>
  Peel.badLeaves (Peel.nextList D s.next.root) s.next.third.word (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.next.x)
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.y)
-/
#guard_msgs (whitespace := lax) in
#print Query.ShiftInput.exception

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.test : Query.ShiftInput → Table → Query.Shift :=
fun s D =>
  Peel.ShiftBad (Peel.nextList D s.next.root) s.next.third.word s.next.third.weight s.next.third.claim
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.next.x) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.y)
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.next.z) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel s.t)
-/
#guard_msgs (whitespace := lax) in
#print Query.ShiftInput.test

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.mark : Query.ShiftInput →
  Table → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun s D => Query.bad (s.exception D) (s.test D)
-/
#guard_msgs (whitespace := lax) in
#print Query.ShiftInput.mark

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.branch : Cryptix.CertiWHIR.Qrom.WhirQromX → Query.Branch :=
fun k =>
  match Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some k) with
  | some (r, fst, bs) =>
    if r = 6 then (Cryptix.CertiWHIR.Qrom.decodeDigest64 bs).elim Query.Branch.prior Query.Branch.ood
    else Query.Branch.prior
  | none => (Cryptix.CertiWHIR.Qrom.powKeyInfoOfOpt (some k)).elim Query.Branch.prior fun p => Query.Branch.work p.2
-/
#guard_msgs (whitespace := lax) in
#print Query.branch

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.joint : Scope → Test :=
fun scope D k y =>
  match Query.branch k with
  | Query.Branch.prior => FoldMarker.joint scope D k y
  | Query.Branch.ood root => Peel.oodAnswer (Peel.nextList D root) y
  | Query.Branch.work st => ∃ i, Query.readShift scope D st = some i ∧ i.mark D y
-/
#guard_msgs (whitespace := lax) in
#print Query.joint

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.third : Steps.Start → Updates → Query.Third :=
fun b u =>
  {
    word :=
      Peel.folded b.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma) u,
    weight := (u.afterThree b.weight).weight, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3) }
-/
#guard_msgs (whitespace := lax) in
#print Query.third

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.atRoot : {D : Table} →
  {c : Cryptix.CertiWHIR.TwoCursor} →
    {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {γ ρ v : EF} → Query.Round D c t v root γ ρ → Query.Third → Query.NextRoot :=
fun {D} {c} {t} {root} {γ ρ v} rd e => { third := e, root := rd.nextRoot, x := rd.nextOod[0]!.1, z := rd.nextOod[1]!.1 }
-/
#guard_msgs (whitespace := lax) in
#print Query.atRoot

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.atShift : {D : Table} →
  {c : Cryptix.CertiWHIR.TwoCursor} →
    {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {γ ρ v : EF} → Query.Round D c t v root γ ρ → Query.Third → Query.ShiftInput :=
fun {D} {c} {t} {root} {γ ρ v} rd e => { next := Query.atRoot rd e, y := rd.nextOod[0]!.2, t := rd.nextOod[1]!.2 }
-/
#guard_msgs (whitespace := lax) in
#print Query.atShift

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.entry : Query.ShiftInput →
  Cryptix.CertiWHIR.Qrom.WhirQromY → EF → Cryptix.CertiWHIR.Qrom.RoundEntryState 20 :=
fun i y α =>
  have q := Query.indices y;
  { root := i.next.root,
    wt :=
      Peel.shiftedWeight i.next.third.weight (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel i.next.x)
        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel i.next.z) q (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α),
    claim :=
      Peel.shiftedClaim i.next.third.word i.next.third.claim (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel i.y)
        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel i.t) q (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α) }
-/
#guard_msgs (whitespace := lax) in
#print Query.entry

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.seed : Scope →
  Table → Cryptix.CertiFRI.P3.Digest64 → Option (Cryptix.CertiWHIR.Qrom.RoundEntryState 20) :=
fun scope D st => do
  let __x ← Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st
  match __x with
    | (r, prev, bytes, snd) =>
      have __do_jp := fun __r => do
        let hash ← Cryptix.CertiWHIR.Qrom.decodeDigest64 bytes
        let __x ← Cryptix.CertiWHIR.Qrom.dbPowInfo D hash
        match __x with
          | (fst, parent, y) =>
            have __do_jp := fun __r => do
              let i ← Query.readShift scope D prev
              let __x ← Cryptix.CertiWHIR.Qrom.xofScanExt5 (wordsOf y) 123
              match __x with
                | (fst, α) => pure (Query.entry i y α);
            if (prev != parent) = true then do
              let __r ← failure
              __do_jp __r
            else __do_jp ();
      if (r != 8) = true then do
        let __r ← failure
        __do_jp __r
      else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print Query.seed

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.firstEntry : {D : Table} →
  {c : Cryptix.CertiWHIR.TwoCursor} →
    {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
      {v : EF} →
        {root : Cryptix.CertiFRI.P3.Digest64} →
          {γ ρ : EF} → Query.Round D c t v root γ ρ → Query.Weight 23 → Cryptix.CertiWHIR.Qrom.RoundEntryState 20 :=
fun {D} {c} {t} {v} {root} {γ ρ} rd w =>
  { root := rd.nextRoot, wt := Query.shiftRound rd w, claim := rd.claimOut.toModel }
-/
#guard_msgs (whitespace := lax) in
#print Query.firstEntry

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.actual : Instance →
  EF → EF → Query.Weight 23 → Updates → Query.Third :=
fun s ρ γ w u =>
  {
    word :=
      Peel.folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u,
    weight := (u.afterThree w).weight, claim := Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3) }
-/
#guard_msgs (whitespace := lax) in
#print Query.actual

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.Suffix : Scope → Table → Prop :=
fun scope D =>
  ∀ {point targets : Array EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening} {c : Cryptix.CertiWHIR.TwoCursor}
    {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : EF} {root : Cryptix.CertiFRI.P3.Digest64} {ρ γ β ξ : EF}
    {oods : Array (EF × EF)} (f : Execution.M22 D point targets em c t v root ρ γ β ξ oods) (x : Execution.Keys f)
    (rd : Query.Round D c t v root γ ρ) (rest : Query.Later f rd),
    point.size = 22 →
      oods.size = 2 →
        f.inter = Cryptix.CertiWHIR.Exec.Refines.WhirInterChain.cons rd rest →
          ∀
            (a :
              Cryptix.CertiWHIR.Qrom.InterChainKeysInDbGen 5 D
                (Cryptix.CertiAkita.BlindedHop.context point targets).pAct γ (some ρ)
                (fun j => ((Cryptix.CertiAkita.BlindedHop.context point targets).rcAt j).numQueries) rest),
            Cryptix.CertiWHIR.Qrom.ChMeta rd.t6 8 rd.t6.state ByteArray.empty →
              have e := Query.firstEntry rd (Execution.weight point em β ξ oods);
              Entry.read (Query.seed scope) 1 D rd.t6.state = some e → Inter.Open 1 D e
-/
#guard_msgs (whitespace := lax) in
#print Query.Suffix

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Source.Steady : Source.Reader → Prop :=
fun f =>
  ∀ (D : Table) (x : Cryptix.CertiWHIR.Qrom.WhirQromX) (u : Cryptix.CertiWHIR.Qrom.WhirQromY)
    (s : Cryptix.CertiFRI.P3.Digest64),
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      D x = none → u 0 ∉ touched D → u 0 ≠ s → f (Function.update D x (some u)) s = f D s
-/
#guard_msgs (whitespace := lax) in
#print Source.Steady

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Source.seed : Source.Reader → Entry.Seed :=
fun f D => Query.seed (f D) D
-/
#guard_msgs (whitespace := lax) in
#print Source.seed

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Source.Agree : Scope → Scope → Table → Prop :=
fun σ τ D => ∀ s ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D, σ s = τ s
-/
#guard_msgs (whitespace := lax) in
#print Source.Agree

/--
info: @Query.query_cost : ∀ {k : ℕ}, 8 * k < rc.cert.thrLo → 1 / 2 ^ 28 * (↑k / 2 ^ 24) ^ 123 ≤ 9 / 16 / 2 ^ 259
-/
#guard_msgs (whitespace := lax) in
#check @Query.query_cost

/--
info: Query.rate : ∀ (B : Finset Query.Index) (test : Query.Shift),
  8 * B.card < rc.cert.thrLo →
    (∀ (q : Query.Positions), Cryptix.CertiFRI.Oracle.FractionLE (test q) (1 / 32 / 2 ^ 259)) →
      Cryptix.CertiFRI.Oracle.FractionLE (Query.bad B test) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @Query.rate

/--
info: @Query.clean : ∀ {B : Finset Query.Index} {test : Query.Shift} {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  Cryptix.CertiWHIR.checkPowDigest 28 (y 0) = true →
    ¬Query.bad B test y →
      (¬∀ (i : Fin 123), Query.indices y i ∈ B) ∧
        ∃ n r, Cryptix.CertiWHIR.Qrom.xofScanExt5 (wordsOf y) 123 = some (n, r) ∧ ¬test (Query.indices y) r.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Query.clean

/--
info: @Query.folded_leaf : ∀ {D : Table} {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Query.Round D c t v root γ ρ) (keys : Query.Keys rd) (u : Updates),
      rd.roundAlphas = u.alphas →
        ∀ (point targets : Array EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening) (mask : EF) (j : Fin rd.queries.size),
          have i := ⟨rd.queries[↑j], ⋯⟩;
          have z := Cryptix.CertiWHIR.Qrom.cosetDom3Pt 27 24 i;
          have f :=
            Peel.folded (fromDb D root point targets em mask) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u;
          rd.foldedQueries[↑j].1.toModel = z ∧ rd.foldedQueries[↑j].2.toModel = f z
-/
#guard_msgs (whitespace := lax) in
#check @Query.folded_leaf

/--
info: Query.ShiftInput.rate : ∀ (s : Query.ShiftInput) (D : Table),
  Cryptix.CertiFRI.Oracle.FractionLE (s.mark D) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @Query.ShiftInput.rate

/--
info: Query.joint_rate : ∀ (scope : Scope) (D : Table) (k : Cryptix.CertiWHIR.Qrom.WhirQromX),
  Cryptix.CertiFRI.Oracle.FractionLE (Query.joint scope D k) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @Query.joint_rate

/--
info: @Query.fold_clean : ∀ {scope : Scope} {D : Table}, ¬Trouble (Query.joint scope) D → ¬Trouble (FoldMarker.joint scope) D
-/
#guard_msgs (whitespace := lax) in
#check @Query.fold_clean

/--
info: @Query.root_key : ∀ {k : Cryptix.CertiWHIR.Qrom.WhirQromX} {root : Cryptix.CertiFRI.P3.Digest64},
  Query.branch k = Query.Branch.ood root → root ∈ Cryptix.CertiWHIR.Qrom.keyRefDigests k
-/
#guard_msgs (whitespace := lax) in
#check @Query.root_key

/--
info: @Query.work_key : ∀ {k : Cryptix.CertiWHIR.Qrom.WhirQromX} {st : Cryptix.CertiFRI.P3.Digest64},
  Query.branch k = Query.Branch.work st → st ∈ Cryptix.CertiWHIR.Qrom.keyRefDigests k
-/
#guard_msgs (whitespace := lax) in
#check @Query.work_key

/--
info: @Query.root_mentioned : ∀ {D : Table} (scope : Scope) {st : Cryptix.CertiFRI.P3.Digest64} {o : Query.NextRoot},
  Query.readRoot scope D st = some o → o.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D
-/
#guard_msgs (whitespace := lax) in
#check @Query.root_mentioned

/--
info: @Query.shift_mentioned : ∀ {D : Table} (scope : Scope) {st : Cryptix.CertiFRI.P3.Digest64} {i : Query.ShiftInput},
  Query.readShift scope D st = some i → i.next.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D
-/
#guard_msgs (whitespace := lax) in
#check @Query.shift_mentioned

/--
info: @Query.third_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY}
  (scope : Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ (st : Cryptix.CertiFRI.P3.Digest64),
          u 0 ≠ st → Query.readThird scope (Function.update D x (some u)) st = Query.readThird scope D st
-/
#guard_msgs (whitespace := lax) in
#check @Query.third_stable

/--
info: @Query.root_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY}
  (scope : Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ (st : Cryptix.CertiFRI.P3.Digest64),
          u 0 ≠ st → Query.readRoot scope (Function.update D x (some u)) st = Query.readRoot scope D st
-/
#guard_msgs (whitespace := lax) in
#check @Query.root_stable

/--
info: @Query.values_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ {st : Cryptix.CertiFRI.P3.Digest64} {r : UInt64} {s : Cryptix.CertiFRI.P3.Digest64} {b : ByteArray}
          {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
          Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st = some (r, s, b, y) →
            Query.values (Function.update D x (some u)) b = Query.values D b
-/
#guard_msgs (whitespace := lax) in
#check @Query.values_stable

/--
info: @Query.shift_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY}
  (scope : Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ (st : Cryptix.CertiFRI.P3.Digest64),
          u 0 ≠ st → Query.readShift scope (Function.update D x (some u)) st = Query.readShift scope D st
-/
#guard_msgs (whitespace := lax) in
#check @Query.shift_stable

/--
info: @Query.list_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ {root : Cryptix.CertiFRI.P3.Digest64},
          u 0 ≠ root → Peel.nextList (Function.update D x (some u)) root = Peel.nextList D root
-/
#guard_msgs (whitespace := lax) in
#check @Query.list_stable

/--
info: Query.stable_joint : ∀ (scope : Scope), Stable (Query.joint scope)
-/
#guard_msgs (whitespace := lax) in
#check @Query.stable_joint

/--
info: Query.next_branch : ∀ (state root : Cryptix.CertiFRI.P3.Digest64),
  Query.branch (Cryptix.CertiWHIR.Qrom.absorb1Key 6 state root) = Query.Branch.ood root
-/
#guard_msgs (whitespace := lax) in
#check @Query.next_branch

/--
info: Query.work_branch : ∀ (n : UInt64) (state : Cryptix.CertiFRI.P3.Digest64),
  Query.branch (Cryptix.CertiWHIR.Qrom.powKey n state) = Query.Branch.work state
-/
#guard_msgs (whitespace := lax) in
#check @Query.work_branch

/--
info: @Query.final_step : ∀ {D : Table} {b : Steps.Start} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {u : Updates},
  u.Replay D c t b.claim →
    Query.finish b (u.project b.weight b.claim 2) (u.alpha 0) (u.alpha 1) (u.alpha 2) = Query.third b u
-/
#guard_msgs (whitespace := lax) in
#check @Query.final_step

/--
info: @Query.read_third : ∀ {D : Table} {scope : Scope} {b : Steps.Start} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {u : Updates},
  ¬Trouble (Steps.joint scope) D →
    Steps.readStart scope D t.state = some b →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t b.claim → Query.readThird scope D (u.ch 3).state = some (Query.third b u)
-/
#guard_msgs (whitespace := lax) in
#check @Query.read_third

/--
info: @Query.aligned : ∀ {D : Table} {scope : Scope} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ v : EF}
  (rd : Query.Round D c t v root γ ρ) (keys : Query.Keys rd),
  ¬Trouble (Query.joint scope) D →
    Cryptix.CertiWHIR.Qrom.ChMeta rd.t1 5 rd.t1.state ByteArray.empty → Query.Alignment rd keys
-/
#guard_msgs (whitespace := lax) in
#check @Query.aligned

/--
info: @Query.read_root : ∀ {D : Table} {scope : Scope} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ v : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Query.Round D c t v root γ ρ) (keys : Query.Keys rd),
      Query.Alignment rd keys →
        ∀ {e : Query.Third},
          Query.readThird scope D rd.t1.state = some e →
            Query.readRoot scope D (keys.yRoot 0) = some (Query.atRoot rd e)
-/
#guard_msgs (whitespace := lax) in
#check @Query.read_root

/--
info: @Query.read_shift : ∀ {D : Table} {scope : Scope} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ v : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Query.Round D c t v root γ ρ) (keys : Query.Keys rd),
      Query.Alignment rd keys →
        ∀ {e : Query.Third},
          Query.readThird scope D rd.t1.state = some e →
            Query.readShift scope D (keys.yFl 0) = some (Query.atShift rd e)
-/
#guard_msgs (whitespace := lax) in
#check @Query.read_shift

/--
info: @Query.query_clean : ∀ {D : Table} {scope : Scope} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ v : EF}
  (rd : Query.Round D c t v root γ ρ) (keys : Query.Keys rd),
  ¬Trouble (Query.joint scope) D →
    Query.Alignment rd keys →
      ∀ {e : Query.Third}, Query.readThird scope D rd.t1.state = some e → ¬(Query.atShift rd e).mark D keys.yPow
-/
#guard_msgs (whitespace := lax) in
#check @Query.query_clean

/--
info: Query.seed_root : ∀ (scope : Scope) (D : Table) (st : Cryptix.CertiFRI.P3.Digest64)
  (e : Cryptix.CertiWHIR.Qrom.RoundEntryState 20),
  Query.seed scope D st = some e → e.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D
-/
#guard_msgs (whitespace := lax) in
#check @Query.seed_root

/--
info: Query.seed_stable : ∀ (scope : Scope) (D : Table) (x : Cryptix.CertiWHIR.Qrom.WhirQromX)
  (u : Cryptix.CertiWHIR.Qrom.WhirQromY) (st : Cryptix.CertiFRI.P3.Digest64),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none → u 0 ∉ touched D → u 0 ≠ st → Query.seed scope (Function.update D x (some u)) st = Query.seed scope D st
-/
#guard_msgs (whitespace := lax) in
#check @Query.seed_stable

/--
info: @Query.seed_eq : ∀ {scope : Scope} {D : Table} {i : Query.ShiftInput} {st : Cryptix.CertiFRI.P3.Digest64}
  {y z : Cryptix.CertiWHIR.Qrom.WhirQromY} {nonce : UInt64} {n : ℕ} {α : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D (Cryptix.CertiWHIR.Qrom.absorb1Key 8 st (y 0)) = some z →
      D (Cryptix.CertiWHIR.Qrom.powKey nonce st) = some y →
        Query.readShift scope D st = some i →
          Cryptix.CertiWHIR.Qrom.xofScanExt5 (wordsOf y) 123 = some (n, α) →
            Query.seed scope D (z 0) = some (Query.entry i y α)
-/
#guard_msgs (whitespace := lax) in
#check @Query.seed_eq

/--
info: @Query.advance : ∀ {scope : Scope} {D : Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : EF} {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : EF}
  (rd : Query.Round D c t v root γ ρ) (keys : Query.Keys rd),
  ¬Trouble (Query.joint scope) D →
    Query.Alignment rd keys →
      ∀ {e : Query.Third},
        Query.readThird scope D rd.t1.state = some e →
          have s := Query.atShift rd e;
          Query.seed scope D (keys.yAbsPow 0) = some (Query.entry s keys.yPow rd.shiftRand) ∧
            (¬∀ (j : Fin 123), Query.indices keys.yPow j ∈ s.exception D) ∧
              ¬s.test D (Query.indices keys.yPow) rd.shiftRand.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Query.advance

/--
info: Query.lawful : ∀ (scope : Scope), Entry.Lawful (Query.seed scope)
-/
#guard_msgs (whitespace := lax) in
#check @Query.lawful

/--
info: @Query.same_updates : ∀ {D : Table} {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : EF} (rd : Query.Round D c t v root γ ρ) (u : Updates),
  u.Replay D c t v → rd.t1 = u.ch 3 ∧ rd.claim1 = u.value 3 ∧ rd.roundAlphas = u.alphas
-/
#guard_msgs (whitespace := lax) in
#check @Query.same_updates

/--
info: @Query.entry_eq : ∀ {D : Table} {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : EF}
  {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ (rd : Query.Round D c t v root γ ρ) (k : Query.Keys rd),
      Query.Alignment rd k →
        ∀ (u : Updates),
          u.Replay D c t v →
            ∀ (point targets : Array EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening) (mask : EF) (w : Query.Weight 23),
              have a := fromDb D root point targets em mask;
              Query.entry (Query.atShift rd (Query.actual a ρ γ w u)) k.yPow rd.shiftRand = Query.firstEntry rd w
-/
#guard_msgs (whitespace := lax) in
#check @Query.entry_eq

/--
info: Query.list_eq : ∀ (D : Table) (root : Cryptix.CertiFRI.P3.Digest64), Inter.candidates 1 D root = Peel.nextList D root
-/
#guard_msgs (whitespace := lax) in
#check @Query.list_eq

/--
info: @Query.next_open : ∀ {D : Table} {scope : Scope} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {v : EF} {root : Cryptix.CertiFRI.P3.Digest64} {γ ρ : EF}
  (rd : Query.Round D c t v root γ ρ) (k : Query.Keys rd),
  ¬Trouble (Query.joint scope) D →
    ∀ (u : Updates),
      u.Replay D c t v →
        ∀ (point targets : Array EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening) (mask : EF) (w : Query.Weight 23),
          Query.readThird scope D (u.ch 3).state = some (Query.actual (fromDb D root point targets em mask) ρ γ w u) →
            Peel.Clean (fromDb D root point targets em mask) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u →
              Query.seed scope D rd.t6.state = some (Query.firstEntry rd w) ∧
                (Inter.Open 1 D (Query.firstEntry rd w) → Continued (fromDb D root point targets em mask) ρ γ u w)
-/
#guard_msgs (whitespace := lax) in
#check @Query.next_open

/--
info: @Query.of_accept : ∀ {D : Table} {scope : Scope} {i : Input} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF}
  {H : Answers},
  ¬Trouble (Query.joint scope) D →
    Aligned scope D i.point i.targets i.em →
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
            Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
          some (root, mask) →
        Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (recorder i.point i.targets i.em i.proof) →
          Query.Suffix scope D → ValidOpening D i root mask
-/
#guard_msgs (whitespace := lax) in
#check @Query.of_accept

/--
info: @Query.classified : ∀ {scope : Scope} {D : Table} {k : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  Query.joint scope D k y →
    (∃ r s b, Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some k) = some (r, s, b) ∧ r.toNat ≤ 6) ∨
      ∃ n s prev b z,
        Cryptix.CertiWHIR.Qrom.powKeyInfoOfOpt (some k) = some (n, s) ∧
          Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D s = some (7, prev, b, z)
-/
#guard_msgs (whitespace := lax) in
#check @Query.classified

/--
info: @Source.first : ∀ {σ τ : Scope} {D : Table} {s : Cryptix.CertiFRI.P3.Digest64},
  σ s = τ s → ∀ (b : ByteArray), readFirst σ D s b = readFirst τ D s b
-/
#guard_msgs (whitespace := lax) in
#check @Source.first

/--
info: @Source.second : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D → ∀ (s : Cryptix.CertiFRI.P3.Digest64) (b : ByteArray), readSecond σ D s b = readSecond τ D s b
-/
#guard_msgs (whitespace := lax) in
#check @Source.second

/--
info: @Source.setup : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D →
    ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX) (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
      (∀ s ∈ Cryptix.CertiWHIR.Qrom.keyRefDigests k, σ s = τ s) → (mark σ D k y ↔ mark τ D k y)
-/
#guard_msgs (whitespace := lax) in
#check @Source.setup

/--
info: @Source.start : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D → ∀ (s : Cryptix.CertiFRI.P3.Digest64), Steps.readStart σ D s = Steps.readStart τ D s
-/
#guard_msgs (whitespace := lax) in
#check @Source.start

/--
info: @Source.steps : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D →
    ∀ (j : ℕ) (s : Cryptix.CertiFRI.P3.Digest64) (b : ByteArray), Steps.readAux σ D j s b = Steps.readAux τ D j s b
-/
#guard_msgs (whitespace := lax) in
#check @Source.steps

/--
info: @Source.current : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D → ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX), Steps.current σ D k = Steps.current τ D k
-/
#guard_msgs (whitespace := lax) in
#check @Source.current

/--
info: @Source.early : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D →
    ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX) (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
      (∀ s ∈ Cryptix.CertiWHIR.Qrom.keyRefDigests k, σ s = τ s) → (FoldMarker.joint σ D k y ↔ FoldMarker.joint τ D k y)
-/
#guard_msgs (whitespace := lax) in
#check @Source.early

/--
info: @Source.shift : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D → ∀ (s : Cryptix.CertiFRI.P3.Digest64), Query.readShift σ D s = Query.readShift τ D s
-/
#guard_msgs (whitespace := lax) in
#check @Source.shift

/--
info: @Source.query : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D →
    ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX) (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
      (∀ s ∈ Cryptix.CertiWHIR.Qrom.keyRefDigests k, σ s = τ s) → (Query.joint σ D k y ↔ Query.joint τ D k y)
-/
#guard_msgs (whitespace := lax) in
#check @Source.query

/--
info: @Source.entry : ∀ {σ τ : Scope} {D : Table},
  Source.Agree σ τ D → ∀ (s : Cryptix.CertiFRI.P3.Digest64), Query.seed σ D s = Query.seed τ D s
-/
#guard_msgs (whitespace := lax) in
#check @Source.entry

/--
info: @Source.agree : ∀ {D : Table} {f : Source.Reader},
  Source.Steady f →
    ∀ {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        D x = none → u 0 ∉ touched D → Source.Agree (f (Function.update D x (some u))) (f D) D
-/
#guard_msgs (whitespace := lax) in
#check @Source.agree

/--
info: @Source.stable : ∀ {f : Source.Reader}, Source.Steady f → Stable fun D => Query.joint (f D) D
-/
#guard_msgs (whitespace := lax) in
#check @Source.stable

/--
info: @Source.lawful : ∀ {f : Source.Reader}, Source.Steady f → Entry.Lawful (Source.seed f)
-/
#guard_msgs (whitespace := lax) in
#check @Source.lawful

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.query_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.query_cost

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.folded_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.folded_leaf

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.ShiftInput.rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.ShiftInput.rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.joint_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.joint_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.fold_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.fold_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.root_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.root_key

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.work_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.work_key

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.root_mentioned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.root_mentioned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.shift_mentioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.shift_mentioned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.third_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.third_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.root_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.root_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.values_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.values_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.shift_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.shift_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.list_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.list_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.stable_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.stable_joint

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.next_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.next_branch

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.work_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.work_branch

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.final_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.final_step

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.read_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.read_third

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.aligned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.read_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.read_root

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.read_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.read_shift

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.query_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.query_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.seed_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.seed_root

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.seed_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.seed_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.seed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.seed_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.advance

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.lawful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.lawful

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.same_updates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.same_updates

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.entry_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.list_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.list_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.next_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.next_open

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.of_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.of_accept

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.classified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Query.classified

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.first

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.second

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.setup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.setup

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.start

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.steps

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.current

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.early' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.early

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.shift

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.query

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.entry

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.agree

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Source.lawful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Source.lawful
