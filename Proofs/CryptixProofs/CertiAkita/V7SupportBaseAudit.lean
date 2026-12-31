import CryptixProofs.CertiAkita.V7SupportBase

/-! Base-subfield membership, restoration, and actual compiled v7 batch query support. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Ground : Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun x => ∃ y, x = Cryptix.CertiAkita.V7.Merkle.base y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Ground

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Base : Cryptix.CertiAkita.V7.Support.Rows.Row → Prop :=
fun r => ∀ x ∈ r.toList, Cryptix.CertiAkita.V7.Support.Rows.Ground x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Base

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Plain : List Cryptix.CertiAkita.V7.Support.Rows.Row → Prop :=
fun rs => ∀ r ∈ rs, Cryptix.CertiAkita.V7.Support.Rows.Base r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Plain

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Opened : Cryptix.CertiAkita.V7.Support.Rows.Pile → Prop :=
fun xs => ∀ rs ∈ xs.toList, Cryptix.CertiAkita.V7.Support.Rows.Plain rs.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Opened

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Query.{u_1} : Cryptix.CertiFRI.Oracle.FSQuery Empty (fun x => PUnit.{u_1 + 1})
    Cryptix.CertiAkita.V7.Merkle.Query →
  Prop :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Oracle.FSQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.rows xs) =>
    Cryptix.CertiAkita.V7.Support.Rows.Base xs
  | x => True
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Query

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Keeps : {α : Type} →
  (α → Prop) → Cryptix.CertiAkita.V7.Support.Rows.H α → Prop :=
fun {α} post x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x (Cryptix.CertiAkita.V7.Support.Rows.Keeps._f post)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Keeps

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.Good : Cryptix.CertiAkita.V7.Support.Rows.LogicalKey → Prop :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Oracle.SpongeQuery.chal i prev m => (Cryptix.CertiFRI.Exec.digestsIn m.chunk).length ≤ 1
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.rows xs) =>
    Cryptix.CertiAkita.V7.Support.Rows.Base xs
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.node a b) => True
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Good

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Support.Rows.Small : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun sys b => { i // Cryptix.CertiAkita.V7.Support.Rows.Good ↑i.1 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.Small

/--
info: def Cryptix.CertiAkita.V7.Support.Rows.includeKey : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Support.Rows.Small sys b → Cryptix.CertiAkita.V7.Support.Small sys b :=
fun sys b i => ⟨↑i, Cryptix.CertiAkita.V7.Support.Rows.includeKey._proof_1 sys b i⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.includeKey

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Support.Rows.narrow : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Support.Logical Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
        Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model →
      Option
        (Cryptix.CertiAkita.V7.Support.Restricted Cryptix.CertiAkita.V7.Support.Rows.Good
          (Cryptix.CertiAkita.V7.Sponge.steps b) (Cryptix.CertiAkita.V7.Sponge.chunks sys b)
          (Cryptix.CertiAkita.V7.Sponge.rows sys)) :=
fun sys b =>
  Cryptix.CertiAkita.V7.Support.restricted Cryptix.CertiAkita.V7.Support.Rows.Good
    (Cryptix.CertiAkita.V7.Sponge.steps b) (Cryptix.CertiAkita.V7.Sponge.chunks sys b)
    (Cryptix.CertiAkita.V7.Sponge.rows sys)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Rows.narrow

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.group : ∀ {rs : List Cryptix.CertiAkita.V7.Support.Rows.Row}
  (dims : List Cryptix.CertiFRI.Dimensions) (height : ℕ),
  Cryptix.CertiAkita.V7.Support.Rows.Plain rs →
    ∀ x ∈ Cryptix.CertiFRI.Merkle.groupRows dims rs height, Cryptix.CertiAkita.V7.Support.Rows.Ground x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.group

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.digest : ∀ {rs : List Cryptix.CertiAkita.V7.Support.Rows.Row}
  (dims : List Cryptix.CertiFRI.Dimensions) (height : ℕ),
  Cryptix.CertiAkita.V7.Support.Rows.Plain rs →
    Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Query
      (Cryptix.CertiFRI.Oracle.MerkleRO.groupDigestM dims rs height)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.digest

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.openings : ∀ {xs : Cryptix.CertiAkita.V7.Support.Rows.Pile},
  Cryptix.CertiAkita.V7.Support.Rows.Opened xs →
    ∀ (root : Cryptix.CertiFRI.P3.Digest64) (dims : Array Cryptix.CertiFRI.Dimensions) (indices : Array ℕ)
      (paths : Array (List Cryptix.CertiFRI.P3.Digest64)),
      Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Query
        (Cryptix.CertiFRI.Oracle.verifyOpeningsM root dims indices xs paths)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.openings

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.row_bytes : ∀ {r : Cryptix.CertiAkita.V7.Support.Rows.Row},
  Cryptix.CertiAkita.V7.Support.Rows.Base r →
    Cryptix.CertiAkita.V7.Merkle.rowBytes r =
      Cryptix.Merkle.Blake2b8Way.baseRowBytes (Array.map Cryptix.CertiAkita.V7.Merkle.project r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.row_bytes

/--
info: Cryptix.CertiAkita.V7.Support.Rows.input : ∀ (xs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)),
  Cryptix.CertiAkita.V7.Support.Rows.Plain
    (Array.map (fun x => Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.base.toModel x) xs).toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.input

/--
info: Cryptix.CertiAkita.V7.Support.Rows.embedded : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  Cryptix.CertiAkita.V7.Support.Rows.Ground (Cryptix.CertiFRI.P3.Fp5Model.embed x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.embedded

/--
info: Cryptix.CertiAkita.V7.Support.Rows.commit : ∀ (r : Cryptix.CertiAkita.V7.Support.Rows.Row),
  Cryptix.CertiAkita.V7.Support.Rows.Base
    (Cryptix.CertiFRI.Compiled.encRow Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.leafEnc r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.commit

/--
info: Cryptix.CertiAkita.V7.Support.Rows.leaves : ∀ (dims : List Cryptix.CertiFRI.Dimensions) (height : ℕ)
  (qs : List (ℕ × List Cryptix.CertiAkita.V7.Support.Rows.Row)),
  (∀ x ∈ qs, Cryptix.CertiAkita.V7.Support.Rows.Plain x.2) →
    Cryptix.CertiAkita.V7.Support.Rows.Keeps Cryptix.CertiAkita.V7.Support.Rows.All
      (Cryptix.CertiFRI.Exec.Stark.leavesM dims height qs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.leaves

/--
info: Cryptix.CertiAkita.V7.Support.Rows.ascend : ∀ (dims : List Cryptix.CertiFRI.Dimensions) (height : ℕ)
  (ns : List Cryptix.CertiAkita.V7.Support.Rows.Tree) (ds : List Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Support.Rows.All ns →
    Cryptix.CertiAkita.V7.Support.Rows.Keeps Cryptix.CertiAkita.V7.Support.Rows.Next
      (Cryptix.CertiFRI.Exec.Stark.ascendM dims height ns ds)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.ascend

/--
info: Cryptix.CertiAkita.V7.Support.Rows.walk : ∀ (dims : List Cryptix.CertiFRI.Dimensions) (height : ℕ)
  (ns : List Cryptix.CertiAkita.V7.Support.Rows.Tree) (ds : List Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Support.Rows.All ns →
    Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Query
      (Cryptix.CertiFRI.Exec.Stark.walkM dims height ns ds)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.walk

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.restore : ∀ {xs : Cryptix.CertiAkita.V7.Support.Rows.Pile},
  Cryptix.CertiAkita.V7.Support.Rows.Opened xs →
    ∀ (dims : Array Cryptix.CertiFRI.Dimensions) (indices : Array ℕ)
      (pruned : Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Query
        (Cryptix.CertiFRI.Exec.Stark.restorePathsM dims indices xs pruned)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.restore

/--
info: Cryptix.CertiAkita.V7.Support.Rows.verify : ∀ (P : Cryptix.CertiFRI.Compiled.MultiParams Cryptix.CertiFRI.P3.Fp5Model)
  (W M : ℕ) (coord : (j : ℕ) → Fin (P.numClaims j) → Fin M × Fin W)
  (pf :
    Cryptix.CertiFRI.Compiled.MultiProof Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64 P.batches P.queries)
  (msg : ℕ → Cryptix.CertiFRI.Compiled.Msg Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64 P.batches)
  (r : Cryptix.CertiFRI.PcsRbr.TensorChal Cryptix.CertiFRI.P3.Fp5Model W M) (β : ℕ → Cryptix.CertiFRI.P3.Fp5Model)
  (index : Fin P.queries → ℕ),
  (∀ (b : Fin P.batches) (i : Fin P.queries), Cryptix.CertiAkita.V7.Support.Rows.Plain (pf.inputRows b i).toList) →
    (∀ (xs : Array Cryptix.CertiFRI.P3.Fp5Model), Cryptix.CertiAkita.V7.Support.Rows.Base (P.encRow xs)) →
      Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Query
        (P.verifyWithTensor W M coord pf msg r β index)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.verify

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.shard : ∀ {nr ns w : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (sys : Cryptix.CertiAkita.V7.System5) (B : Cryptix.CertiFRI.Exec.Stark.Bounds)
  (π : Cryptix.CertiAkita.V7.Support.Rows.Shard) (m pm mid : Cryptix.CertiAkita.V7.Support.Rows.Raw)
  (pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt5)),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Good
    (Cryptix.CertiFRI.Exec.Stark.shardCompPinnedMultiSponge init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys B π m
      pm mid pins)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.shard

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.batch : ∀ {nr ns w : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (sys : Cryptix.CertiAkita.V7.System5) (B : Cryptix.CertiFRI.Exec.Stark.Bounds)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Good
    (Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys B true a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.batch

/--
info: @Cryptix.CertiAkita.V7.Support.Rows.short : ∀ {q : Cryptix.CertiAkita.V7.Support.Rows.LogicalKey},
  Cryptix.CertiAkita.V7.Support.Rows.Good q → Cryptix.CertiAkita.V7.Support.Short q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.short

/--
info: Cryptix.CertiAkita.V7.Support.Rows.includeKey_inj : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds), Function.Injective (Cryptix.CertiAkita.V7.Support.Rows.includeKey sys b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.includeKey_inj

/--
info: Cryptix.CertiAkita.V7.Support.Rows.in_domain : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64) {nr ns w : ℕ},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      ∀
        (f :
          (q :
              Cryptix.CertiFRI.Oracle.SpongeQuery
                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
                Cryptix.CertiFRI.P3.Digest64
                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
            Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
              Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model nr ns w q)
        (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
        Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              sys true f a =
            true →
          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
            Cryptix.CertiFRI.Qrom.CompInDomain (Cryptix.CertiAkita.V7.Support.Rows.narrow sys b)
              (Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b.toBounds true a)
              f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.in_domain

/--
info: Cryptix.CertiAkita.V7.Support.Rows.clean_support : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Support.Only (fun x => Cryptix.CertiAkita.V7.Support.Rows.Good ↑x)
    (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.clean_support

/--
info: Cryptix.CertiAkita.V7.Support.Rows.trace : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {F : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiAkita.V7.Sponge.Y sys}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b} {y : Cryptix.CertiAkita.V7.Sponge.Y sys},
  (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace F (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a) →
    Cryptix.CertiAkita.V7.Support.Rows.Good ↑x ∧ F x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.trace

/--
info: Cryptix.CertiAkita.V7.Support.Rows.leaf : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {F : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiAkita.V7.Sponge.Y sys}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b} {y : Cryptix.CertiAkita.V7.Sponge.Y sys}
  {r : Cryptix.CertiAkita.V7.Support.Rows.Row},
  (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace F (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a) →
    ↑x = Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.rows r) →
      Cryptix.CertiAkita.V7.Support.Rows.Base r ∧
        Cryptix.CertiAkita.V7.Merkle.rowBytes r =
          Cryptix.Merkle.Blake2b8Way.baseRowBytes (Array.map Cryptix.CertiAkita.V7.Merkle.project r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.leaf

/--
info: Cryptix.CertiAkita.V7.Support.Rows.logged : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {F : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiAkita.V7.Sponge.Y sys},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
        Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              sys true (Cryptix.CertiAkita.V7.Sponge.oracle sys b F) a =
            true →
          have c :=
            Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b.toBounds true a;
          ∃ l,
            c.Outcome [] (Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.V7.Sponge.oracle sys b F) c) l ∧
              ∀
                (q :
                  Cryptix.CertiFRI.Oracle.SpongeQuery
                    (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                      Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
                    Cryptix.CertiFRI.P3.Digest64
                    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64))
                (v :
                  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                    Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32
                    (sys.fri.numQueries + 1) 32 q),
                List.dlookup q l = some v →
                  Cryptix.CertiAkita.V7.Support.Rows.Good q ∧
                    Cryptix.CertiAkita.V7.Sponge.oracle sys b F q = v ∧
                      ∃ x,
                        Cryptix.CertiAkita.V7.Sponge.encode sys b q = some x ∧
                          (x, F x) ∈
                            Cryptix.CertiAkita.OracleReplay.trace F
                              (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.logged

/--
info: Cryptix.CertiAkita.V7.Support.Rows.checked_congr : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (a : Cryptix.CertiAkita.V7.Sponge.Attempt)
        {L R : Cryptix.CertiAkita.V7.Checked.Index sys b → Cryptix.CertiAkita.V7.Checked.D},
        (∀ (i : Cryptix.CertiAkita.V7.Support.Rows.Small sys b), L ↑i = R ↑i) →
          (Cryptix.CertiAkita.V7.Checked.Accepted sys b init a L ↔
            Cryptix.CertiAkita.V7.Checked.Accepted sys b init a R)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Rows.checked_congr

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.group

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.digest

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.openings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.openings

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.row_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.row_bytes

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.input

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.embedded

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.commit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.commit

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.leaves

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.ascend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.ascend

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.walk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.walk

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.restore

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.verify

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.shard

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.batch

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.short

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.includeKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.includeKey_inj

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.in_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.in_domain

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.clean_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.clean_support

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.trace

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.leaf

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.logged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.logged

/--
info: 'Cryptix.CertiAkita.V7.Support.Rows.checked_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Rows.checked_congr
