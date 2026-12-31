import CryptixProofs.CertiAkita.V7DuplexBatch

/-! Physical cursor, transcript comparison, and pinned batch transfer locks. -/

/--
info: def Cryptix.CertiAkita.V7Duplex.reads : {α : Type} →
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd α → Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ :=
fun {α} x x_1 =>
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd.brecOn (motive := fun x => Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ) x
    Cryptix.CertiAkita.V7Duplex.reads._f x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.reads

/--
info: def Cryptix.CertiAkita.V7Duplex.used : Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ :=
fun c => Cryptix.CertiAkita.V7Duplex.reads (Cryptix.CertiAkita.V7Sample.extension 64) c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.used

/--
info: def Cryptix.CertiAkita.V7Duplex.next : Cryptix.CertiAkita.V7Duplex.State → Cryptix.CertiWHIR.Hop3Air.V7BatchChState :=
fun c => (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt c).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.next

/--
info: def Cryptix.CertiAkita.V7Duplex.cursor : Cryptix.CertiAkita.V7Duplex.State → ℕ → ℕ :=
fun c x => Nat.brecOn x (Cryptix.CertiAkita.V7Duplex.cursor._f c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.cursor

/--
info: def Cryptix.CertiAkita.V7Duplex.field : Cryptix.CertiAkita.V7Duplex.State → Option Cryptix.CertiFRI.P3.Fp5Model :=
fun s =>
  if s.ok = true then
    Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel
      (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 s.inner).2
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.field

/--
info: def Cryptix.CertiAkita.V7Duplex.window : {n : ℕ} →
  Cryptix.CertiAkita.V7Duplex.State →
    Cryptix.CertiAkita.V7Sample.Blocks (40 * n) → Fin n → Cryptix.CertiAkita.V7Sample.Tape 320 :=
fun {n} c pool i j => Cryptix.CertiAkita.V7Sample.words pool ⟨Cryptix.CertiAkita.V7Duplex.cursor c ↑i + ↑j, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.window

/--
info: def Cryptix.CertiAkita.V7Duplex.answer : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.Answer slots :=
fun {slots} init f s => Cryptix.CertiFRI.Exec.Stark.uAnswerTensor (Cryptix.CertiFRI.Exec.Stark.spongeToFS init f) s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.answer

/--
info: def Cryptix.CertiAkita.V7Duplex.ideal : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiFRI.Challenger Cryptix.CertiAkita.V7Duplex.Typed Cryptix.CertiFRI.P3.Goldilocks
        Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 :=
fun {slots} init f =>
  Cryptix.CertiFRI.Exec.Stark.uChallengerTensor (Cryptix.CertiFRI.Exec.Stark.spongeToFS init f)
    Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.ideal

/--
info: def Cryptix.CertiAkita.V7Duplex.FieldBad : {slots : ℕ} →
  Cryptix.CertiAkita.V7Duplex.Answer slots → ℕ → ℕ → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} a off count c =>
  32 < off + count ∨
    c.ok = false ∨
      ∃ i < count,
        Cryptix.CertiAkita.V7Duplex.field (Cryptix.CertiAkita.V7Duplex.step c i) ≠
          some (Cryptix.CertiFRI.Stark.UTensorAns.fieldAt a (off + i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.FieldBad

/--
info: def Cryptix.CertiAkita.V7Duplex.projected : (slots : ℕ) →
  Cryptix.CertiAkita.V7Duplex.State → ℕ → Cryptix.CertiAkita.V7Duplex.Answer slots :=
fun slots c n =>
  (fun i => (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt (Cryptix.CertiAkita.V7Duplex.step c ↑i)).1.toModel,
    fun i =>
    Cryptix.CertiAkita.V7Sample.pad32
      (Cryptix.CertiAkita.V7Sample.wordAt (↑i) (Cryptix.CertiAkita.V7Duplex.step c n).inner))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.projected

/--
info: def Cryptix.CertiAkita.V7Duplex.BitBad : {slots : ℕ} →
  Cryptix.CertiAkita.V7Duplex.Answer slots → ℕ → ℕ → ℕ → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} a off b count c =>
  32 < b ∨
    slots < off + count ∨
      c.ok = false ∨
        ∃ i < count,
          (Cryptix.CertiAkita.V7Sample.wordAt i c.inner).toNat % 2 ^ b ≠
            Cryptix.CertiFRI.Stark.UTensorAns.bits a (off + i) b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.BitBad

/--
info: def Cryptix.CertiAkita.V7Duplex.PowBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      ℕ →
        Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} init f p w s c =>
  c.ok = false ∨
    32 < p ∨
      p ≠ 0 ∧
        have t := (Cryptix.CertiAkita.V7Duplex.ideal init f).observe s (Cryptix.CertiFRI.Observation.base w);
        slots ≤ t.nbits ∨
          (Cryptix.CertiAkita.V7Sample.wordAt 0 (c.inner.observeBase w)).toNat % 2 ^ p ≠
            Cryptix.CertiFRI.Stark.UTensorAns.bits (Cryptix.CertiAkita.V7Duplex.answer init f t) t.nbits p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.PowBad

/--
info: def Cryptix.CertiAkita.V7Duplex.QueryBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      ℕ →
        Cryptix.CertiFRI.P3.Goldilocks →
          ℕ → ℕ → Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} init f p w b n s c =>
  Cryptix.CertiAkita.V7Duplex.PowBad init f p w s c ∨
    have t := ((Cryptix.CertiAkita.V7Duplex.ideal init f).checkWitness s p w).2;
    Cryptix.CertiAkita.V7Duplex.BitBad (Cryptix.CertiAkita.V7Duplex.answer init f t) t.nbits b n
      (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness c p w).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.QueryBad

/--
info: def Cryptix.CertiAkita.V7Duplex.Fields : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      ℕ → Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} init f n s c =>
  Cryptix.CertiAkita.V7Duplex.FieldBad (Cryptix.CertiAkita.V7Duplex.answer init f s) s.nfields n c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.Fields

/--
info: def Cryptix.CertiAkita.V7Duplex.Draw : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} init f s c => Cryptix.CertiAkita.V7Duplex.Fields init f 1 s c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.Draw

/--
info: def Cryptix.CertiAkita.V7Duplex.ScheduleBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      ℕ → ℕ → Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} init f W M s c =>
  have cols := Cryptix.CertiFRI.Fri.tensorNumChallenges W;
  have openings := Cryptix.CertiFRI.Fri.tensorNumChallenges M;
  Cryptix.CertiAkita.V7Duplex.Fields init f cols s c ∨
    Cryptix.CertiAkita.V7Duplex.Fields init f openings
      (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7Duplex.ideal init f) cols s).2
      (Cryptix.CertiFRI.Fri.sampleExtMany Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger cols c).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.ScheduleBad

/--
info: def Cryptix.CertiAkita.V7Duplex.CommitBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      ℕ →
        Array Cryptix.CertiFRI.P3.Digest64 →
          Array Cryptix.CertiFRI.P3.Goldilocks →
            Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → ℕ → Prop :=
fun {slots} init f p roots witnesses s c x =>
  Nat.brecOn x (Cryptix.CertiAkita.V7Duplex.CommitBad._f init f p roots witnesses s c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.CommitBad

/--
info: def Cryptix.CertiAkita.V7Duplex.TailBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      {IP CP : Type} →
        Cryptix.CertiAkita.V7Duplex.Typed →
          Cryptix.CertiAkita.V7Duplex.State →
            Cryptix.CertiFRI.FriParams →
              Cryptix.CertiFRI.Fri.ClaimShape →
                List ℕ →
                  Cryptix.CertiFRI.FriProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
                      Cryptix.CertiFRI.P3.Digest64 IP CP →
                    Prop :=
fun {slots} init f {IP CP} s c params shape arities π =>
  have W := Cryptix.CertiFRI.Fri.maxWidth shape;
  have M := Cryptix.CertiFRI.Fri.maxOpeningsPerHeight params.logBlowup shape;
  have a := (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c W M).2;
  have b := (Cryptix.CertiFRI.Fri.TensorSchedule.sample (Cryptix.CertiAkita.V7Duplex.ideal init f) s W M).2;
  have pow := params.commitPowBits;
  have ds := π.commitPhaseCommits;
  have ws := π.commitPowWitnesses;
  have n := arities.length;
  have r := (Cryptix.CertiFRI.Fri.commitPhase Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger pow ds ws n a).2.2;
  have t := (Cryptix.CertiFRI.Fri.commitPhase (Cryptix.CertiAkita.V7Duplex.ideal init f) pow ds ws n b).2.2;
  have msg := Cryptix.CertiFRI.Fri.finalMessageMulti arities π.finalPoly;
  Cryptix.CertiAkita.V7Duplex.ScheduleBad init f W M s c ∨
    Cryptix.CertiAkita.V7Duplex.CommitBad init f pow ds ws b a n ∨
      Cryptix.CertiAkita.V7Duplex.QueryBad init f params.queryPowBits π.queryPowWitness
        (Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup shape) params.numQueries
        ((Cryptix.CertiAkita.V7Duplex.ideal init f).observeAll t msg)
        (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll r msg)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.TailBad

/--
info: def Cryptix.CertiAkita.V7Duplex.OpeningBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.Typed →
        Cryptix.CertiAkita.V7Duplex.State →
          Cryptix.CertiFRI.FriParams →
            Cryptix.CertiAkita.V7Duplex.Claims → Cryptix.CertiAkita.V7Duplex.Opening → Prop :=
fun {slots} init f s c params claims π =>
  have msg := List.map Cryptix.CertiFRI.Observation.ext (Cryptix.CertiFRI.Fri.claimValues claims).toList;
  have shape := Cryptix.CertiFRI.Fri.claimShape claims;
  Cryptix.CertiAkita.V7Duplex.TailBad init f ((Cryptix.CertiAkita.V7Duplex.ideal init f).observeAll s msg)
    (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll c msg) params shape
    (Cryptix.CertiFRI.Fri.scheduleOfShape params shape) π
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.OpeningBad

/--
info: def Cryptix.CertiAkita.V7Duplex.LookupBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.Typed → Cryptix.CertiAkita.V7Duplex.State → Prop :=
fun {slots} init f s c =>
  have a := Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt c;
  have b := (Cryptix.CertiAkita.V7Duplex.ideal init f).sampleExt s;
  Cryptix.CertiAkita.V7Duplex.Draw init f s c ∨
    Cryptix.CertiAkita.V7Duplex.Draw init f
      ((Cryptix.CertiAkita.V7Duplex.ideal init f).observe b.2 (Cryptix.CertiFRI.Observation.ext b.1))
      (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe a.2 (Cryptix.CertiFRI.Observation.ext a.1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.LookupBad

/--
info: def Cryptix.CertiAkita.V7Duplex.MainBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.Typed →
        Cryptix.CertiAkita.V7Duplex.State → Cryptix.CertiAkita.V7Duplex.Shard → Prop :=
fun {slots} init f s c π =>
  have a := Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll c (Cryptix.CertiFRI.Stark.secondMessage π);
  have b := (Cryptix.CertiAkita.V7Duplex.ideal init f).observeAll s (Cryptix.CertiFRI.Stark.secondMessage π);
  Cryptix.CertiAkita.V7Duplex.Draw init f b a ∨
    Cryptix.CertiAkita.V7Duplex.Draw init f
      ((Cryptix.CertiAkita.V7Duplex.ideal init f).observe ((Cryptix.CertiAkita.V7Duplex.ideal init f).sampleExt b).2
        (Cryptix.CertiFRI.Observation.digest π.quotientCommit))
      (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt a).2
        (Cryptix.CertiFRI.Observation.digest π.quotientCommit))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.MainBad

/--
info: def Cryptix.CertiAkita.V7Duplex.ShardBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.Typed →
        Cryptix.CertiAkita.V7Duplex.State →
          Cryptix.CertiAkita.V7Duplex.Sys →
            Cryptix.CertiAkita.V7Duplex.Shard →
              Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.V7Duplex.Pins → Prop :=
fun {slots} init f s c sys π z₀ pins =>
  have a := Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c π;
  have b := Cryptix.CertiFRI.Stark.mainChallenges (Cryptix.CertiAkita.V7Duplex.ideal init f) s π;
  Cryptix.CertiAkita.V7Duplex.MainBad init f s c π ∨
    Cryptix.CertiAkita.V7Duplex.OpeningBad init f b.state a.state sys.fri
      (Cryptix.CertiFRI.Stark.openingClaimsPinned sys π a.zeta z₀ pins) π.openingProof
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.ShardBad

/--
info: def Cryptix.CertiAkita.V7Duplex.entries : Cryptix.CertiAkita.V7Duplex.Attempt →
  List
    ((Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64 ×
        Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64)
          (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64)) ×
      ℕ) :=
fun a => (a.batch.preamble.headers.toList.zip a.batch.proofs.toList).zipIdx
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.entries

/--
info: def Cryptix.CertiAkita.V7Duplex.BatchBad : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Sponge slots →
      Cryptix.CertiAkita.V7Duplex.State →
        Cryptix.CertiAkita.V7Duplex.Sys → Cryptix.CertiAkita.V7Duplex.Attempt → Prop :=
fun {slots} init f c sys a =>
  have t := Cryptix.CertiAkita.V7Duplex.ideal init f;
  have s := Cryptix.CertiFRI.Exec.Stark.UStateTensor.init;
  have z₀ := (Cryptix.CertiAkita.V7Duplex.zDraw Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c sys a).1;
  have dev := Cryptix.CertiAkita.V7Duplex.shared Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c sys a;
  have host := Cryptix.CertiAkita.V7Duplex.shared t s sys a;
  Cryptix.CertiAkita.V7Duplex.Draw init f (Cryptix.CertiAkita.V7Duplex.zInput t s sys a)
      (Cryptix.CertiAkita.V7Duplex.zInput Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c sys a) ∨
    Cryptix.CertiAkita.V7Duplex.LookupBad init f (Cryptix.CertiAkita.V7Duplex.lookupInput t s sys a)
        (Cryptix.CertiAkita.V7Duplex.lookupInput Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c sys a) ∨
      ∃ z ∈ Cryptix.CertiAkita.V7Duplex.entries a,
        Cryptix.CertiAkita.V7Duplex.ShardBad init f (t.observe host.2.2 (Cryptix.CertiFRI.Stark.observeNat z.2))
          (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe dev.2.2 (Cryptix.CertiFRI.Stark.observeNat z.2)) sys
          z.1.2 z₀ (a.pinned.getD z.2 #[])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.BatchBad

/--
info: @[reducible] def Cryptix.CertiAkita.V7Duplex.Challenge : ℕ → Type :=
fun slots =>
  ℕ →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiFRI.P3.Digest64 × Cryptix.CertiAkita.V7Duplex.Answer slots
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.Challenge

/--
info: def Cryptix.CertiAkita.V7Duplex.oracle : {slots : ℕ} →
  Cryptix.CertiAkita.V7Duplex.Challenge slots → Cryptix.CertiAkita.V7Duplex.Sponge slots :=
fun {slots} challenge => Cryptix.CertiAkita.V7.Merkle.withMerkle challenge
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.oracle

/--
info: def Cryptix.CertiAkita.V7Duplex.start : Cryptix.CertiAkita.V7Duplex.Sys →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Hop3Air.V7BatchChState :=
fun sys vk => Cryptix.CertiWHIR.Hop3Air.v7BatchInit (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri) vk
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.start

/--
info: def Cryptix.CertiAkita.V7Duplex.Mismatch : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Challenge slots →
      Cryptix.CertiAkita.V7Duplex.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Prop :=
fun {slots} init challenge sys vk a =>
  Cryptix.CertiAkita.V7Duplex.BatchBad init (Cryptix.CertiAkita.V7Duplex.oracle challenge)
    (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Duplex.Mismatch

/--
info: @Cryptix.CertiAkita.V7Duplex.read_state : ∀ {α : Type} {n : ℕ} {w : Cryptix.CertiFRI.P3.HonestRunOracle.Rd α},
  Cryptix.CertiAkita.V7Sample.Within n w →
    ∀ {c c' : Cryptix.CertiFRI.P3.V7.V7Challenger} {x : α},
      Cryptix.CertiAkita.V7Sample.drive w c = some (c', x) →
        Cryptix.CertiAkita.V7Duplex.reads w c ≤ n ∧
          Cryptix.CertiAkita.V7Sample.after (Cryptix.CertiAkita.V7Duplex.reads w c) c = c'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.read_state

/--
info: Cryptix.CertiAkita.V7Duplex.used_bounds : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  5 ≤ Cryptix.CertiAkita.V7Duplex.used c ∧ Cryptix.CertiAkita.V7Duplex.used c ≤ 320
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.used_bounds

/--
info: Cryptix.CertiAkita.V7Duplex.used_state : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiAkita.V7Sample.after (Cryptix.CertiAkita.V7Duplex.used c) c =
    (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.used_state

/--
info: Cryptix.CertiAkita.V7Duplex.cursor_state : ∀ (c : Cryptix.CertiAkita.V7Duplex.State) (i : ℕ),
  (Cryptix.CertiAkita.V7Duplex.step c i).inner =
    Cryptix.CertiAkita.V7Sample.after (Cryptix.CertiAkita.V7Duplex.cursor c i) c.inner
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.cursor_state

/--
info: Cryptix.CertiAkita.V7Duplex.cursor_le : ∀ (c : Cryptix.CertiAkita.V7Duplex.State) (i : ℕ),
  Cryptix.CertiAkita.V7Duplex.cursor c i ≤ 320 * i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.cursor_le

/--
info: Cryptix.CertiAkita.V7Duplex.field_step : ∀ (s : Cryptix.CertiAkita.V7Duplex.State),
  Cryptix.CertiAkita.V7Duplex.field s =
    if (Cryptix.CertiAkita.V7Duplex.next s).ok = true then
      some (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt s).1.toModel
    else none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.field_step

/--
info: @Cryptix.CertiAkita.V7Duplex.cursor_strict : ∀ {c : Cryptix.CertiAkita.V7Duplex.State} {i : ℕ},
  (Cryptix.CertiAkita.V7Duplex.step c i).ok = true →
    Cryptix.CertiAkita.V7Duplex.cursor c i + 5 ≤ Cryptix.CertiAkita.V7Duplex.cursor c (i + 1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.cursor_strict

/--
info: @Cryptix.CertiAkita.V7Duplex.window_eq : ∀ {n : ℕ} {c : Cryptix.CertiAkita.V7Duplex.State},
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    ∀ (i : Fin n),
      Cryptix.CertiAkita.V7Duplex.window c (Cryptix.CertiAkita.V7Sample.physical (40 * n) c.inner) i =
        Cryptix.CertiAkita.V7Sample.stream 320 (Cryptix.CertiAkita.V7Duplex.step c ↑i).inner
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.window_eq

/--
info: @Cryptix.CertiAkita.V7Duplex.replay : ∀ {n : ℕ} {c : Cryptix.CertiAkita.V7Duplex.State},
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    ∀ (i : Fin n),
      Cryptix.CertiAkita.V7Duplex.field (Cryptix.CertiAkita.V7Duplex.step c ↑i) =
        if (Cryptix.CertiAkita.V7Duplex.step c ↑i).ok = true then
          Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel
            (Cryptix.CertiAkita.V7Sample.ext 64
              (Cryptix.CertiAkita.V7Duplex.window c (Cryptix.CertiAkita.V7Sample.physical (40 * n) c.inner) i))
        else none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.replay

/--
info: @Cryptix.CertiAkita.V7Duplex.typed_field : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed),
  ((Cryptix.CertiAkita.V7Duplex.ideal init f).sampleExt s).1.toModel =
    Cryptix.CertiFRI.Stark.UTensorAns.fieldAt (Cryptix.CertiAkita.V7Duplex.answer init f s) s.nfields
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.typed_field

/--
info: @Cryptix.CertiAkita.V7Duplex.typed_bits : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed) (bits : ℕ),
  (Cryptix.CertiAkita.V7Duplex.ideal init f).sampleBits s bits =
    (Cryptix.CertiFRI.Stark.UTensorAns.bits (Cryptix.CertiAkita.V7Duplex.answer init f s) s.nbits bits,
      Cryptix.CertiAkita.V7Duplex.moreBits s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.typed_bits

/--
info: @Cryptix.CertiAkita.V7Duplex.fields_iff : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (n : ℕ) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State),
  ¬Cryptix.CertiAkita.V7Duplex.FieldBad (Cryptix.CertiAkita.V7Duplex.answer init f s) s.nfields n c ↔
    s.nfields + n ≤ 32 ∧
      (Cryptix.CertiAkita.V7Duplex.step c n).ok = true ∧
        (Cryptix.CertiFRI.Fri.sampleExtMany Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger n c).1 =
          (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7Duplex.ideal init f) n s).1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.fields_iff

/--
info: Cryptix.CertiAkita.V7Duplex.projected_fields : ∀ (slots n : ℕ) (c : Cryptix.CertiAkita.V7Duplex.State),
  n ≤ 32 →
    (Cryptix.CertiAkita.V7Duplex.step c n).ok = true →
      ¬Cryptix.CertiAkita.V7Duplex.FieldBad (Cryptix.CertiAkita.V7Duplex.projected slots c n) 0 n c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.projected_fields

/--
info: Cryptix.CertiAkita.V7Duplex.projected_bits : ∀ (slots n : ℕ) (c : Cryptix.CertiAkita.V7Duplex.State) {i bits : ℕ},
  i < slots →
    bits ≤ 32 →
      Cryptix.CertiFRI.Stark.UTensorAns.bits (Cryptix.CertiAkita.V7Duplex.projected slots c n) i bits =
        (Cryptix.CertiAkita.V7Sample.wordAt (Cryptix.CertiAkita.V7Duplex.cursor c n + i) c.inner).toNat % 2 ^ bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.projected_bits

/--
info: @Cryptix.CertiAkita.V7Duplex.real_indices : ∀ {c : Cryptix.CertiAkita.V7Duplex.State},
  c.ok = true →
    ∀ {b : ℕ},
      b ≤ 32 →
        ∀ (n : ℕ),
          Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleIndices b n c =
            List.map (fun i => (Cryptix.CertiAkita.V7Sample.wordAt i c.inner).toNat % 2 ^ b) (List.range n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.real_indices

/--
info: @Cryptix.CertiAkita.V7Duplex.indices_iff : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (b n : ℕ) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State),
  ¬Cryptix.CertiAkita.V7Duplex.BitBad (Cryptix.CertiAkita.V7Duplex.answer init f s) s.nbits b n c ↔
    b ≤ 32 ∧
      s.nbits + n ≤ slots ∧
        c.ok = true ∧
          Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleIndices b n c =
            (Cryptix.CertiAkita.V7Duplex.ideal init f).sampleIndices b n s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.indices_iff

/--
info: @Cryptix.CertiAkita.V7Duplex.no_grind : ∀ {c : Cryptix.CertiAkita.V7Duplex.State},
  c.ok = true →
    ∀ (w : Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness c 0 w = (true, c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.no_grind

/--
info: @Cryptix.CertiAkita.V7Duplex.grind : ∀ {c : Cryptix.CertiAkita.V7Duplex.State},
  c.ok = true →
    ∀ {p : ℕ},
      p ≠ 0 →
        p ≤ 32 →
          ∀ (w : Cryptix.CertiFRI.P3.Goldilocks),
            Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness c p w =
              ((Cryptix.CertiAkita.V7Sample.wordAt 0 (c.inner.observeBase w)).toNat % 2 ^ p == 0,
                { inner := Cryptix.CertiAkita.V7Sample.after 1 (c.inner.observeBase w) })
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.grind

/--
info: @Cryptix.CertiAkita.V7Duplex.grind_indices : ∀ {c : Cryptix.CertiAkita.V7Duplex.State},
  c.ok = true →
    ∀ {p : ℕ},
      p ≠ 0 →
        p ≤ 32 →
          ∀ (w : Cryptix.CertiFRI.P3.Goldilocks) {b : ℕ},
            b ≤ 32 →
              ∀ (n : ℕ),
                Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleIndices b n
                    (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness c p w).2 =
                  List.map (fun i => (Cryptix.CertiAkita.V7Sample.wordAt (1 + i) (c.inner.observeBase w)).toNat % 2 ^ b)
                    (List.range n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.grind_indices

/--
info: @Cryptix.CertiAkita.V7Duplex.query : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (p : ℕ) (w : Cryptix.CertiFRI.P3.Goldilocks) (b n : ℕ)
  (s : Cryptix.CertiAkita.V7Duplex.Typed) (c : Cryptix.CertiAkita.V7Duplex.State),
  ¬Cryptix.CertiAkita.V7Duplex.QueryBad init f p w b n s c →
    (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness c p w).1 =
        ((Cryptix.CertiAkita.V7Duplex.ideal init f).checkWitness s p w).1 ∧
      Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleIndices b n
          (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness c p w).2 =
        (Cryptix.CertiAkita.V7Duplex.ideal init f).sampleIndices b n
          ((Cryptix.CertiAkita.V7Duplex.ideal init f).checkWitness s p w).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.query

/--
info: @Cryptix.CertiAkita.V7Duplex.schedule : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (W M : ℕ) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State),
  ¬Cryptix.CertiAkita.V7Duplex.ScheduleBad init f W M s c →
    (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c W M).1 =
        (Cryptix.CertiFRI.Fri.TensorSchedule.sample (Cryptix.CertiAkita.V7Duplex.ideal init f) s W M).1 ∧
      (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c W M).2.ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.schedule

/--
info: @Cryptix.CertiAkita.V7Duplex.commits : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (p : ℕ) (roots : Array Cryptix.CertiFRI.P3.Digest64)
  (witnesses : Array Cryptix.CertiFRI.P3.Goldilocks) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State) (n : ℕ),
  ¬Cryptix.CertiAkita.V7Duplex.CommitBad init f p roots witnesses s c n →
    have actual := Cryptix.CertiFRI.Fri.commitPhase Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger p roots witnesses n c;
    have typed := Cryptix.CertiFRI.Fri.commitPhase (Cryptix.CertiAkita.V7Duplex.ideal init f) p roots witnesses n s;
    actual.1 = typed.1 ∧ actual.2.1 = typed.2.1 ∧ actual.2.2.ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.commits

/--
info: @Cryptix.CertiAkita.V7Duplex.tail : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) {IP CP : Type} (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State) (params : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) (arities : List ℕ)
  (π :
    Cryptix.CertiFRI.FriProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64 IP CP),
  ¬Cryptix.CertiAkita.V7Duplex.TailBad init f s c params shape arities π →
    Cryptix.CertiFRI.Fri.transcriptTailTensorMulti Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c params shape arities
        π =
      Cryptix.CertiFRI.Fri.transcriptTailTensorMulti (Cryptix.CertiAkita.V7Duplex.ideal init f) s params shape arities π
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.tail

/--
info: @Cryptix.CertiAkita.V7Duplex.opening : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State) (params : Cryptix.CertiFRI.FriParams)
  (claims : Cryptix.CertiAkita.V7Duplex.Claims) (π : Cryptix.CertiAkita.V7Duplex.Opening),
  ¬Cryptix.CertiAkita.V7Duplex.OpeningBad init f s c params claims π →
    Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c params claims π =
      Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs (Cryptix.CertiAkita.V7Duplex.ideal init f) s params claims π
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.opening

/--
info: @Cryptix.CertiAkita.V7Duplex.lookup : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State),
  ¬Cryptix.CertiAkita.V7Duplex.LookupBad init f s c →
    (Cryptix.CertiFRI.Stark.lookupChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c).1 =
        (Cryptix.CertiFRI.Stark.lookupChallenges (Cryptix.CertiAkita.V7Duplex.ideal init f) s).1 ∧
      (Cryptix.CertiFRI.Stark.lookupChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c).2.1 =
        (Cryptix.CertiFRI.Stark.lookupChallenges (Cryptix.CertiAkita.V7Duplex.ideal init f) s).2.1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.lookup

/--
info: @Cryptix.CertiAkita.V7Duplex.main : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Cryptix.CertiAkita.V7Duplex.MainBad init f s c π →
    (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c π).alpha =
        (Cryptix.CertiFRI.Stark.mainChallenges (Cryptix.CertiAkita.V7Duplex.ideal init f) s π).alpha ∧
      (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c π).zeta =
        (Cryptix.CertiFRI.Stark.mainChallenges (Cryptix.CertiAkita.V7Duplex.ideal init f) s π).zeta
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.main

/--
info: @Cryptix.CertiAkita.V7Duplex.after_lookup : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State) (sys : Cryptix.CertiAkita.V7Duplex.Sys)
  (π : Cryptix.CertiAkita.V7Duplex.Shard) (β γ acc z₀ : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (pins : Cryptix.CertiAkita.V7Duplex.Pins),
  ¬Cryptix.CertiAkita.V7Duplex.ShardBad init f s c sys π z₀ pins →
    Cryptix.CertiFRI.Stark.checkAfterChallengesPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger sys π c β γ acc z₀ pins =
      Cryptix.CertiFRI.Stark.checkAfterChallengesPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs (Cryptix.CertiAkita.V7Duplex.ideal init f) sys π s β γ acc z₀ pins
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.after_lookup

/--
info: @Cryptix.CertiAkita.V7Duplex.shard : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (s : Cryptix.CertiAkita.V7Duplex.Typed)
  (c : Cryptix.CertiAkita.V7Duplex.State) (sys : Cryptix.CertiAkita.V7Duplex.Sys)
  (π : Cryptix.CertiAkita.V7Duplex.Shard) (β γ z₀ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ)
  (header : Cryptix.CertiAkita.V7Duplex.Header) (pins : Cryptix.CertiAkita.V7Duplex.Pins),
  ¬Cryptix.CertiAkita.V7Duplex.ShardBad init f
        ((Cryptix.CertiAkita.V7Duplex.ideal init f).observe s (Cryptix.CertiFRI.Stark.observeNat i))
        (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe c (Cryptix.CertiFRI.Stark.observeNat i)) sys π z₀ pins →
    Cryptix.CertiFRI.Stark.shardOkPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger sys c β γ z₀ i header pins π =
      Cryptix.CertiFRI.Stark.shardOkPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs (Cryptix.CertiAkita.V7Duplex.ideal init f) sys s β γ z₀ i header pins π
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.shard

/--
info: @Cryptix.CertiAkita.V7Duplex.batch : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Cryptix.CertiAkita.V7Duplex.Sponge slots) (c : Cryptix.CertiAkita.V7Duplex.State)
  (sys : Cryptix.CertiAkita.V7Duplex.Sys) (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Cryptix.CertiAkita.V7Duplex.BatchBad init f c sys a →
    Cryptix.CertiFRI.Stark.verifyBatchPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c sys a =
      Cryptix.CertiFRI.Stark.verifyBatchPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs (Cryptix.CertiAkita.V7Duplex.ideal init f)
        Cryptix.CertiFRI.Exec.Stark.UStateTensor.init sys a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.batch

/--
info: @Cryptix.CertiAkita.V7Duplex.batch_withMerkle : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (challenge : Cryptix.CertiAkita.V7Duplex.Challenge slots) (sys : Cryptix.CertiAkita.V7Duplex.Sys)
  (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Cryptix.CertiAkita.V7Duplex.Mismatch init challenge sys vk a →
    Cryptix.CertiFRI.Stark.verifyBatchPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
        (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a =
      Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
        true (Cryptix.CertiAkita.V7Duplex.oracle challenge) a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.batch_withMerkle

/--
info: @Cryptix.CertiAkita.V7Duplex.core_or_bad : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64)
  (challenge : Cryptix.CertiAkita.V7Duplex.Challenge slots) (sys : Cryptix.CertiAkita.V7Duplex.Sys)
  (vk claim : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys vk claim a = true →
    Cryptix.CertiAkita.V7Duplex.Mismatch init challenge sys vk a ∨
      Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
          true (Cryptix.CertiAkita.V7Duplex.oracle challenge) a =
        true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Duplex.core_or_bad

/--
info: 'Cryptix.CertiAkita.V7Duplex.read_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.read_state

/--
info: 'Cryptix.CertiAkita.V7Duplex.used_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.used_bounds

/--
info: 'Cryptix.CertiAkita.V7Duplex.used_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.used_state

/--
info: 'Cryptix.CertiAkita.V7Duplex.cursor_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.cursor_state

/--
info: 'Cryptix.CertiAkita.V7Duplex.cursor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.cursor_le

/--
info: 'Cryptix.CertiAkita.V7Duplex.field_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.field_step

/--
info: 'Cryptix.CertiAkita.V7Duplex.cursor_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.cursor_strict

/--
info: 'Cryptix.CertiAkita.V7Duplex.window_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.window_eq

/--
info: 'Cryptix.CertiAkita.V7Duplex.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.replay

/--
info: 'Cryptix.CertiAkita.V7Duplex.typed_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.typed_field

/--
info: 'Cryptix.CertiAkita.V7Duplex.typed_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.typed_bits

/--
info: 'Cryptix.CertiAkita.V7Duplex.fields_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.fields_iff

/--
info: 'Cryptix.CertiAkita.V7Duplex.projected_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.projected_fields

/--
info: 'Cryptix.CertiAkita.V7Duplex.projected_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.projected_bits

/--
info: 'Cryptix.CertiAkita.V7Duplex.real_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.real_indices

/--
info: 'Cryptix.CertiAkita.V7Duplex.indices_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.indices_iff

/--
info: 'Cryptix.CertiAkita.V7Duplex.no_grind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.no_grind

/--
info: 'Cryptix.CertiAkita.V7Duplex.grind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.grind

/--
info: 'Cryptix.CertiAkita.V7Duplex.grind_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.grind_indices

/--
info: 'Cryptix.CertiAkita.V7Duplex.query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.query

/--
info: 'Cryptix.CertiAkita.V7Duplex.schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.schedule

/--
info: 'Cryptix.CertiAkita.V7Duplex.commits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.commits

/--
info: 'Cryptix.CertiAkita.V7Duplex.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.tail

/--
info: 'Cryptix.CertiAkita.V7Duplex.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.opening

/--
info: 'Cryptix.CertiAkita.V7Duplex.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.lookup

/--
info: 'Cryptix.CertiAkita.V7Duplex.main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.main

/--
info: 'Cryptix.CertiAkita.V7Duplex.after_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.after_lookup

/--
info: 'Cryptix.CertiAkita.V7Duplex.shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.shard

/--
info: 'Cryptix.CertiAkita.V7Duplex.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.batch

/--
info: 'Cryptix.CertiAkita.V7Duplex.batch_withMerkle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.batch_withMerkle

/--
info: 'Cryptix.CertiAkita.V7Duplex.core_or_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Duplex.core_or_bad
