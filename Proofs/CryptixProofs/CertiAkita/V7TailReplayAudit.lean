import CryptixProofs.CertiAkita.V7TailPrice

/-! Locks for the actual opening frame and recorded terminal stream. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Tail.last : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 × Bool × Cryptix.CertiAkita.V7.Physical.State :=
fun f =>
  have ch := Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H);
  have t := ch.observeAll f.state (List.map Cryptix.CertiFRI.Observation.ext f.values.toList);
  have sched :=
    Cryptix.CertiFRI.Fri.TensorSchedule.sample ch t (Cryptix.CertiFRI.Fri.maxWidth f.shape)
      (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape);
  have proof := f.π.openingProof;
  Cryptix.CertiFRI.Fri.commitPhase ch f.params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
    f.arities.length sched.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.last

/--
info: def Cryptix.CertiAkita.V7.Tail.height : Cryptix.CertiAkita.V7.PcsStep.Frame → ℕ :=
fun f => Cryptix.CertiFRI.Fri.logMaxHeight f.params.logBlowup f.shape
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.height

/--
info: def Cryptix.CertiAkita.V7.Tail.tail : Cryptix.CertiAkita.V7.PcsStep.Frame → ℕ → Bool × List ℕ :=
fun f n =>
  Cryptix.CertiAkita.V7.Tail.Words.result (Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H)
    (Cryptix.CertiAkita.V7.Tail.last f).2.2 f.arities f.π.openingProof.finalPoly f.π.openingProof.queryPowWitness
    (Cryptix.CertiAkita.V7.Tail.height f) n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.tail

/--
info: def Cryptix.CertiAkita.V7.Tail.blocks : Cryptix.CertiAkita.V7.PcsStep.Frame → Cryptix.CertiAkita.Qrom.Chain.Row 23 :=
fun f =>
  Cryptix.CertiAkita.V7.Tail.Words.actualRow (Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H)
    (Cryptix.CertiAkita.V7.Tail.last f).2.2 f.arities f.π.openingProof.finalPoly f.π.openingProof.queryPowWitness
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.blocks

/--
info: def Cryptix.CertiAkita.V7.Tail.event : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7.WireHash.Table →
        Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
          {W : Type} →
            (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
              sys.fri.numQueries = 187 → W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra vk outside policy {W} read count w T =>
  ∃ a π,
    read w = some a ∧
      a.batch.proofs[0]? = some π ∧
        let f :=
          Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
            (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T) 0 π;
        have com := Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T;
        ∃ (ok : f.Shape),
          f.Restored ok ∧
            have test :=
              Cryptix.CertiAkita.V7.TailSet.miss (f.actual ok) com (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta
                (Cryptix.CertiAkita.V7.Tail.event._proof_1 sys count);
            test (Cryptix.CertiAkita.V7.Tail.blocks f) ∧
              Cryptix.CertiFRI.Oracle.FractionLE test Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.event

/--
info: def Cryptix.CertiAkita.V7.Tail.take : Cryptix.CertiAkita.Qrom.Chain.Row 40 → Cryptix.CertiAkita.Qrom.Chain.Row 23 :=
fun v => v ∘ Fin.castLE Cryptix.CertiAkita.V7.Tail.take._proof_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.take

/--
info: def Cryptix.CertiAkita.V7.Tail.checked : (Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop) →
  Cryptix.CertiAkita.Qrom.Chain.Row 40 → Prop :=
fun test v =>
  Cryptix.CertiFRI.Oracle.FractionLE test Cryptix.CertiAkita.V7.allowance ∧ test (Cryptix.CertiAkita.V7.Tail.take v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.checked

/--
info: structure Cryptix.CertiAkita.V7.Tail.History (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ) (r : UInt64) (n : ℕ)
  (W : Type) : Type
number of parameters: 5
fields:
  Cryptix.CertiAkita.V7.Tail.History.steps : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
      W → Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)
  Cryptix.CertiAkita.V7.Tail.History.decode : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
      List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) → Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop
  Cryptix.CertiAkita.V7.Tail.History.copied : ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (w : W),
      Cryptix.CertiAkita.Qrom.Chain.copied (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra) (self.steps G w)
  Cryptix.CertiAkita.V7.Tail.History.size : ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (w : W),
      List.length (self.steps G w) = n
constructor:
  Cryptix.CertiAkita.V7.Tail.History.mk {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ} {r : UInt64} {n : ℕ}
    {W : Type}
    (steps :
      Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
        W → Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra))
    (decode :
      Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
        List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) → Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop)
    (copied :
      ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (w : W),
        Cryptix.CertiAkita.Qrom.Chain.copied (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra) (steps G w))
    (size : ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (w : W), List.length (steps G w) = n) :
    Cryptix.CertiAkita.V7.Tail.History sys extra r n W
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.History

/--
info: def Cryptix.CertiAkita.V7.Tail.History.log : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {r : UInt64} →
      {n : ℕ} →
        {W : Type} →
          Cryptix.CertiAkita.V7.Tail.History sys extra r n W →
            Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
              Cryptix.CertiAkita.V7.PrefixChain.Active sys extra →
                W → List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) × Cryptix.CertiBlake2b.Digest64 :=
fun {sys} {extra} {r} {n} {W} D G F w =>
  Cryptix.CertiAkita.Qrom.Chain.book F (D.steps G w) [] (G (Cryptix.CertiAkita.V7.PrefixChain.seed sys extra r))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.History.log

/--
info: def Cryptix.CertiAkita.V7.Tail.History.mark : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {r : UInt64} →
      {n : ℕ} →
        {W : Type} →
          Cryptix.CertiAkita.V7.Tail.History sys extra r n W →
            Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
              Cryptix.CertiAkita.V7.PrefixChain.Active sys extra → W → Prop :=
fun {sys} {extra} {r} {n} {W} D G F w =>
  have p := D.log G F w;
  Cryptix.CertiAkita.V7.Tail.checked (D.decode G p.1) fun i => F (Sum.inr (((), p.2), i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.History.mark

/--
info: def Cryptix.CertiAkita.V7.Tail.address : Cryptix.CertiAkita.V7.PcsStep.Frame →
  UInt64 × Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun f =>
  have s := (Cryptix.CertiAkita.V7.Tail.last f).2.2;
  have k :=
    Cryptix.CertiAkita.V7.Tail.Words.key s f.arities f.π.openingProof.finalPoly f.π.openingProof.queryPowWitness;
  (s.inner.round + 1, Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.address

/--
info: def Cryptix.CertiAkita.V7.Tail.History.matches : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra n : ℕ} →
    {r : UInt64} →
      {W : Type} →
        Cryptix.CertiAkita.V7.Tail.History sys extra r n W →
          Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
            Cryptix.CertiAkita.V7.PrefixChain.Active sys extra →
              W →
                (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
                  Cryptix.CertiAkita.V7.DrawPins.Rows → f.Shape → f.params.numQueries ≤ 187 → Prop :=
fun {sys} {extra n} {r} {W} D G F w f com ok q =>
  have p := D.log G F w;
  Cryptix.CertiAkita.V7.Tail.address f = (r, Cryptix.CertiBlake2b.P3Bridge.toP3Digest p.2) ∧
    D.decode G p.1 =
      Cryptix.CertiAkita.V7.TailSet.miss (f.actual ok) com (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.History.matches

/--
info: def Cryptix.CertiAkita.V7.Tail.History.covers : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra n : ℕ} →
    {r : UInt64} →
      {W : Type} →
        Cryptix.CertiAkita.V7.Tail.History sys extra r n W →
          Cryptix.CertiFRI.P3.Digest64 →
            Cryptix.CertiAkita.V7.WireHash.Table →
              Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
                (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                  sys.fri.numQueries = 187 →
                    Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r →
                      Cryptix.CertiAkita.V7.PrefixChain.Active sys extra → W → Prop :=
fun {sys} {extra n} {r} {W} D vk outside policy read count G F w =>
  have T := Cryptix.CertiAkita.V7.PrefixChain.world sys extra r G F;
  ∀ (a : Cryptix.CertiAkita.V7.Sponge.Attempt) (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
    read w = some a →
      a.batch.proofs[0]? = some π →
        let f :=
          Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
            (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T) 0 π;
        ∀ (ok : f.Shape),
          f.Restored ok →
            D.matches G F w f (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T) ok
              (Cryptix.CertiAkita.V7.Tail.History.covers._proof_1 count)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Tail.History.covers

/--
info: Cryptix.CertiAkita.V7.Tail.actual : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.params.queryPowBits = 28 →
    f.draws.powOk =
        ((Cryptix.CertiAkita.V7.Tail.last f).2.1 && (Cryptix.CertiAkita.V7.Tail.tail f f.params.numQueries).1) ∧
      f.draws.indices = (Cryptix.CertiAkita.V7.Tail.tail f f.params.numQueries).2.toArray
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.actual

/--
info: Cryptix.CertiAkita.V7.Tail.live_at : ∀ (sys : Cryptix.CertiAkita.V7.System5) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) (H : Cryptix.CertiAkita.V7.WireHash.Table) (i : ℕ)
  (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
  ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.WireHash.transcriptPart H) →
    (Cryptix.CertiAkita.V7.Tail.last (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H i π)).2.2.ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.live_at

/--
info: Cryptix.CertiAkita.V7.Tail.sample : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Shape →
    (Cryptix.CertiAkita.V7.Tail.last f).2.2.ok = true →
      have x :=
        Cryptix.CertiAkita.V7.Tail.projection (Cryptix.CertiAkita.V7.Tail.height f)
          (Cryptix.CertiAkita.V7.Tail.blocks f);
      Cryptix.CertiAkita.V7.Tail.tail f 187 = (↑x.1 == 0, List.ofFn fun j => ↑(x.2 j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.sample

/--
info: @Cryptix.CertiAkita.V7.Tail.grind : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    f.params.queryPowBits = 28 →
      f.params.numQueries = 187 →
        (Cryptix.CertiAkita.V7.Tail.last f).2.2.ok = true →
          ↑(Cryptix.CertiAkita.V7.Tail.projection (Cryptix.CertiAkita.V7.Tail.height f)
                  (Cryptix.CertiAkita.V7.Tail.blocks f)).1 =
            0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.grind

/--
info: @Cryptix.CertiAkita.V7.Tail.observed : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame},
  f.params.queryPowBits = 28 →
    ∀ (count : f.params.numQueries = 187),
      (Cryptix.CertiAkita.V7.Tail.last f).2.2.ok = true →
        f.Shape →
          ∀ (i : Fin f.params.numQueries),
            f.index i =
              ↑((Cryptix.CertiAkita.V7.Tail.projection (Cryptix.CertiAkita.V7.Tail.height f)
                      (Cryptix.CertiAkita.V7.Tail.blocks f)).2
                  (Fin.cast count i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.observed

/--
info: @Cryptix.CertiAkita.V7.Tail.query_iff : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    f.params.queryPowBits = 28 →
      ∀ (count : f.params.numQueries = 187),
        (Cryptix.CertiAkita.V7.Tail.last f).2.2.ok = true →
          ∀ (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ),
            (f.actual ok).QueryMiss com θ ↔
              Cryptix.CertiAkita.V7.TailSet.miss (f.actual ok) com θ (Eq.le count) (Cryptix.CertiAkita.V7.Tail.blocks f)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.query_iff

/--
info: Cryptix.CertiAkita.V7.Tail.replace : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ)
  (pf :
    Cryptix.CertiFRI.Compiled.MultiProof Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64 u.P.batches
      u.P.queries)
  (idx : Fin u.P.queries → ℕ) (q : u.P.queries ≤ 187),
  Cryptix.CertiAkita.V7.TailSet.miss
      { P := u.P, W := u.W, M := u.M, coord := u.coord, pf := pf, msg := u.msg, r := u.r, β := u.β, idx := idx } com θ
      q =
    Cryptix.CertiAkita.V7.TailSet.miss u com θ q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.replace

/--
info: Cryptix.CertiAkita.V7.Tail.terminal : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    ∀ (count : sys.fri.numQueries = 187) (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
      Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.queries w
          T →
        Cryptix.CertiAkita.V7.Tail.event sys extra vk outside policy read count w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.terminal

/--
info: Cryptix.CertiAkita.V7.Tail.probability : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W],
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    ∀ (count : sys.fri.numQueries = 187)
      (M :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
          Cryptix.CertiAkita.V7.WireHash.Reply W)
      (Q : ℕ),
      Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
          (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read
            Cryptix.CertiAkita.V7.PcsPart.Site.queries) ≤
        Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
          (Cryptix.CertiAkita.V7.Tail.event sys extra vk outside policy read count)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.probability

/--
info: Cryptix.CertiAkita.V7.Tail.small : ∀ (test : Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.Tail.checked test) Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.small

/--
info: @Cryptix.CertiAkita.V7.Tail.History.estimate : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ} {r : UInt64} {n : ℕ}
  {W : Type} (D : Cryptix.CertiAkita.V7.Tail.History sys extra r n W) [inst : Fintype W]
  (P : W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop),
  (∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra)
      (w : W), P w (Cryptix.CertiAkita.V7.PrefixChain.world sys extra r G F) → D.mark G F w) →
    ∀
      (A :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
          Cryptix.CertiAkita.V7.WireHash.Reply W)
      (Q : ℕ),
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q P ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q (n + 1) Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.History.estimate

/--
info: @Cryptix.CertiAkita.V7.Tail.counter : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ} {r : UInt64}
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r)
  (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra) (d : Cryptix.CertiAkita.V7.WireHash.Reply),
  Cryptix.CertiAkita.V7.Tail.Words.row (Cryptix.CertiAkita.V7.PrefixChain.transcript sys extra r outside G F) r
      (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d) =
    Cryptix.CertiAkita.V7.Tail.take fun i => F (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.counter

/--
info: @Cryptix.CertiAkita.V7.Tail.History.record : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra n : ℕ} {r : UInt64}
  {W : Type} (D : Cryptix.CertiAkita.V7.Tail.History sys extra r n W) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (count : sys.fri.numQueries = 187)
  (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra)
  (w : W),
  D.covers vk outside policy read count G F w →
    Cryptix.CertiAkita.V7.Tail.event sys extra vk outside policy read count w
        (Cryptix.CertiAkita.V7.PrefixChain.world sys extra r G F) →
      D.mark G F w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.History.record

/--
info: @Cryptix.CertiAkita.V7.Tail.History.queries : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra n : ℕ} {r : UInt64}
  {W : Type} (D : Cryptix.CertiAkita.V7.Tail.History sys extra r n W) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
  (count : sys.fri.numQueries = 187) [inst : Fintype W],
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    (∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r) (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra)
        (w : W),
        Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.queries
            w (Cryptix.CertiAkita.V7.PrefixChain.world sys extra r G F) →
          D.covers vk outside policy read count G F w) →
      ∀
        (M :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read
              Cryptix.CertiAkita.V7.PcsPart.Site.queries) ≤
          Cryptix.CertiAkita.Qrom.Chain.price Q (n + 1) Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.History.queries

/--
info: @Cryptix.CertiAkita.V7.Tail.price : ∀ {Q n N : ℕ},
  n + 1 ≤ 100 →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 →
        Cryptix.CertiAkita.Qrom.Chain.price Q (n + 1) Cryptix.CertiAkita.V7.allowance ≤
          49 / 256 * Cryptix.CertiAkita.V7.WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.price

/--
info: @Cryptix.CertiAkita.V7.Tail.limit : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra n : ℕ} {r : UInt64}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret}
  (count : sys.fri.numQueries = 187) {Q N : ℕ},
  n + 1 ≤ 100 →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 →
        Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
          (∀ (U : Type) [Fintype U] (read : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
              ∃ D,
                ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra r)
                  (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra) (w : U),
                  Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read
                      Cryptix.CertiAkita.V7.PcsPart.Site.queries w
                      (Cryptix.CertiAkita.V7.PrefixChain.world sys extra r G F) →
                    D.covers vk outside policy read count G F w) →
            Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk outside policy Q
              Cryptix.CertiAkita.V7.PcsPart.Site.queries (49 / 256 * Cryptix.CertiAkita.V7.WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Tail.limit

/--
info: 'Cryptix.CertiAkita.V7.Tail.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.actual

/--
info: 'Cryptix.CertiAkita.V7.Tail.live_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.live_at

/--
info: 'Cryptix.CertiAkita.V7.Tail.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.sample

/--
info: 'Cryptix.CertiAkita.V7.Tail.grind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.grind

/--
info: 'Cryptix.CertiAkita.V7.Tail.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.observed

/--
info: 'Cryptix.CertiAkita.V7.Tail.query_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.query_iff

/--
info: 'Cryptix.CertiAkita.V7.Tail.replace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.replace

/--
info: 'Cryptix.CertiAkita.V7.Tail.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.terminal

/--
info: 'Cryptix.CertiAkita.V7.Tail.probability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.probability

/--
info: 'Cryptix.CertiAkita.V7.Tail.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.small

/--
info: 'Cryptix.CertiAkita.V7.Tail.History.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.History.estimate

/--
info: 'Cryptix.CertiAkita.V7.Tail.counter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.counter

/--
info: 'Cryptix.CertiAkita.V7.Tail.History.record' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.History.record

/--
info: 'Cryptix.CertiAkita.V7.Tail.History.queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.History.queries

/--
info: 'Cryptix.CertiAkita.V7.Tail.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.price

/--
info: 'Cryptix.CertiAkita.V7.Tail.limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Tail.limit
