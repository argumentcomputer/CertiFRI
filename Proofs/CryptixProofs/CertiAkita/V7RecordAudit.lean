import CryptixProofs.CertiAkita.V7RecordSum

/-! Discharge every fold and combine all physical prices. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.foldTest : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.PrefixPrice.Interpret → Cryptix.CertiAkita.Qrom.Chain.Row 40 → Prop :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u policy r =>
  ∃ x,
    Cryptix.CertiAkita.V7.PrefixChain.field r = some x ∧
      Cryptix.CertiAkita.V7.FoldLaw.event (Cryptix.CertiAkita.V7.Profile.schedule sys)
        (u.f.actual (Cryptix.CertiAkita.V7.Recovery.Witness.shape u)) (u.com policy) (↑k) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.foldTest

/--
info: def Cryptix.CertiAkita.V7.Recovery.foldBranch : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                Fin 32 → W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} read i w T =>
  ∃ a hdr π,
    read w = some a ∧
      Cryptix.CertiAkita.V7.PrefixPrice.accepted sys extra b vk outside a T ∧
        a.batch.preamble.headers[0]? = some hdr ∧
          a.batch.proofs[0]? = some π ∧
            have f :=
              Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
                (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T) 0 π;
            ∃ (ok : f.Shape),
              ↑i < f.arities.length ∧
                Cryptix.CertiAkita.V7.FoldLaw.event (Cryptix.CertiAkita.V7.Profile.schedule sys) (f.actual ok)
                  (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T) (↑i) ((f.actual ok).β ↑i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.foldBranch

/--
info: def Cryptix.CertiAkita.V7.Recovery.foldProgram : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            (k : Fin 33) →
              Cryptix.CertiAkita.V7.Recovery.Program sys extra (7 + ↑k) 40
                (Cryptix.CertiAkita.V7.PrefixChain.embed sys extra (Cryptix.CertiAkita.V7.Recovery.target k)) :=
fun sys extra b vk outside policy k =>
  { start := Cryptix.CertiAkita.V7.PrefixChain.seed sys extra (Cryptix.CertiAkita.V7.Recovery.target k),
    path := fun G x => Cryptix.CertiAkita.V7.Recovery.foldSteps sys extra vk outside k G x.1 x.2.2,
    copied := Cryptix.CertiAkita.V7.Recovery.foldProgram._proof_1 sys extra vk outside k,
    size := Cryptix.CertiAkita.V7.Recovery.foldProgram._proof_2 sys extra vk outside k,
    mark := fun G ms r => ∃ u, (↑k < u.f.arities.length ∧ u.foldLog = ms) ∧ u.foldTest policy r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.foldProgram

/--
info: def Cryptix.CertiAkita.V7.Recovery.rowFault : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} read w T =>
  Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.input w T ∨
    Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.fri w T
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.rowFault

/--
info: def Cryptix.CertiAkita.V7.Recovery.challenge : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} read w T =>
  (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.tensor w T ∨
      Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.fold w
        T) ∨
    Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.queries w T
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.challenge

/--
info: def Cryptix.CertiAkita.V7.Recovery.rowScore : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                [inst : Fintype W] →
                  ℕ →
                    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
                        Cryptix.CertiAkita.V7.WireHash.Reply W →
                      Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → ℝ :=
fun sys extra b vk outside policy {W} read [Fintype W] Q A h =>
  Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.V7.WireHash.pureInner sys extra Q A h)
    Cryptix.CertiAkita.Qrom.xor Q
    (Cryptix.CertiAkita.V7.Recovery.rowFault sys extra b vk outside policy
      (read ∘ Cryptix.CertiAkita.Qrom.Local.output))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.rowScore

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.fold_rate : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  ↑k < u.f.arities.length →
    Cryptix.CertiFRI.Oracle.FractionLE (u.foldTest policy)
      (Cryptix.CertiAkita.V7.RecoverPrice.foldRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.fold_rate

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.fold_unique : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
  (v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  ↑k < u.f.arities.length → u.foldLog = v.foldLog → u.foldTest policy = v.foldTest policy
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.fold_unique

/--
info: Cryptix.CertiAkita.V7.Recovery.fold_rare : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) (k : Fin 33)
  (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k))
  (ms : List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)),
  Cryptix.CertiFRI.Oracle.FractionLE
    ((Cryptix.CertiAkita.V7.Recovery.foldProgram sys extra b vk outside policy k).mark G ms)
    (Cryptix.CertiAkita.V7.RecoverPrice.foldRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.fold_rare

/--
info: Cryptix.CertiAkita.V7.Recovery.fold_branch : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ (i : Fin 32) [inst : Fintype W]
      (M :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
          Cryptix.CertiAkita.V7.WireHash.Reply W)
      (Q : ℕ),
      Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
          (Cryptix.CertiAkita.V7.Recovery.foldBranch sys extra b vk outside policy read i) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q (7 + ↑i + 1)
          (Cryptix.CertiAkita.V7.RecoverPrice.foldRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.fold_branch

/--
info: Cryptix.CertiAkita.V7.Recovery.fold_cover : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
      Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.fold w
          T →
        ∃ i, Cryptix.CertiAkita.V7.Recovery.foldBranch sys extra b vk outside policy read i w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.fold_cover

/--
info: Cryptix.CertiAkita.V7.Recovery.folds : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ {Q N : ℕ},
      Q + 101 ≤ N →
        N ≤ 2 ^ 64 →
          Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk outside policy Q Cryptix.CertiAkita.V7.PcsPart.Site.fold
            (83 / 256 * Cryptix.CertiAkita.V7.WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.folds

/--
info: Cryptix.CertiAkita.V7.Recovery.cases : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
      Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy read w T →
        Cryptix.CertiAkita.V7.Recovery.rowFault sys extra b vk outside policy read w T ∨
          Cryptix.CertiAkita.V7.Recovery.challenge sys extra b vk outside policy read w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.cases

/--
info: Cryptix.CertiAkita.V7.Recovery.turns : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    sys.fri.numQueries = 187 →
      ∀ [inst : Fintype W]
        (M :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.V7.Recovery.challenge sys extra b vk outside policy read) ≤
          Cryptix.CertiAkita.V7.RecoverPrice.priced (Cryptix.CertiAkita.V7.Profile.schedule sys) Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.turns

/--
info: Cryptix.CertiAkita.V7.Recovery.residual : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    sys.fri.numQueries = 187 →
      ∀ [inst : Fintype W]
        (M :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy read) ≤
          Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
              (Cryptix.CertiAkita.V7.Recovery.rowFault sys extra b vk outside policy read) +
            Cryptix.CertiAkita.V7.RecoverPrice.priced (Cryptix.CertiAkita.V7.Profile.schedule sys) Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.residual

/--
info: Cryptix.CertiAkita.V7.Recovery.live : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    sys.fri.numQueries = 187 →
      ∀ [inst : Fintype W]
        (M :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.V7.WireHash.live_missing sys extra outside b vk read) ≤
          Cryptix.CertiAkita.V7.MainPrice.total sys b Q +
            (Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
                (Cryptix.CertiAkita.V7.Recovery.rowFault sys extra b vk outside policy read) +
              Cryptix.CertiAkita.V7.RecoverPrice.priced (Cryptix.CertiAkita.V7.Profile.schedule sys) Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.live

/--
info: Cryptix.CertiAkita.V7.Recovery.score : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    sys.fri.numQueries = 187 →
      ∀ [inst : Fintype W] (Q : ℕ)
        (A :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
        Cryptix.CertiAkita.V7.WireHash.pcsScore sys b vk read extra outside Q A policy h ≤
          Cryptix.CertiAkita.V7.Recovery.rowScore sys extra b vk outside policy read Q A h +
            Cryptix.CertiAkita.V7.RecoverPrice.priced (Cryptix.CertiAkita.V7.Profile.schedule sys) Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.score

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.fold_rate

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fold_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.fold_unique

/--
info: 'Cryptix.CertiAkita.V7.Recovery.fold_rare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.fold_rare

/--
info: 'Cryptix.CertiAkita.V7.Recovery.fold_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.fold_branch

/--
info: 'Cryptix.CertiAkita.V7.Recovery.fold_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.fold_cover

/--
info: 'Cryptix.CertiAkita.V7.Recovery.folds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.folds

/--
info: 'Cryptix.CertiAkita.V7.Recovery.cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.cases

/--
info: 'Cryptix.CertiAkita.V7.Recovery.turns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.turns

/--
info: 'Cryptix.CertiAkita.V7.Recovery.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.residual

/--
info: 'Cryptix.CertiAkita.V7.Recovery.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.live

/--
info: 'Cryptix.CertiAkita.V7.Recovery.score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.score
