import CryptixProofs.CertiAkita.V7RecordUnique
import CryptixProofs.CertiAkita.V7RecordBook

/-! Complete adaptive path through the terminal absorption. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Recovery.turn : ℕ → Cryptix.CertiAkita.V7.PrefixChain.Phase :=
fun i => Fin.ofNat 18446744073709551615 (6 + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.turn

/--
info: def Cryptix.CertiAkita.V7.Recovery.commit : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.DrawPins.Shard →
      ℕ → Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun sys extra π i =>
  Cryptix.CertiAkita.V7.PrefixChain.put sys extra (Cryptix.CertiAkita.V7.Recovery.turn i)
    (Cryptix.CertiAkita.V7.RecoverLoop.msg π.openingProof.commitPhaseCommits π.openingProof.commitPowWitnesses i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.commit

/--
info: def Cryptix.CertiAkita.V7.Recovery.finish : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.DrawPins.Header →
      Cryptix.CertiAkita.V7.DrawPins.Shard →
        ℕ → Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun sys extra hdr π i =>
  Cryptix.CertiAkita.V7.PrefixChain.put sys extra (Cryptix.CertiAkita.V7.Recovery.turn i)
    (Cryptix.CertiAkita.V7.Recovery.ending (Cryptix.CertiAkita.V7.Recovery.arities sys hdr) π)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.finish

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.digest : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G → ℕ → Cryptix.CertiFRI.P3.Digest64 :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.RecoverLoop.state u.T u.d6 u.π.openingProof.commitPhaseCommits
    u.π.openingProof.commitPowWitnesses
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.digest

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.entry : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                ℕ → Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u i =>
  Cryptix.CertiAkita.V7.Recovery.commit sys extra u.π i (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.entry

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.entries : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                ℕ → List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u n => (List.map u.entry (List.range n)).reverse
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.entries

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.endKey : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.Recovery.finish sys extra u.hdr u.π (↑k)
    (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest ↑k))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.endKey

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.log : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u => u.endKey :: (u.entries ↑k ++ u.head)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.log

/--
info: def Cryptix.CertiAkita.V7.Recovery.initial : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7.WireHash.Table →
        (k : Fin 33) →
          Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k) →
            Cryptix.CertiAkita.V7.Sponge.Attempt →
              Cryptix.CertiAkita.V7.DrawPins.Shard →
                Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) :=
fun sys extra vk outside k G a π =>
  [Cryptix.CertiAkita.V7.PrefixChain.first sys extra vk a, Cryptix.CertiAkita.V7.PrefixChain.second sys extra a,
    Cryptix.CertiAkita.V7.PrefixChain.third sys extra outside (Cryptix.CertiAkita.V7.Recovery.target k) G,
    Cryptix.CertiAkita.V7.PrefixChain.fourth sys extra outside a (Cryptix.CertiAkita.V7.Recovery.target k) G,
    Cryptix.CertiAkita.V7.PrefixChain.fifth sys extra a, Cryptix.CertiAkita.V7.Recovery.sixth sys extra a π]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.initial

/--
info: def Cryptix.CertiAkita.V7.Recovery.steps : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7.WireHash.Table →
        (k : Fin 33) →
          Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k) →
            Cryptix.CertiAkita.V7.Sponge.Attempt →
              Cryptix.CertiAkita.V7.DrawPins.Header →
                Cryptix.CertiAkita.V7.DrawPins.Shard →
                  Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) :=
fun sys extra vk outside k G a hdr π =>
  Cryptix.CertiAkita.V7.Recovery.initial sys extra vk outside k G a π ++
      List.map (Cryptix.CertiAkita.V7.Recovery.commit sys extra π) (List.range ↑k) ++
    [Cryptix.CertiAkita.V7.Recovery.finish sys extra hdr π ↑k]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.steps

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.loop : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Array Cryptix.CertiFRI.P3.GoldilocksExt5 × Bool × Cryptix.CertiAkita.V7.Physical.State :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiFRI.Fri.commitPhase (Cryptix.CertiAkita.V7.Physical.challenger u.T) 0 u.π.openingProof.commitPhaseCommits
    u.π.openingProof.commitPowWitnesses (↑k) (Cryptix.CertiAkita.V7.RecoverTensor.sched u.f).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.loop

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Witness.Common {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.pre : u.a.batch.preamble = v.a.batch.preamble
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.hdr : u.hdr = v.hdr
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.stage : u.π.stage2Commit = v.π.stage2Commit
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.quotient : u.π.quotientCommit = v.π.quotientCommit
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.z : Cryptix.CertiAkita.V7.DrawPins.first
        (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a u.H =
      Cryptix.CertiAkita.V7.DrawPins.first (Cryptix.CertiAkita.V7.Profile.capped sys) vk v.a v.H
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.ζ : (Cryptix.CertiAkita.V7.DrawPins.main
          (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a u.H 0 u.π).zeta =
      (Cryptix.CertiAkita.V7.DrawPins.main (Cryptix.CertiAkita.V7.Profile.capped sys) vk v.a v.H 0 v.π).zeta
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.values : u.f.values = v.f.values
constructor:
  Cryptix.CertiAkita.V7.Recovery.Witness.Common.mk {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
    {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
    {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
    {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
    {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G}
    (pre : u.a.batch.preamble = v.a.batch.preamble) (hdr : u.hdr = v.hdr) (stage : u.π.stage2Commit = v.π.stage2Commit)
    (quotient : u.π.quotientCommit = v.π.quotientCommit)
    (z :
      Cryptix.CertiAkita.V7.DrawPins.first (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a u.H =
        Cryptix.CertiAkita.V7.DrawPins.first (Cryptix.CertiAkita.V7.Profile.capped sys) vk v.a v.H)
    (ζ :
      (Cryptix.CertiAkita.V7.DrawPins.main (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a u.H 0 u.π).zeta =
        (Cryptix.CertiAkita.V7.DrawPins.main (Cryptix.CertiAkita.V7.Profile.capped sys) vk v.a v.H 0 v.π).zeta)
    (values : u.f.values = v.f.values) : u.Common v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.Common

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Witness.Same {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.V7.Recovery.Witness.Same.endEq : u.endKey = v.endKey
  Cryptix.CertiAkita.V7.Recovery.Witness.Same.entry : ∀ i < ↑k, u.entry i = v.entry i
  Cryptix.CertiAkita.V7.Recovery.Witness.Same.common : u.Common v
constructor:
  Cryptix.CertiAkita.V7.Recovery.Witness.Same.mk {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
    {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
    {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
    {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
    {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G} (endEq : u.endKey = v.endKey)
    (entry : ∀ i < ↑k, u.entry i = v.entry i) (common : u.Common v) : u.Same v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.Same

/--
info: @Cryptix.CertiAkita.V7.Recovery.turn_round : ∀ {i : ℕ},
  i ≤ 32 → Cryptix.CertiAkita.V7.PrefixChain.epoch (Cryptix.CertiAkita.V7.Recovery.turn i) = (7 + i).toUInt64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.turn_round

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.pred : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) (i : ℕ),
  Cryptix.CertiAkita.V7.PrefixChain.prev sys extra (u.entry i) = Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.pred

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.endPred : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.PrefixChain.prev sys extra u.endKey = Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest ↑k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.endPred

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.at_index : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {i : ℕ},
  i ≤ 32 →
    Cryptix.CertiAkita.V7.PrefixChain.parent sys extra (u.entry i) =
      Cryptix.CertiAkita.V7.RecoverLoop.key u.T u.d6 u.π.openingProof.commitPhaseCommits
        u.π.openingProof.commitPowWitnesses i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.at_index

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.at_entry : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {i : ℕ},
  i < ↑k →
    Cryptix.CertiAkita.V7.PrefixChain.parent sys extra (u.entry i) =
      Cryptix.CertiAkita.V7.RecoverLoop.key u.T u.d6 u.π.openingProof.commitPhaseCommits
        u.π.openingProof.commitPowWitnesses i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.at_entry

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.next : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {i : ℕ},
  i < ↑k → Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest (i + 1)) = u.F (Sum.inl (u.entry i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.next

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.end_fit : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  (Cryptix.CertiAkita.V7.Recovery.ending (Cryptix.CertiAkita.V7.Recovery.arities sys u.hdr) u.π).size ≤
    Cryptix.CertiAkita.V7.WireHash.span sys extra - 72
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.end_fit

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.end_parent : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.PrefixChain.parent sys extra u.endKey =
    Cryptix.CertiAkita.V7.Physical.Key.absorb (Cryptix.CertiAkita.V7.Recovery.target k) (u.digest ↑k)
      (Cryptix.CertiAkita.V7.Recovery.ending (Cryptix.CertiAkita.V7.Recovery.arities sys u.hdr) u.π)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.end_parent

/--
info: Cryptix.CertiAkita.V7.Recovery.steps_length : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : Cryptix.CertiAkita.V7.WireHash.Table) (k : Fin 33)
  (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k))
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) (hdr : Cryptix.CertiAkita.V7.DrawPins.Header)
  (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
  List.length (Cryptix.CertiAkita.V7.Recovery.steps sys extra vk outside k G a hdr π) = 7 + ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.steps_length

/--
info: Cryptix.CertiAkita.V7.Recovery.copies : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : Cryptix.CertiAkita.V7.WireHash.Table) (k : Fin 33)
  (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k))
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) (hdr : Cryptix.CertiAkita.V7.DrawPins.Header)
  (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
  Cryptix.CertiAkita.Qrom.Chain.copied (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra)
    (Cryptix.CertiAkita.V7.Recovery.steps sys extra vk outside k G a hdr π)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.copies

/--
info: @Cryptix.CertiAkita.V7.Recovery.book_append : ∀ {M : Type} {t : ℕ} (F : Cryptix.CertiAkita.Qrom.Chain.Oracle M t)
  (x y : Cryptix.CertiAkita.Qrom.Chain.Steps M) (ms : List M) (d : Cryptix.CertiAkita.V7.WireHash.Reply),
  Cryptix.CertiAkita.Qrom.Chain.book F (x ++ y) ms d =
    Cryptix.CertiAkita.Qrom.Chain.book F y (Cryptix.CertiAkita.Qrom.Chain.book F x ms d).1
      (Cryptix.CertiAkita.Qrom.Chain.book F x ms d).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.book_append

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.start : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.Qrom.Chain.book u.F (Cryptix.CertiAkita.V7.Recovery.initial sys extra vk outside k G u.a u.π) []
      (G (Cryptix.CertiAkita.V7.PrefixChain.seed sys extra (Cryptix.CertiAkita.V7.Recovery.target k))) =
    (u.head, Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest 0))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.start

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.middle : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {n : ℕ},
  n ≤ ↑k →
    Cryptix.CertiAkita.Qrom.Chain.book u.F
        (List.map (Cryptix.CertiAkita.V7.Recovery.commit sys extra u.π) (List.range n)) u.head
        (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest 0)) =
      (u.entries n ++ u.head, Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (u.digest n))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.middle

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.recorded : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.Qrom.Chain.book u.F (Cryptix.CertiAkita.V7.Recovery.steps sys extra vk outside k G u.a u.hdr u.π)
      [] (G (Cryptix.CertiAkita.V7.PrefixChain.seed sys extra (Cryptix.CertiAkita.V7.Recovery.target k))) =
    (u.log, u.F (Sum.inl u.endKey))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.recorded

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.loop_eq : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.AtEnd → Cryptix.CertiAkita.V7.Tail.last u.f = u.loop
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.loop_eq

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.betas : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G), u.AtEnd → u.f.draws.betas = u.loop.1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.betas

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.final_phase : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.AtEnd →
    Cryptix.CertiAkita.V7.LookupDraw.Phase u.T (Cryptix.CertiAkita.V7.Tail.last u.f).2.2 (6 + ↑k).toUInt64 (u.digest ↑k)
      ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.final_phase

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.final_key : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.AtEnd →
    Cryptix.CertiAkita.V7.Tail.Words.key (Cryptix.CertiAkita.V7.Tail.last u.f).2.2 u.f.arities
        u.f.π.openingProof.finalPoly u.f.π.openingProof.queryPowWitness =
      Cryptix.CertiAkita.V7.PrefixChain.parent sys extra u.endKey
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.final_key

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.address : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.AtEnd →
    Cryptix.CertiAkita.V7.Tail.address u.f =
      (Cryptix.CertiAkita.V7.Recovery.target k, Cryptix.CertiBlake2b.P3Bridge.toP3Digest (u.F (Sum.inl u.endKey)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.address

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.blocks : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.AtEnd →
    Cryptix.CertiAkita.V7.Tail.blocks u.f =
      Cryptix.CertiAkita.V7.Tail.take fun i => u.F (Sum.inr (((), u.F (Sum.inl u.endKey)), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.blocks

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.earlier : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {r : UInt64},
  r ≠ Cryptix.CertiAkita.V7.Recovery.target k →
    ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      u.T (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i) = v.T (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.earlier

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.rows_eq : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  u.a.batch.preamble = v.a.batch.preamble →
    Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy u.a u.full =
      Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy v.a v.full
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.rows_eq

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.common : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G), u.head = v.head → u.Common v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.common

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.layout_eq : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.Common v → u.f.shape = v.f.shape ∧ u.f.arities = v.f.arities ∧ u.f.points = v.f.points ∧ u.f.roots = v.f.roots
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.layout_eq

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.same : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G), u.log = v.log → u.Same v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.same

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.digests : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v → ∀ {i : ℕ}, i ≤ ↑k → u.digest i = v.digest i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.digests

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.commits : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v → u.AtEnd → v.AtEnd → u.π.openingProof.commitPhaseCommits = v.π.openingProof.commitPhaseCommits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.commits

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.ending : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v →
    u.π.openingProof.finalPoly = v.π.openingProof.finalPoly ∧
      u.π.openingProof.queryPowWitness = v.π.openingProof.queryPowWitness
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.ending

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.folds : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v → u.AtEnd → v.AtEnd → u.f.draws.betas = v.f.draws.betas
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.folds

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.tensor : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v → u.f.draws.schedule = v.f.draws.schedule
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.tensor

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.raw : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v →
    u.AtEnd → v.AtEnd → (Cryptix.CertiAkita.V7.Recovery.view u.f).raw = (Cryptix.CertiAkita.V7.Recovery.view v.f).raw
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.raw

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.view_eq : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v → u.AtEnd → v.AtEnd → Cryptix.CertiAkita.V7.Recovery.view u.f = Cryptix.CertiAkita.V7.Recovery.view v.f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.view_eq

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.Same.test : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  {u v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G},
  u.Same v →
    u.AtEnd →
      v.AtEnd →
        ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) (θ : ℝ),
          (Cryptix.CertiAkita.V7.Recovery.view u.f).test
              (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy u.a u.full) θ =
            (Cryptix.CertiAkita.V7.Recovery.view v.f).test
              (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy v.a v.full) θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.Same.test

/--
info: 'Cryptix.CertiAkita.V7.Recovery.turn_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.turn_round

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.pred

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.endPred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.endPred

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.at_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.at_index

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.at_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.at_entry

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.next

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.end_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.end_fit

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.end_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.end_parent

/--
info: 'Cryptix.CertiAkita.V7.Recovery.steps_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.steps_length

/--
info: 'Cryptix.CertiAkita.V7.Recovery.copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.copies

/--
info: 'Cryptix.CertiAkita.V7.Recovery.book_append' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.book_append

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.start

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.middle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.middle

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.recorded

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.loop_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.betas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.betas

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.final_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.final_phase

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.final_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.final_key

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.address

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.blocks

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.earlier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.earlier

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.rows_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.common

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.layout_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.layout_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.same

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.digests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.digests

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.commits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.commits

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.ending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.ending

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.folds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.folds

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.tensor

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.raw

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.view_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.view_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.Same.test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.Same.test
