import CryptixProofs.CertiAkita.V7RowLink

/-! All commitment roots needed by an opening test occur in recorded labels. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.RowLink.stageOne : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.Physical.Key → Option Cryptix.CertiFRI.P3.Digest64 :=
fun sys vk q =>
  Option.map (fun hdr => hdr.stage1Commit)
    ((Cryptix.CertiAkita.V7.DrawLabel.readKey? (Cryptix.CertiAkita.V7.Profile.capped sys) vk q).bind fun pre =>
      pre.headers[0]?)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLink.stageOne

/--
info: def Cryptix.CertiAkita.V7.RowLink.decode : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.Physical.Key → Option Cryptix.CertiFRI.P3.Digest64 :=
fun sys vk x =>
  match x with
  | Cryptix.CertiAkita.V7.Physical.Key.absorb r prev bs =>
    if r = 1 then Cryptix.CertiAkita.V7.RowLink.stageOne sys vk (Cryptix.CertiAkita.V7.Physical.Key.absorb r prev bs)
    else
      if r = 4 then Option.map (fun x => x.2.1) (Cryptix.CertiAkita.V7.MainDraw.readAlpha? bs)
      else Cryptix.CertiAkita.V7.MainDraw.readZeta? bs
  | Cryptix.CertiAkita.V7.Physical.Key.squeeze round state counter => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLink.decode

/--
info: def Cryptix.CertiAkita.V7.RowLink.refs : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra → List Cryptix.CertiFRI.P3.Digest64 :=
fun sys extra vk m =>
  sys.preprocessedCommit.toList ++
    (Cryptix.CertiAkita.V7.RowLink.decode sys vk (Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m)).toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLink.refs

/--
info: Cryptix.CertiAkita.V7.RowLink.refs_length : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (vk : Cryptix.CertiFRI.P3.Digest64) (m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra),
  (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m).length ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.refs_length

/--
info: @Cryptix.CertiAkita.V7.RowLink.fixed : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra}
  {r : Cryptix.CertiFRI.P3.Digest64},
  r ∈ (Cryptix.CertiAkita.V7.Profile.capped sys).preprocessedCommit.toList →
    r ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.fixed

/--
info: @Cryptix.CertiAkita.V7.RowLink.selected : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra}
  {r : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLink.decode sys vk (Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m) = some r →
    r ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.selected

/--
info: @Cryptix.CertiAkita.V7.RowLink.first : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {H : Cryptix.CertiAkita.V7.Physical.Hash},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    Cryptix.CertiAkita.V7.PinDraw.Valid sys b a.batch.preamble →
      a.batch.preamble.headers[0]? = some hdr →
        Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m =
            Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a →
          hdr.stage1Commit ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.first

/--
info: @Cryptix.CertiAkita.V7.RowLink.second : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard} {d : Cryptix.CertiFRI.P3.Digest64}
  {γ : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m =
      Cryptix.CertiAkita.V7.Physical.Key.absorb 4 d (Cryptix.CertiAkita.V7.MainDraw.alphaBytes γ 0 π) →
    π.stage2Commit ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.second

/--
info: @Cryptix.CertiAkita.V7.RowLink.quotient : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m =
      Cryptix.CertiAkita.V7.Physical.Key.absorb 5 d (Cryptix.CertiAkita.V7.MainDraw.zetaBytes π) →
    π.quotientCommit ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.quotient

/--
info: @Cryptix.CertiAkita.V7.RowLink.commitment : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {m : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra}
  {T : Cryptix.CertiAkita.V7.Physical.Hash} {d : Cryptix.CertiFRI.P3.Digest64} {cs : Array Cryptix.CertiFRI.P3.Digest64}
  {ws : Array Cryptix.CertiFRI.P3.Goldilocks} {i : ℕ},
  i ≤ 32 →
    Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m = Cryptix.CertiAkita.V7.RecoverLoop.key T d cs ws i →
      cs.getD i default ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.commitment

/--
info: @Cryptix.CertiAkita.V7.RowLink.initial : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard}
  {one two three four five six : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra},
  hdr.stage1Commit ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk one →
    π.stage2Commit ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk four →
      π.quotientCommit ∈ Cryptix.CertiAkita.V7.RowLink.refs sys extra vk five →
        [hdr.stage1Commit, π.stage2Commit, π.quotientCommit] ++
            (Cryptix.CertiAkita.V7.Profile.capped sys).preprocessedCommit.toList ⊆
          List.flatMap (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) [six, five, four, three, two, one]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.initial

/--
info: @Cryptix.CertiAkita.V7.RowLink.tensor : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra}
  (u : Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G),
  Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π 0 ⊆
    List.flatMap (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) u.log
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.tensor

/--
info: @Cryptix.CertiAkita.V7.RowLink.head : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  [u.hdr.stage1Commit, u.π.stage2Commit, u.π.quotientCommit] ++
      (Cryptix.CertiAkita.V7.Profile.capped sys).preprocessedCommit.toList ⊆
    List.flatMap (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) u.head
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.head

/--
info: @Cryptix.CertiAkita.V7.RowLink.entries : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {i : ℕ}, i < ↑k → u.entry i ∈ u.entries ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.entries

/--
info: @Cryptix.CertiAkita.V7.RowLink.covered : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G) {n : ℕ}
  {ms : List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)},
  n ≤ 33 →
    u.head ⊆ ms →
      (∀ i < n, u.entry i ∈ ms) →
        Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π n ⊆
          List.flatMap (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) ms
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.covered

/--
info: @Cryptix.CertiAkita.V7.RowLink.terminal : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π ↑k ⊆
    List.flatMap (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) u.log
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.terminal

/--
info: @Cryptix.CertiAkita.V7.RowLink.fold : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {vk : Cryptix.CertiFRI.P3.Digest64} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.RowLocal.history (Cryptix.CertiAkita.V7.Profile.capped sys) u.hdr u.π (↑k + 1) ⊆
    List.flatMap (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) u.foldLog
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLink.fold

/--
info: 'Cryptix.CertiAkita.V7.RowLink.refs_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.refs_length

/--
info: 'Cryptix.CertiAkita.V7.RowLink.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.fixed

/--
info: 'Cryptix.CertiAkita.V7.RowLink.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.selected

/--
info: 'Cryptix.CertiAkita.V7.RowLink.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.first

/--
info: 'Cryptix.CertiAkita.V7.RowLink.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.second

/--
info: 'Cryptix.CertiAkita.V7.RowLink.quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.quotient

/--
info: 'Cryptix.CertiAkita.V7.RowLink.commitment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.commitment

/--
info: 'Cryptix.CertiAkita.V7.RowLink.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.initial

/--
info: 'Cryptix.CertiAkita.V7.RowLink.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.tensor

/--
info: 'Cryptix.CertiAkita.V7.RowLink.head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.head

/--
info: 'Cryptix.CertiAkita.V7.RowLink.entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.entries

/--
info: 'Cryptix.CertiAkita.V7.RowLink.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.covered

/--
info: 'Cryptix.CertiAkita.V7.RowLink.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.terminal

/--
info: 'Cryptix.CertiAkita.V7.RowLink.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLink.fold
