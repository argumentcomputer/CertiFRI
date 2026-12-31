import CryptixProofs.CertiAkita.V7SupportTest

/-! Reachable challenge chunks, checked-program support and the reduced logical address. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Support.Only.{u_1} : {X : Type} →
  {Y : X → Type} → {α : Type u_1} → (X → Prop) → Cryptix.CertiFRI.Oracle.OracleComp Y α → Prop :=
fun {X} {Y} {α} p x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x (Cryptix.CertiAkita.V7.Support.Only._f p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Only

/--
info: def Cryptix.CertiAkita.V7.Support.Short : {F E D K : Type} → Cryptix.CertiAkita.V7.Support.Logical F E D K → Prop :=
fun {F E D K} x =>
  match x with
  | Cryptix.CertiFRI.Oracle.SpongeQuery.chal i prev m => (Cryptix.CertiFRI.Exec.digestsIn m.chunk).length ≤ 1
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other q => True
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Short

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Support.Restricted : {F E D K : Type} →
  (Cryptix.CertiAkita.V7.Support.Logical F E D K → Prop) → ℕ → ℕ → ℕ → Type :=
fun {F E D K} p s c r => { x // p ↑x }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Restricted

/--
info: def Cryptix.CertiAkita.V7.Support.restricted : {F E D K : Type} →
  (p : Cryptix.CertiAkita.V7.Support.Logical F E D K → Prop) →
    (s c r : ℕ) →
      Cryptix.CertiAkita.V7.Support.Logical F E D K → Option (Cryptix.CertiAkita.V7.Support.Restricted p s c r) :=
fun {F E D K} p s c r q =>
  if h : Cryptix.CertiFRI.Qrom.InSpongeQueryBound s c r q ∧ p q then
    some
      ⟨⟨q, Cryptix.CertiAkita.V7.Support.restricted._proof_1 p s c r q h⟩,
        Cryptix.CertiAkita.V7.Support.restricted._proof_2 p s c r q h⟩
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.restricted

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Support.Small : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun sys b => { x // Cryptix.CertiAkita.V7.Support.Short ↑x.1 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.Small

/--
info: def Cryptix.CertiAkita.V7.Support.restrict : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (Cryptix.CertiAkita.V7.Checked.Index sys b → Cryptix.CertiAkita.V7.Checked.D) →
      Cryptix.CertiAkita.V7.Support.Small sys b → Cryptix.CertiAkita.V7.Checked.D :=
fun sys b H x => H ↑x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.restrict

/--
info: def Cryptix.CertiAkita.V7.Support.extend : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (Cryptix.CertiAkita.V7.Support.Small sys b → Cryptix.CertiAkita.V7.Checked.D) →
      Cryptix.CertiAkita.V7.Checked.Index sys b → Cryptix.CertiAkita.V7.Checked.D :=
fun sys b g x => if h : Cryptix.CertiAkita.V7.Support.Short ↑x.1 then g ⟨x, h⟩ else Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.extend

/--
info: def Cryptix.CertiAkita.V7.Support.fields : Cryptix.CertiAkita.V7.Index.Obs → Fin 5 → UInt64 :=
fun x =>
  match (motive := Cryptix.CertiAkita.V7.Index.Obs → Fin 5 → UInt64) x with
  | Cryptix.CertiFRI.Observation.base x => ![18446744069414584321, x.val, 0, 0, 0]
  | Cryptix.CertiFRI.Observation.ext x => ![x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val]
  | Cryptix.CertiFRI.Observation.digest d => ![18446744069414584322, 0, 0, 0, 0]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.fields

/--
info: def Cryptix.CertiAkita.V7.Support.cell : Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.Meter.Word 320 :=
fun x i =>
  have p := finProdFinEquiv.symm i;
  (Cryptix.CertiAkita.V7.Support.fields x p.1).toBitVec.getLsbD ↑p.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.cell

/--
info: def Cryptix.CertiAkita.V7.Support.shared : List Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiFRI.P3.Digest64 :=
fun l => (Cryptix.CertiFRI.Exec.digestsIn l).headD default
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.shared

/--
info: def Cryptix.CertiAkita.V7.Support.resolve : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.V7.Index.Obs :=
fun d x =>
  match x with
  | Cryptix.CertiFRI.Observation.digest d_1 => Cryptix.CertiFRI.Observation.digest d
  | x => x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.resolve

/--
info: def Cryptix.CertiAkita.V7.Support.slots : (cap : ℕ) →
  List Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.Meter.Word (cap * 320) :=
fun cap l i =>
  have p := finProdFinEquiv.symm i;
  match l[↑p.1]? with
  | some x => Cryptix.CertiAkita.V7.Support.cell x p.2
  | none => false
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.slots

/--
info: def Cryptix.CertiAkita.V7.Support.dataWidth : ℕ → ℕ :=
fun cap => Nat.clog 2 (cap + 1) + (512 + cap * 320)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.dataWidth

/--
info: def Cryptix.CertiAkita.V7.Support.data : (cap : ℕ) →
  List Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Support.dataWidth cap) :=
fun cap l =>
  Fin.append (Cryptix.CertiAkita.V7.Index.number (cap + 1) l.length)
    (Fin.append (Cryptix.CertiAkita.V7.Index.digest (Cryptix.CertiAkita.V7.Support.shared l))
      (Cryptix.CertiAkita.V7.Support.slots cap l))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.data

/--
info: def Cryptix.CertiAkita.V7.Support.challengeWidth : ℕ → ℕ → ℕ :=
fun steps chunks => Nat.clog 2 steps + (512 + Cryptix.CertiAkita.V7.Support.dataWidth chunks)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.challengeWidth

/--
info: def Cryptix.CertiAkita.V7.Support.challenge : (steps chunks : ℕ) →
  ℕ →
    Cryptix.CertiFRI.P3.Digest64 →
      List Cryptix.CertiAkita.V7.Index.Obs →
        Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Support.challengeWidth steps chunks) :=
fun steps chunks i d xs =>
  Fin.append (Cryptix.CertiAkita.V7.Index.number steps i)
    (Fin.append (Cryptix.CertiAkita.V7.Index.digest d) (Cryptix.CertiAkita.V7.Support.data chunks xs))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.challenge

/--
info: def Cryptix.CertiAkita.V7.Support.payloadWidth : ℕ → ℕ → ℕ → ℕ :=
fun s c r => max (Cryptix.CertiAkita.V7.Support.challengeWidth s c) (max (Cryptix.CertiAkita.V7.Index.rowWidth r) 1024)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.payloadWidth

/--
info: def Cryptix.CertiAkita.V7.Support.record : (s c r : ℕ) →
  Cryptix.CertiAkita.V7.Index.Query →
    Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Support.payloadWidth s c r + 2) :=
fun s c r x =>
  match x with
  | Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m =>
    Cryptix.CertiAkita.V7.Index.tag false (Cryptix.CertiAkita.V7.Index.squeeze m)
      (Cryptix.CertiAkita.V7.Index.pad (Cryptix.CertiAkita.V7.Support.payloadWidth s c r)
        (Cryptix.CertiAkita.V7.Support.challenge s c i d (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.chunk m)))
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.rows xs) =>
    Cryptix.CertiAkita.V7.Index.tag true false
      (Cryptix.CertiAkita.V7.Index.pad (Cryptix.CertiAkita.V7.Support.payloadWidth s c r)
        (Cryptix.CertiAkita.V7.Index.row r xs))
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.node l h) =>
    Cryptix.CertiAkita.V7.Index.tag true true
      (Cryptix.CertiAkita.V7.Index.pad (Cryptix.CertiAkita.V7.Support.payloadWidth s c r)
        (Cryptix.CertiAkita.V7.Index.node l h))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.record

/--
info: def Cryptix.CertiAkita.V7.Support.register : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun lanes steps chunks rows => Nat.clog 2 lanes + (Cryptix.CertiAkita.V7.Support.payloadWidth steps chunks rows + 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.register

/--
info: def Cryptix.CertiAkita.V7.Support.width : Cryptix.CertiAkita.V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b =>
  Cryptix.CertiAkita.V7.Support.register (Cryptix.CertiAkita.V7.Pool.length sys.fri)
    (Cryptix.CertiAkita.V7.Sponge.steps b) (Cryptix.CertiAkita.V7.Sponge.chunks sys b)
    (Cryptix.CertiAkita.V7.Sponge.rows sys)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.width

/--
info: def Cryptix.CertiAkita.V7.Support.encode : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Support.Small sys b →
      Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Support.width sys b) :=
fun sys b x =>
  Fin.append (Cryptix.CertiAkita.V7.Index.number (Cryptix.CertiAkita.V7.Pool.length sys.fri) ↑(↑x).2)
    (Cryptix.CertiAkita.V7.Support.record (Cryptix.CertiAkita.V7.Sponge.steps b)
      (Cryptix.CertiAkita.V7.Sponge.chunks sys b) (Cryptix.CertiAkita.V7.Sponge.rows sys) ↑(↑x).1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.encode

/--
info: def Cryptix.CertiAkita.V7.Support.embedding : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Support.Small sys b ↪
      Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Support.width sys b) :=
fun sys b =>
  { toFun := Cryptix.CertiAkita.V7.Support.encode sys b, inj' := Cryptix.CertiAkita.V7.Support.injective sys b }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.embedding

/--
info: def Cryptix.CertiAkita.V7.Support.extensionKey : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (Fin (Cryptix.CertiAkita.V7.Sponge.chunks sys b) → Cryptix.CertiFRI.P3.Fp5Model) →
      Cryptix.CertiAkita.V7.Support.Small sys b :=
fun sys b f =>
  ⟨(⟨Cryptix.CertiFRI.Oracle.SpongeQuery.chal 0 default
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.squeeze (Cryptix.CertiAkita.V7.Support.body✝ f)),
        Cryptix.CertiAkita.V7.Support.extensionKey._proof_2 sys b f⟩,
      0),
    Cryptix.CertiAkita.V7.Support.extensionKey._proof_4 sys b f⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Support.extensionKey

/--
info: @Cryptix.CertiAkita.V7.Support.Only.bind : ∀ {X : Type} {Y : X → Type} {α : Type u_1} {β : Type u_2} {p : X → Prop}
  {u : Cryptix.CertiFRI.Oracle.OracleComp Y α} {k : α → Cryptix.CertiFRI.Oracle.OracleComp Y β},
  Cryptix.CertiAkita.V7.Support.Only p u →
    (∀ (a : α), Cryptix.CertiAkita.V7.Support.Only p (k a)) → Cryptix.CertiAkita.V7.Support.Only p (u.bind k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Only.bind

/--
info: @Cryptix.CertiAkita.V7.Support.chunk : ∀ {F E D : Type} (m : Cryptix.CertiFRI.Exec.RawMsg F E D),
  ∀ s ∈ Cryptix.CertiFRI.Exec.Stark.splitToSponge m, (Cryptix.CertiFRI.Exec.digestsIn s.chunk).length ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.chunk

/--
info: @Cryptix.CertiAkita.V7.Support.hash : ∀ {F E D K : Type} {nr ns w : ℕ} {α : Type u_1}
  (c : Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Sponge.HashOnlyAnswer K D) α),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Short (Cryptix.CertiFRI.Sponge.mapHashToSponge c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.hash

/--
info: @Cryptix.CertiAkita.V7.Support.steps : ∀ {F E D K : Type} {nr ns w : ℕ}
  (sc : Cryptix.CertiFRI.Exec.Stark.SpongeChain F E D K nr ns w)
  (cs : List (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg F E D)),
  (∀ s ∈ cs, (Cryptix.CertiFRI.Exec.digestsIn s.chunk).length ≤ 1) →
    Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Short
      (Cryptix.CertiFRI.Exec.Stark.deriveSpongeSteps sc cs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.steps

/--
info: @Cryptix.CertiAkita.V7.Support.adaptive : ∀ {F E D K : Type} {nr ns w : ℕ} [inst : Field K] (init : D)
  (next :
    (i : ℕ) →
      Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.RawMsg F E D)
          (Cryptix.CertiFRI.Exec.Stark.UTensorChal K nr ns w) i →
        Cryptix.CertiFRI.Exec.RawMsg F E D)
  (cap : ℕ → ℕ) (n : ℕ),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Short
    (Cryptix.CertiFRI.Exec.Stark.deriveSpongeA init next cap n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.adaptive

/--
info: @Cryptix.CertiAkita.V7.Support.shard : ∀ {F E D K : Type} {nr ns w : ℕ} [inst : Cryptix.CertiFRI.FieldOps F]
  [inst_1 : Cryptix.CertiFRI.FieldOps E] [inst_2 : Cryptix.CertiFRI.TwoAdicOps F]
  [inst_3 : Cryptix.CertiFRI.ExtensionOps F E] [inst_4 : Field K] [inst_5 : DecidableEq K] [inst_6 : Inhabited D]
  [inst_7 : DecidableEq D] (init : D) (M : Cryptix.CertiFRI.Exec.Stark.StarkModel F E K)
  (sys : Cryptix.CertiFRI.Stark.System F D) (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (multi : Bool)
  (π : Cryptix.CertiFRI.Stark.Proof F E D (Cryptix.CertiFRI.P3.PrunedPaths D) (Cryptix.CertiFRI.P3.PrunedPaths D))
  (m pm mid : Cryptix.CertiFRI.Exec.RawMsg F E D) (pins : Array (Array E)),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Short
    (Cryptix.CertiFRI.Exec.Stark.shardCompPinnedSponge init M sys B multi π m pm mid pins)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.shard

/--
info: @Cryptix.CertiAkita.V7.Support.shards : ∀ {F E D K : Type} {nr ns w : ℕ} [inst : Cryptix.CertiFRI.FieldOps F]
  [inst_1 : Cryptix.CertiFRI.FieldOps E] [inst_2 : Cryptix.CertiFRI.TwoAdicOps F]
  [inst_3 : Cryptix.CertiFRI.ExtensionOps F E] [inst_4 : Field K] [inst_5 : DecidableEq K] [inst_6 : Inhabited D]
  [inst_7 : DecidableEq D] (init : D) (M : Cryptix.CertiFRI.Exec.Stark.StarkModel F E K)
  (sys : Cryptix.CertiFRI.Stark.System F D) (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (multi : Bool)
  (m pm : Cryptix.CertiFRI.Exec.RawMsg F E D) (pins : Array (Array (Array E)))
  (proofs :
    List (Cryptix.CertiFRI.Stark.Proof F E D (Cryptix.CertiFRI.P3.PrunedPaths D) (Cryptix.CertiFRI.P3.PrunedPaths D)))
  (i : ℕ),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Short
    (Cryptix.CertiFRI.Exec.Stark.shardsCompPinnedSponge init M sys B multi m pm pins proofs i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.shards

/--
info: @Cryptix.CertiAkita.V7.Support.batch : ∀ {F E D K : Type} {nr ns w : ℕ} [inst : Cryptix.CertiFRI.FieldOps F]
  [inst_1 : Cryptix.CertiFRI.FieldOps E] [inst_2 : Cryptix.CertiFRI.TwoAdicOps F]
  [inst_3 : Cryptix.CertiFRI.ExtensionOps F E] [inst_4 : Field K] [inst_5 : DecidableEq K] [inst_6 : Inhabited D]
  [inst_7 : DecidableEq D] (init : D) (M : Cryptix.CertiFRI.Exec.Stark.StarkModel F E K)
  (sys : Cryptix.CertiFRI.Stark.System F D) (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (multi : Bool)
  (a : Cryptix.CertiFRI.Exec.Stark.PAttemptPruned F E D),
  Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Short
    (Cryptix.CertiFRI.Qrom.batchComp init M sys B multi a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.batch

/--
info: @Cryptix.CertiAkita.V7.Support.Only.log : ∀ {X : Type} {Y : X → Type} {α : Type u_1} {P : X → Prop}
  [inst : DecidableEq X] {u : Cryptix.CertiFRI.Oracle.OracleComp Y α},
  Cryptix.CertiAkita.V7.Support.Only P u →
    ∀ {l l' : Cryptix.CertiFRI.Oracle.Log Y} {a : α}, u.Outcome l a l' → (∀ e ∈ l, P e.fst) → ∀ e ∈ l', P e.fst
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Only.log

/--
info: @Cryptix.CertiAkita.V7.Support.Only.trace : ∀ {X : Type} {P : X → Prop} {V α : Type}
  {u : Cryptix.CertiFRI.Oracle.OracleComp (fun x => V) α},
  Cryptix.CertiAkita.V7.Support.Only P u →
    ∀ {H : X → V} {q : X} {v : V}, (q, v) ∈ Cryptix.CertiAkita.OracleReplay.trace H u → P q ∧ H q = v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Only.trace

/--
info: @Cryptix.CertiAkita.V7.Support.Only.lookup : ∀ {X : Type} {Y : X → Type} {α : Type u_1} {P : X → Prop}
  [inst : DecidableEq X] {u : Cryptix.CertiFRI.Oracle.OracleComp Y α},
  Cryptix.CertiAkita.V7.Support.Only P u →
    ∀ {l : Cryptix.CertiFRI.Oracle.Log Y} {a : α},
      u.Outcome [] a l → ∀ {q : X} {v : Y q}, List.dlookup q l = some v → P q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Only.lookup

/--
info: @Cryptix.CertiAkita.V7.Support.Only.restrict : ∀ {F E D K : Type} {nr ns w : ℕ} {α : Type u_1}
  {p : Cryptix.CertiAkita.V7.Support.Logical F E D K → Prop} {s c r : ℕ}
  {u : Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Exec.Stark.STAnsSponge F E D K nr ns w) α},
  Cryptix.CertiAkita.V7.Support.Only p u →
    ∀
      {f :
        (x :
            Cryptix.CertiFRI.Oracle.SpongeQuery (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg F E D) D
              (Cryptix.CertiFRI.Oracle.HashQuery K D)) →
          Cryptix.CertiFRI.Exec.Stark.STAnsSponge F E D K nr ns w x},
      Cryptix.CertiFRI.Qrom.CompInDomain (Cryptix.CertiFRI.Qrom.concreteEncQuery F E D K s c r) u f →
        Cryptix.CertiFRI.Qrom.CompInDomain (Cryptix.CertiAkita.V7.Support.restricted p s c r) u f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Only.restrict

/--
info: @Cryptix.CertiAkita.V7.Support.Only.compiled : ∀ {F E D K : Type} {nr ns w : ℕ} {α : Type u_1}
  {p : Cryptix.CertiAkita.V7.Support.Logical F E D K → Prop} {s c r : ℕ} [inst : Field K] [inst_1 : Inhabited D]
  {V : Type}
  (br : Cryptix.CertiFRI.Qrom.SpongeDbBridge F E D K nr ns w (Cryptix.CertiFRI.Qrom.BoundedSpongeQuery F E D K s c r) V)
  {u : Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Exec.Stark.STAnsSponge F E D K nr ns w) α},
  Cryptix.CertiAkita.V7.Support.Only p u →
    Cryptix.CertiAkita.V7.Support.Only (fun x => p ↑x)
      (br.compileComp (Cryptix.CertiFRI.Qrom.concreteEncQuery F E D K s c r) u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Only.compiled

/--
info: Cryptix.CertiAkita.V7.Support.in_domain : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64) {nr ns w : ℕ} (multi : Bool),
  (multi = true → 0 < sys.fri.maxLogArity) →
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
              sys multi f a =
            true →
          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
            Cryptix.CertiFRI.Qrom.CompInDomain (Cryptix.CertiAkita.V7.Support.narrow sys b)
              (Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b.toBounds multi
                a)
              f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.in_domain

/--
info: Cryptix.CertiAkita.V7.Support.clean_support : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Support.Only (fun x => Cryptix.CertiAkita.V7.Support.Short ↑x)
    (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.clean_support

/--
info: Cryptix.CertiAkita.V7.Support.trace : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64) {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiAkita.V7.Sponge.Y sys}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b} {y : Cryptix.CertiAkita.V7.Sponge.Y sys},
  (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a) →
    Cryptix.CertiAkita.V7.Support.Short ↑x ∧ H x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.trace

/--
info: Cryptix.CertiAkita.V7.Support.logged : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64) {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiAkita.V7.Sponge.Y sys},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
        Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              sys true (Cryptix.CertiAkita.V7.Sponge.oracle sys b H) a =
            true →
          have c :=
            Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b.toBounds true a;
          ∃ l,
            c.Outcome [] (Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.V7.Sponge.oracle sys b H) c) l ∧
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
                  Cryptix.CertiAkita.V7.Support.Short q ∧
                    Cryptix.CertiAkita.V7.Sponge.oracle sys b H q = v ∧
                      ∃ x,
                        Cryptix.CertiAkita.V7.Sponge.encode sys b q = some x ∧
                          (x, H x) ∈
                            Cryptix.CertiAkita.OracleReplay.trace H
                              (Cryptix.CertiAkita.V7.Sponge.cleanProgram sys b init a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.logged

/--
info: Cryptix.CertiAkita.V7.Support.accept_congr : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H G : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiAkita.V7.Sponge.Y sys},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      (∀ c ∈ sys.circuits.toList, 0 < c.mainWidth) →
        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
          (∀ (x : Cryptix.CertiAkita.V7.Support.Key sys b), H ↑x = G ↑x) →
            Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init
                Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys true (Cryptix.CertiAkita.V7.Sponge.oracle sys b H) a =
              Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init
                Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys true (Cryptix.CertiAkita.V7.Sponge.oracle sys b G) a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.accept_congr

/--
info: Cryptix.CertiAkita.V7.Support.restrict_extend : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (g : Cryptix.CertiAkita.V7.Support.Small sys b → Cryptix.CertiAkita.V7.Checked.D),
  Cryptix.CertiAkita.V7.Support.restrict sys b (Cryptix.CertiAkita.V7.Support.extend sys b g) = g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.restrict_extend

/--
info: Cryptix.CertiAkita.V7.Support.checked_congr : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (a : Cryptix.CertiAkita.V7.Sponge.Attempt)
        {F G : Cryptix.CertiAkita.V7.Checked.Index sys b → Cryptix.CertiAkita.V7.Checked.D},
        (∀ (i : Cryptix.CertiAkita.V7.Support.Small sys b), F ↑i = G ↑i) →
          (Cryptix.CertiAkita.V7.Checked.Accepted sys b init a F ↔
            Cryptix.CertiAkita.V7.Checked.Accepted sys b init a G)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.checked_congr

/--
info: Cryptix.CertiAkita.V7.Support.checked_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (a : Cryptix.CertiAkita.V7.Sponge.Attempt)
        (F : Cryptix.CertiAkita.V7.Checked.Index sys b → Cryptix.CertiAkita.V7.Checked.D),
        Cryptix.CertiAkita.V7.Checked.Accepted sys b init a F ↔
          Cryptix.CertiAkita.V7.Checked.Accepted sys b init a
            (Cryptix.CertiAkita.V7.Support.extend sys b (Cryptix.CertiAkita.V7.Support.restrict sys b F))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.checked_iff

/--
info: Cryptix.CertiAkita.V7.Support.bad_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ {W : Type} (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (w : W)
        (F : Cryptix.CertiAkita.V7.Checked.Index sys b → Cryptix.CertiAkita.V7.Checked.D),
        Cryptix.CertiAkita.V7.Checked.bad sys b init attempt w F ↔
          Cryptix.CertiAkita.V7.Checked.bad sys b init attempt w
            (Cryptix.CertiAkita.V7.Support.extend sys b (Cryptix.CertiAkita.V7.Support.restrict sys b F))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.bad_iff

/--
info: @Cryptix.CertiAkita.V7.Support.cell_fields : ∀ {x y : Cryptix.CertiAkita.V7.Index.Obs},
  Cryptix.CertiAkita.V7.Support.cell x = Cryptix.CertiAkita.V7.Support.cell y →
    Cryptix.CertiAkita.V7.Support.fields x = Cryptix.CertiAkita.V7.Support.fields y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.cell_fields

/--
info: Cryptix.CertiAkita.V7.Support.resolve_eq : ∀ (d : Cryptix.CertiFRI.P3.Digest64) {x y : Cryptix.CertiAkita.V7.Index.Obs},
  Cryptix.CertiAkita.V7.Support.cell x = Cryptix.CertiAkita.V7.Support.cell y →
    Cryptix.CertiAkita.V7.Support.resolve d x = Cryptix.CertiAkita.V7.Support.resolve d y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.resolve_eq

/--
info: @Cryptix.CertiAkita.V7.Support.recover : ∀ {l : List Cryptix.CertiAkita.V7.Index.Obs},
  (Cryptix.CertiFRI.Exec.digestsIn l).length ≤ 1 →
    ∀ {x : Cryptix.CertiAkita.V7.Index.Obs},
      x ∈ l → Cryptix.CertiAkita.V7.Support.resolve (Cryptix.CertiAkita.V7.Support.shared l) x = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.recover

/--
info: @Cryptix.CertiAkita.V7.Support.data_inj : ∀ {cap : ℕ} {a b : List Cryptix.CertiAkita.V7.Index.Obs},
  a.length ≤ cap →
    b.length ≤ cap →
      (Cryptix.CertiFRI.Exec.digestsIn a).length ≤ 1 →
        (Cryptix.CertiFRI.Exec.digestsIn b).length ≤ 1 →
          Cryptix.CertiAkita.V7.Support.data cap a = Cryptix.CertiAkita.V7.Support.data cap b → a = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.data_inj

/--
info: @Cryptix.CertiAkita.V7.Support.record_inj : ∀ {s c r : ℕ} {x y : Cryptix.CertiAkita.V7.Index.Key s c r},
  Cryptix.CertiAkita.V7.Support.Short ↑x →
    Cryptix.CertiAkita.V7.Support.Short ↑y →
      Cryptix.CertiAkita.V7.Support.record s c r ↑x = Cryptix.CertiAkita.V7.Support.record s c r ↑y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.record_inj

/--
info: Cryptix.CertiAkita.V7.Support.injective : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds), Function.Injective (Cryptix.CertiAkita.V7.Support.encode sys b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.injective

/--
info: Cryptix.CertiAkita.V7.Support.dynamic_width : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            Cryptix.CertiAkita.V7.Support.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds = 276156904
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.dynamic_width

/--
info: Cryptix.CertiAkita.V7.Support.lower_bound : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {n : ℕ}
  (port : Cryptix.CertiAkita.V7.Support.Small sys b ↪ Cryptix.CertiAkita.Meter.Word n),
  319 * Cryptix.CertiAkita.V7.Sponge.chunks sys b ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.lower_bound

/--
info: Cryptix.CertiAkita.V7.Support.dynamic_min : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.logFinalPolyLen = 8 →
        ∀ {n : ℕ}
          (port :
            Cryptix.CertiAkita.V7.Support.Small sys Cryptix.CertiAkita.V7.Index.dynamicBounds ↪
              Cryptix.CertiAkita.Meter.Word n),
          275292853 ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.dynamic_min

/--
info: Cryptix.CertiAkita.V7.Support.reduced : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            Cryptix.CertiAkita.V7.Support.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds + 167418966 =
              Cryptix.CertiAkita.V7.Index.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.reduced

/--
info: Cryptix.CertiAkita.V7.Support.Regression.two_digests : ∀ (a b state : Cryptix.CertiFRI.P3.Digest64),
  ¬Cryptix.CertiAkita.V7.Support.Short
      (Cryptix.CertiFRI.Oracle.SpongeQuery.chal 0 state
        (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.squeeze
          [Cryptix.CertiFRI.Observation.digest a, Cryptix.CertiFRI.Observation.digest b]))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Regression.two_digests

/--
info: Cryptix.CertiAkita.V7.Support.Regression.split_pair : ∀ (a b : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Exec.Stark.splitToSponge
      [Cryptix.CertiFRI.Observation.digest a, Cryptix.CertiFRI.Observation.digest b] =
    [Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.absorb [Cryptix.CertiFRI.Observation.digest a],
      Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.squeeze [Cryptix.CertiFRI.Observation.digest b]]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Support.Regression.split_pair

/--
info: 'Cryptix.CertiAkita.V7.Support.Only.bind' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Only.bind

/--
info: 'Cryptix.CertiAkita.V7.Support.chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.chunk

/--
info: 'Cryptix.CertiAkita.V7.Support.hash' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.hash

/--
info: 'Cryptix.CertiAkita.V7.Support.steps' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.steps

/--
info: 'Cryptix.CertiAkita.V7.Support.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.adaptive

/--
info: 'Cryptix.CertiAkita.V7.Support.shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.shard

/--
info: 'Cryptix.CertiAkita.V7.Support.shards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.shards

/--
info: 'Cryptix.CertiAkita.V7.Support.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.batch

/--
info: 'Cryptix.CertiAkita.V7.Support.Only.log' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Only.log

/--
info: 'Cryptix.CertiAkita.V7.Support.Only.trace' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Only.trace

/--
info: 'Cryptix.CertiAkita.V7.Support.Only.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Only.lookup

/--
info: 'Cryptix.CertiAkita.V7.Support.Only.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Only.restrict

/--
info: 'Cryptix.CertiAkita.V7.Support.Only.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Only.compiled

/--
info: 'Cryptix.CertiAkita.V7.Support.in_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.in_domain

/--
info: 'Cryptix.CertiAkita.V7.Support.clean_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.clean_support

/--
info: 'Cryptix.CertiAkita.V7.Support.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.trace

/--
info: 'Cryptix.CertiAkita.V7.Support.logged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.logged

/--
info: 'Cryptix.CertiAkita.V7.Support.accept_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.accept_congr

/--
info: 'Cryptix.CertiAkita.V7.Support.restrict_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.restrict_extend

/--
info: 'Cryptix.CertiAkita.V7.Support.checked_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.checked_congr

/--
info: 'Cryptix.CertiAkita.V7.Support.checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.checked_iff

/--
info: 'Cryptix.CertiAkita.V7.Support.bad_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.bad_iff

/--
info: 'Cryptix.CertiAkita.V7.Support.cell_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.cell_fields

/--
info: 'Cryptix.CertiAkita.V7.Support.resolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.resolve_eq

/--
info: 'Cryptix.CertiAkita.V7.Support.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.recover

/--
info: 'Cryptix.CertiAkita.V7.Support.data_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.data_inj

/--
info: 'Cryptix.CertiAkita.V7.Support.record_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.record_inj

/--
info: 'Cryptix.CertiAkita.V7.Support.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.injective

/--
info: 'Cryptix.CertiAkita.V7.Support.dynamic_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.dynamic_width

/--
info: 'Cryptix.CertiAkita.V7.Support.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.lower_bound

/--
info: 'Cryptix.CertiAkita.V7.Support.dynamic_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.dynamic_min

/--
info: 'Cryptix.CertiAkita.V7.Support.reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.reduced

/--
info: 'Cryptix.CertiAkita.V7.Support.Regression.two_digests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Regression.two_digests

/--
info: 'Cryptix.CertiAkita.V7.Support.Regression.split_pair' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Support.Regression.split_pair
