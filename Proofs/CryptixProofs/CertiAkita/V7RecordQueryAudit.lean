import CryptixProofs.CertiAkita.V7RecordQueries

/-! Terminal quantum recording on every measured depth. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Recovery.Input : Type :=
Cryptix.CertiAkita.V7.Sponge.Attempt × Cryptix.CertiAkita.V7.DrawPins.Header × Cryptix.CertiAkita.V7.DrawPins.Shard
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Input

/--
info: def Cryptix.CertiAkita.V7.Recovery.selected : Option Cryptix.CertiAkita.V7.Sponge.Attempt →
  Option Cryptix.CertiAkita.V7.Recovery.Input :=
fun o => do
  let a ← o
  let h ← a.batch.preamble.headers[0]?
  let π ← a.batch.proofs[0]?
  pure (a, h, π)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.selected

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Program (sys : Cryptix.CertiAkita.V7.System5) (extra n slots : ℕ)
  (e :
    Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) slots ↪
      Cryptix.CertiAkita.V7.WireHash.Right sys extra) :
  Type
number of parameters: 5
fields:
  Cryptix.CertiAkita.V7.Recovery.Program.start : Cryptix.CertiAkita.Qrom.Restriction.Extra e
  Cryptix.CertiAkita.V7.Recovery.Program.path : (Cryptix.CertiAkita.Qrom.Restriction.Extra e →
        Cryptix.CertiAkita.V7.WireHash.Reply) →
      Cryptix.CertiAkita.V7.Recovery.Input →
        Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)
  Cryptix.CertiAkita.V7.Recovery.Program.copied : ∀
      (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply)
      (x : Cryptix.CertiAkita.V7.Recovery.Input),
      Cryptix.CertiAkita.Qrom.Chain.copied (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra) (self.path G x)
  Cryptix.CertiAkita.V7.Recovery.Program.size : ∀
      (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply)
      (x : Cryptix.CertiAkita.V7.Recovery.Input), List.length (self.path G x) = n
  Cryptix.CertiAkita.V7.Recovery.Program.mark : (Cryptix.CertiAkita.Qrom.Restriction.Extra e →
        Cryptix.CertiAkita.V7.WireHash.Reply) →
      List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) → Cryptix.CertiAkita.Qrom.Chain.Row slots → Prop
constructor:
  Cryptix.CertiAkita.V7.Recovery.Program.mk {sys : Cryptix.CertiAkita.V7.System5} {extra n slots : ℕ}
    {e :
      Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) slots ↪
        Cryptix.CertiAkita.V7.WireHash.Right sys extra}
    (start : Cryptix.CertiAkita.Qrom.Restriction.Extra e)
    (path :
      (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) →
        Cryptix.CertiAkita.V7.Recovery.Input →
          Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra))
    (copied :
      ∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply)
        (x : Cryptix.CertiAkita.V7.Recovery.Input),
        Cryptix.CertiAkita.Qrom.Chain.copied (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra) (path G x))
    (size :
      ∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply)
        (x : Cryptix.CertiAkita.V7.Recovery.Input), List.length (path G x) = n)
    (mark :
      (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) →
        List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) → Cryptix.CertiAkita.Qrom.Chain.Row slots → Prop) :
    Cryptix.CertiAkita.V7.Recovery.Program sys extra n slots e
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Program

/--
info: def Cryptix.CertiAkita.V7.Recovery.Program.choose : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra n t : ℕ} →
    {W : Type} →
      {e :
          Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) t ↪
            Cryptix.CertiAkita.V7.WireHash.Right sys extra} →
        Cryptix.CertiAkita.V7.Recovery.Program sys extra n t e →
          (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
            (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) →
              W → Cryptix.CertiAkita.Qrom.Chain.Steps (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) :=
fun {sys} {extra n t} {W} {e} D read G w =>
  match Cryptix.CertiAkita.V7.Recovery.selected (read w) with
  | some x => D.path G x
  | none => List.replicate n (Cryptix.CertiAkita.V7.PrefixChain.put sys extra 0 ByteArray.empty)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Program.choose

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Conditions (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.Recovery.Conditions.one : b.shards = 1
  Cryptix.CertiAkita.V7.Recovery.Conditions.prepared : Cryptix.CertiAkita.V7.Profile.prepared sys b = true
  Cryptix.CertiAkita.V7.Recovery.Conditions.fixed : Cryptix.CertiAkita.V7.FixedKey.check
        (Cryptix.CertiAkita.V7.Profile.capped sys) b =
      true
  Cryptix.CertiAkita.V7.Recovery.Conditions.room : Cryptix.CertiAkita.V7.Recovery.cap sys b ≤
      Cryptix.CertiAkita.V7.WireHash.span sys extra
constructor:
  Cryptix.CertiAkita.V7.Recovery.Conditions.mk {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
    {b : Cryptix.CertiFRI.Stark.BatchBounds} (one : b.shards = 1)
    (prepared : Cryptix.CertiAkita.V7.Profile.prepared sys b = true)
    (fixed : Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true)
    (room : Cryptix.CertiAkita.V7.Recovery.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra) :
    Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Conditions

/--
info: def Cryptix.CertiAkita.V7.Recovery.Conditions.witness : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
                {F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra} →
                  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} →
                    {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} →
                      {π : Cryptix.CertiAkita.V7.DrawPins.Shard} →
                        Cryptix.CertiAkita.V7.PrefixPrice.accepted sys extra b vk outside a
                            (Cryptix.CertiAkita.V7.PrefixChain.world sys extra (Cryptix.CertiAkita.V7.Recovery.target k)
                              G F) →
                          a.batch.preamble.headers[0]? = some hdr →
                            a.batch.proofs[0]? = some π →
                              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} c {F} {a} {hdr} {π} ok hh hp =>
  { F := F, a := a, hdr := hdr, π := π, load := Cryptix.CertiAkita.V7.Recovery.Conditions.witness._proof_1 c ok hh hp,
    yes := Cryptix.CertiAkita.V7.Recovery.Conditions.witness._proof_2 ok, fixed := c.fixed, prepared := c.prepared,
    room := c.room }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Conditions.witness

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.com : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.PrefixPrice.Interpret → Cryptix.CertiAkita.V7.DrawPins.Rows :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u policy =>
  Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy u.a u.full
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.com

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.finalTest : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.PrefixPrice.Interpret → Cryptix.CertiAkita.Qrom.Chain.Row 40 → Prop :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u policy v =>
  (Cryptix.CertiAkita.V7.Recovery.view u.f).test (u.com policy)
    (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta (Cryptix.CertiAkita.V7.Tail.take v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.finalTest

/--
info: def Cryptix.CertiAkita.V7.Recovery.terminal : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                Fin 33 → W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} read k w T =>
  ∃ a hdr π,
    read w = some a ∧
      Cryptix.CertiAkita.V7.PrefixPrice.accepted sys extra b vk outside a T ∧
        a.batch.preamble.headers[0]? = some hdr ∧
          a.batch.proofs[0]? = some π ∧
            (Cryptix.CertiAkita.V7.Recovery.arities sys hdr).length = ↑k ∧
              Cryptix.CertiAkita.V7.PcsPart.located
                (Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
                  (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T) 0 π)
                (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T)
                (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta Cryptix.CertiAkita.V7.PcsPart.Site.queries
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.terminal

/--
info: def Cryptix.CertiAkita.V7.Recovery.queryProgram : (sys : Cryptix.CertiAkita.V7.System5) →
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
    path := fun G x => Cryptix.CertiAkita.V7.Recovery.steps sys extra vk outside k G x.1 x.2.1 x.2.2,
    copied := Cryptix.CertiAkita.V7.Recovery.queryProgram._proof_1 sys extra vk outside k,
    size := Cryptix.CertiAkita.V7.Recovery.queryProgram._proof_2 sys extra vk outside k,
    mark := fun G ms r => ∃ u, (u.AtEnd ∧ u.log = ms) ∧ u.finalTest policy r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.queryProgram

/--
info: @Cryptix.CertiAkita.V7.Recovery.selected_eq : ∀ {o : Option Cryptix.CertiAkita.V7.Sponge.Attempt}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {h : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  o = some a →
    a.batch.preamble.headers[0]? = some h →
      a.batch.proofs[0]? = some π → Cryptix.CertiAkita.V7.Recovery.selected o = some (a, h, π)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.selected_eq

/--
info: @Cryptix.CertiAkita.V7.Recovery.unique_cost : ∀ {Y Z : Type} [inst : Fintype Z] {ε : ℝ} (D : Y → Prop)
  (test : Y → Z → Prop),
  0 ≤ ε →
    (∀ (u : Y), D u → Cryptix.CertiFRI.Oracle.FractionLE (test u) ε) →
      (∀ (u v : Y), D u → D v → test u = test v) → Cryptix.CertiFRI.Oracle.FractionLE (fun x => ∃ u, D u ∧ test u x) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.unique_cost

/--
info: @Cryptix.CertiAkita.V7.Recovery.Program.choose_length : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra n t : ℕ}
  {W : Type}
  {e :
    Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) t ↪
      Cryptix.CertiAkita.V7.WireHash.Right sys extra}
  (D : Cryptix.CertiAkita.V7.Recovery.Program sys extra n t e) (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
  (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) (w : W),
  List.length (D.choose read G w) = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Program.choose_length

/--
info: @Cryptix.CertiAkita.V7.Recovery.Program.choose_copied : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra n t : ℕ}
  {W : Type}
  {e :
    Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) t ↪
      Cryptix.CertiAkita.V7.WireHash.Right sys extra}
  (D : Cryptix.CertiAkita.V7.Recovery.Program sys extra n t e) (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
  (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) (w : W),
  Cryptix.CertiAkita.Qrom.Chain.copied (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra) (D.choose read G w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Program.choose_copied

/--
info: @Cryptix.CertiAkita.V7.Recovery.Program.bound : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra n t : ℕ} {W : Type}
  {e :
    Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) t ↪
      Cryptix.CertiAkita.V7.WireHash.Right sys extra}
  (D : Cryptix.CertiAkita.V7.Recovery.Program sys extra n t e) (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
  [inst : Fintype W] {ε : ℝ},
  0 ≤ ε →
    (∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply)
        (ms : List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)),
        Cryptix.CertiFRI.Oracle.FractionLE (D.mark G ms) ε) →
      ∀ (P : W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop),
        (∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply)
            (F :
              Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) t →
                Cryptix.CertiAkita.V7.WireHash.Reply)
            (w : W),
            P w (Cryptix.CertiAkita.Qrom.Restriction.merge e G F) →
              ∃ x,
                Cryptix.CertiAkita.V7.Recovery.selected (read w) = some x ∧
                  have p := Cryptix.CertiAkita.Qrom.Chain.book F (D.path G x) [] (G D.start);
                  D.mark G p.1 fun i => F (Sum.inr (((), p.2), i))) →
          ∀
            (M :
              Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
                Cryptix.CertiAkita.V7.WireHash.Reply W)
            (Q : ℕ),
            Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q P ≤
              Cryptix.CertiAkita.Qrom.Chain.price Q (n + 1) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Program.bound

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.final_price : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  sys.fri.numQueries = 187 →
    Cryptix.CertiFRI.Oracle.FractionLE (u.finalTest policy) Cryptix.CertiAkita.V7.Schedule.terminalRate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.final_price

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.final_hit : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  sys.fri.numQueries = 187 →
    u.AtEnd →
      Cryptix.CertiAkita.V7.PcsPart.located u.f (u.com policy)
          (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta Cryptix.CertiAkita.V7.PcsPart.Site.queries →
        u.finalTest policy fun i => u.F (Sum.inr (((), u.F (Sum.inl u.endKey)), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.final_hit

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.final_unique : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
  (v : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.AtEnd → v.AtEnd → u.log = v.log → u.finalTest policy = v.finalTest policy
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.final_unique

/--
info: Cryptix.CertiAkita.V7.Recovery.query_rare : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  sys.fri.numQueries = 187 →
    ∀ (k : Fin 33) (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k))
      (ms : List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)),
      Cryptix.CertiFRI.Oracle.FractionLE
        ((Cryptix.CertiAkita.V7.Recovery.queryProgram sys extra b vk outside policy k).mark G ms)
        Cryptix.CertiAkita.V7.Schedule.terminalRate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.query_rare

/--
info: Cryptix.CertiAkita.V7.Recovery.query_branch : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    sys.fri.numQueries = 187 →
      ∀ (k : Fin 33) [inst : Fintype W]
        (M :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.V7.Recovery.terminal sys extra b vk outside policy read k) ≤
          Cryptix.CertiAkita.Qrom.Chain.price Q (7 + ↑k + 1) Cryptix.CertiAkita.V7.Schedule.terminalRate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.query_branch

/--
info: Cryptix.CertiAkita.V7.Recovery.partition : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
      Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read Cryptix.CertiAkita.V7.PcsPart.Site.queries w
          T →
        ∃ k, Cryptix.CertiAkita.V7.Recovery.terminal sys extra b vk outside policy read k w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.partition

/--
info: Cryptix.CertiAkita.V7.Recovery.queries : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    sys.fri.numQueries = 187 →
      ∀ {Q N : ℕ},
        Q + 101 ≤ N →
          N ≤ 2 ^ 64 →
            Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk outside policy Q
              Cryptix.CertiAkita.V7.PcsPart.Site.queries (13 / 256 * Cryptix.CertiAkita.V7.WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.queries

/--
info: 'Cryptix.CertiAkita.V7.Recovery.selected_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.selected_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.unique_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.unique_cost

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Program.choose_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Program.choose_length

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Program.choose_copied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Program.choose_copied

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Program.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Program.bound

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.final_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.final_price

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.final_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.final_hit

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.final_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.final_unique

/--
info: 'Cryptix.CertiAkita.V7.Recovery.query_rare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.query_rare

/--
info: 'Cryptix.CertiAkita.V7.Recovery.query_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.query_branch

/--
info: 'Cryptix.CertiAkita.V7.Recovery.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.partition

/--
info: 'Cryptix.CertiAkita.V7.Recovery.queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.queries
