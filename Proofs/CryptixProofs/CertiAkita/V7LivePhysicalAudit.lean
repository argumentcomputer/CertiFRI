import CryptixProofs.CertiAkita.V7LivePhysical

/-! Mutable tests in scalar physical experiments. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LiveRows.Address : Type → Type → ℕ → Type :=
fun A M k => A ⊕ Cryptix.CertiAkita.Qrom.Chain.Address M k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Address

/--
info: def Cryptix.CertiAkita.V7.LiveRows.lane : {A M : Type} →
  {k : ℕ} → Cryptix.CertiAkita.V7.LiveRows.Address A M k ↪ Cryptix.CertiAkita.Qrom.LiveChain.Domain A M × Fin (k + 1) :=
fun {A M} {k} =>
  {
    toFun := fun x =>
      match x with
      | Sum.inl a => (Sum.inl a, 0)
      | Sum.inr (Sum.inl m) => (Sum.inr (Sum.inl m), 0)
      | Sum.inr (Sum.inr (j, i)) => (Sum.inr (Sum.inr j), i),
    inj' := Cryptix.CertiAkita.V7.LiveRows.lane._proof_2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.lane

/--
info: def Cryptix.CertiAkita.V7.LiveRows.scalar : {A M : Type} →
  {k : ℕ} →
    (Cryptix.CertiAkita.Qrom.LiveChain.Domain A M → Cryptix.CertiAkita.Qrom.Chain.Row k) →
      Cryptix.CertiAkita.V7.LiveRows.Address A M k → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun {A M} {k} H => Function.uncurry H ∘ ⇑Cryptix.CertiAkita.V7.LiveRows.lane
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.scalar

/--
info: def Cryptix.CertiAkita.V7.LiveRows.price : ℕ → ℕ → ℝ → ℝ :=
fun Q V ε =>
  have N := Q + 1 + V;
  max (8 * Cryptix.CertiAkita.V7.LiveRows.enter N ε) (20 * Cryptix.CertiAkita.V7.LiveRows.leave N) * ↑N ^ 2 +
    2 * ↑V / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.price

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LiveRows.MerkleKey : Cryptix.CertiAkita.V7.System5 → ℕ → Type :=
fun sys extra => { q // (Cryptix.CertiAkita.V7.RowLog.key q).2.size ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.MerkleKey

/--
info: def Cryptix.CertiAkita.V7.LiveRows.label : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra ↪ Cryptix.CertiAkita.V7.RowLog.Query :=
fun sys extra => { toFun := Subtype.val, inj' := Cryptix.CertiAkita.V7.LiveRows.label._proof_1 sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.label

/--
info: def Cryptix.CertiAkita.V7.LiveRows.tree : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra ↪ Cryptix.CertiAkita.V7.WireHash.Right sys extra :=
fun sys extra =>
  {
    toFun := fun q =>
      Cryptix.CertiAkita.V7.WireHash.rest (Cryptix.CertiAkita.V7.Profile.capped sys) extra (Sum.inl ↑q)
        (Cryptix.CertiAkita.V7.LiveRows.tree._proof_1 sys extra q),
    inj' := Cryptix.CertiAkita.V7.LiveRows.tree._proof_2 sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.tree

/--
info: structure Cryptix.CertiAkita.V7.LiveRows.Selection (sys : Cryptix.CertiAkita.V7.System5) (extra k : ℕ) : Type
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.LiveRows.Selection.inputs : Cryptix.CertiAkita.Qrom.Chain.Address
        (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k ↪
      Cryptix.CertiAkita.V7.WireHash.Right sys extra
  Cryptix.CertiAkita.V7.LiveRows.Selection.labelAt : ∀
      (x : Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k),
      ∃ t, ↑↑(self.inputs x) = Cryptix.CertiAkita.V7.Physical.initialized t
  Cryptix.CertiAkita.V7.LiveRows.Selection.seed : Cryptix.CertiAkita.Qrom.Restriction.Extra self.inputs
  Cryptix.CertiAkita.V7.LiveRows.Selection.init : ∃ t, ↑↑↑self.seed = Cryptix.CertiAkita.V7.Physical.initialized t
constructor:
  Cryptix.CertiAkita.V7.LiveRows.Selection.mk {sys : Cryptix.CertiAkita.V7.System5} {extra k : ℕ}
    (inputs :
      Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k ↪
        Cryptix.CertiAkita.V7.WireHash.Right sys extra)
    (labelAt :
      ∀ (x : Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k),
        ∃ t, ↑↑(inputs x) = Cryptix.CertiAkita.V7.Physical.initialized t)
    (seed : Cryptix.CertiAkita.Qrom.Restriction.Extra inputs)
    (init : ∃ t, ↑↑↑seed = Cryptix.CertiAkita.V7.Physical.initialized t) :
    Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Selection

/--
info: def Cryptix.CertiAkita.V7.LiveRows.fields : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → UInt64 → Cryptix.CertiAkita.V7.LiveRows.Selection sys extra 40 :=
fun sys extra r =>
  { inputs := Cryptix.CertiAkita.V7.PrefixChain.embed sys extra r,
    labelAt := Cryptix.CertiAkita.V7.LiveRows.fields._proof_1 sys extra r,
    seed := Cryptix.CertiAkita.V7.PrefixChain.seed sys extra r,
    init := Cryptix.CertiAkita.V7.LiveRows.fields._proof_2 sys extra r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.fields

/--
info: def Cryptix.CertiAkita.V7.LiveRows.wide : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → Cryptix.CertiAkita.V7.LiveRows.Selection sys extra 1279 :=
fun sys extra =>
  { inputs := Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra,
    labelAt := Cryptix.CertiAkita.V7.LiveRows.wide._proof_1 sys extra,
    seed := Cryptix.CertiAkita.V7.Recovery.Wide.seed sys extra,
    init := Cryptix.CertiAkita.V7.LiveRows.wide._proof_2 sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.wide

/--
info: def Cryptix.CertiAkita.V7.LiveRows.Selection.joint : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra k : ℕ} →
    Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k →
      Cryptix.CertiAkita.V7.LiveRows.Address (Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra)
          (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k ↪
        Cryptix.CertiAkita.V7.WireHash.Right sys extra :=
fun {sys} {extra k} s =>
  { toFun := Sum.elim ⇑(Cryptix.CertiAkita.V7.LiveRows.tree sys extra) ⇑s.inputs,
    inj' := Cryptix.CertiAkita.V7.LiveRows.Selection.joint._proof_1 s }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Selection.joint

/--
info: def Cryptix.CertiAkita.V7.LiveRows.Selection.outside : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra k : ℕ} →
    (s : Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k) → Cryptix.CertiAkita.Qrom.Restriction.Extra s.joint :=
fun {sys} {extra k} s => ⟨↑s.seed, Cryptix.CertiAkita.V7.LiveRows.Selection.outside._proof_1 s⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Selection.outside

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LiveRows.Selection.Other : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra k : ℕ} → Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k → Type :=
fun {sys} {extra k} s => Cryptix.CertiAkita.Qrom.Restriction.Extra s.joint → Cryptix.CertiAkita.V7.WireHash.Reply
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Selection.Other

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LiveRows.Selection.Comp : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra k : ℕ} → Type → Type :=
fun {sys} {extra k} α => Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiAkita.Qrom.Chain.Row k) α
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Selection.Comp

/--
info: def Cryptix.CertiAkita.V7.LiveRows.interpretation : Cryptix.CertiAkita.V7.DrawPins.Rows →
  Cryptix.CertiAkita.V7.PrefixPrice.Interpret :=
fun c x x_1 => c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.interpretation

/--
info: def Cryptix.CertiAkita.V7.LiveRows.tensor : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra →
            Cryptix.CertiAkita.V7.DrawPins.Rows →
              List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) →
                Cryptix.CertiAkita.Qrom.Chain.Row 1279 → Prop :=
fun sys extra b vk outside G c =>
  (Cryptix.CertiAkita.V7.Recovery.tensorProgram sys extra b vk outside
        (Cryptix.CertiAkita.V7.LiveRows.interpretation c)).mark
    G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.tensor

/--
info: def Cryptix.CertiAkita.V7.LiveRows.fold : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          (i : Fin 33) →
            Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target i) →
              Cryptix.CertiAkita.V7.DrawPins.Rows →
                List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) →
                  Cryptix.CertiAkita.Qrom.Chain.Row 40 → Prop :=
fun sys extra b vk outside i G c =>
  (Cryptix.CertiAkita.V7.Recovery.foldProgram sys extra b vk outside (Cryptix.CertiAkita.V7.LiveRows.interpretation c)
        i).mark
    G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.fold

/--
info: def Cryptix.CertiAkita.V7.LiveRows.terminal : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          (i : Fin 33) →
            Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target i) →
              Cryptix.CertiAkita.V7.DrawPins.Rows →
                List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) →
                  Cryptix.CertiAkita.Qrom.Chain.Row 40 → Prop :=
fun sys extra b vk outside i G c =>
  (Cryptix.CertiAkita.V7.Recovery.queryProgram sys extra b vk outside (Cryptix.CertiAkita.V7.LiveRows.interpretation c)
        i).mark
    G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.terminal

/--
info: @Cryptix.CertiAkita.V7.LiveRows.scalar_bound : ∀ {A M W : Type} [inst : Fintype A] [inst_1 : Fintype M]
  [inst_2 : Fintype W] [inst_3 : DecidableEq A] [inst_4 : DecidableEq M] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (prev : M → Cryptix.CertiAkita.V7.WireHash.Reply) (n : ℕ)
  (test : Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  {roots : M → List Cryptix.CertiFRI.P3.Digest64} {ε : ℝ},
  Cryptix.CertiAkita.V7.LiveRows.Certified test roots ε →
    ∀ {α : Type} (comp : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiAkita.Qrom.Chain.Row k) α)
      (P : W → (Cryptix.CertiAkita.V7.LiveRows.Address A M k → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop)
      (B :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.LiveRows.Address A M k)
          Cryptix.CertiAkita.V7.WireHash.Reply W)
      (Q V : ℕ),
      (∀ (w : W), (comp w).QueryBound V) →
        Cryptix.CertiAkita.Qrom.witnesses comp (fun w H => P w (Cryptix.CertiAkita.V7.LiveRows.scalar H))
            (Cryptix.CertiAkita.V7.LiveRows.bad label prev n test) →
          Cryptix.CertiAkita.Qrom.probability B Cryptix.CertiAkita.Qrom.xor Q P ≤
            Cryptix.CertiAkita.V7.LiveRows.price Q V ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.scalar_bound

/--
info: @Cryptix.CertiAkita.V7.LiveRows.Selection.disjoint : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra k : ℕ}
  (s : Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k)
  (x : Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k)
  (q : Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra),
  (Cryptix.CertiAkita.V7.LiveRows.tree sys extra) q ≠ s.inputs x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.Selection.disjoint

/--
info: @Cryptix.CertiAkita.V7.LiveRows.Selection.tree_read : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra k : ℕ}
  (s : Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k) (G : s.Other)
  (F :
    Cryptix.CertiAkita.V7.LiveRows.Address (Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra)
        (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k →
      Cryptix.CertiAkita.V7.WireHash.Reply)
  (q : Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra),
  Cryptix.CertiAkita.Qrom.Restriction.merge s.joint G F ((Cryptix.CertiAkita.V7.LiveRows.tree sys extra) q) =
    F (Sum.inl q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.Selection.tree_read

/--
info: @Cryptix.CertiAkita.V7.LiveRows.Selection.chain_read : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra k : ℕ}
  (s : Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k) (G : s.Other)
  (F :
    Cryptix.CertiAkita.V7.LiveRows.Address (Cryptix.CertiAkita.V7.LiveRows.MerkleKey sys extra)
        (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k →
      Cryptix.CertiAkita.V7.WireHash.Reply)
  (x : Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) k),
  Cryptix.CertiAkita.Qrom.Restriction.merge s.joint G F (s.inputs x) = F (Sum.inr x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.Selection.chain_read

/--
info: Cryptix.CertiAkita.V7.LiveRows.tensor_cert : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra),
  Cryptix.CertiAkita.V7.LiveRows.Certified (Cryptix.CertiAkita.V7.LiveRows.tensor sys extra b vk outside G)
    (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk)
    (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.tensor_cert

/--
info: Cryptix.CertiAkita.V7.LiveRows.fold_cert : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (i : Fin 33)
  (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target i)),
  Cryptix.CertiAkita.V7.LiveRows.Certified (Cryptix.CertiAkita.V7.LiveRows.fold sys extra b vk outside i G)
    (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk)
    (Cryptix.CertiAkita.V7.RecoverPrice.foldRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.fold_cert

/--
info: Cryptix.CertiAkita.V7.LiveRows.terminal_cert : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  sys.fri.numQueries = 187 →
    ∀ (i : Fin 33) (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target i)),
      Cryptix.CertiAkita.V7.LiveRows.Certified (Cryptix.CertiAkita.V7.LiveRows.terminal sys extra b vk outside i G)
        (Cryptix.CertiAkita.V7.RowLink.refs sys extra vk) Cryptix.CertiAkita.V7.Schedule.terminalRate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.terminal_cert

/--
info: @Cryptix.CertiAkita.V7.LiveRows.step_cost : ∀ {ε : ℝ} (m : ℕ),
  0 ≤ ε →
    max (8 * Cryptix.CertiAkita.V7.LiveRows.enter m ε) (20 * Cryptix.CertiAkita.V7.LiveRows.leave m) ≤
      8 * ε + 80 * ↑m / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.step_cost

/--
info: @Cryptix.CertiAkita.V7.LiveRows.estimate : ∀ {Q V N : ℕ} {ε : ℝ},
  0 ≤ ε →
    Q + 1 + V ≤ N →
      N ≤ 2 ^ 64 →
        Cryptix.CertiAkita.V7.LiveRows.price Q V ε ≤
          (8 * 2 ^ 256 * ε + 1 / 2 ^ 184) * Cryptix.CertiAkita.V7.WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.estimate

/--
info: @Cryptix.CertiAkita.V7.LiveRows.joint_bound : ∀ {A M X W α : Type} [inst : Fintype A] [Fintype M] [inst_2 : Fintype X]
  [inst_3 : Fintype W] [DecidableEq A] [DecidableEq M] [inst_6 : DecidableEq X] {k : ℕ}
  (e : Cryptix.CertiAkita.V7.LiveRows.Address A M k ↪ X) (z : Cryptix.CertiAkita.Qrom.Restriction.Extra e)
  (labels : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (prior : M → Cryptix.CertiAkita.V7.WireHash.Reply) (n : ℕ)
  (test :
    (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) →
      Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  {roots : M → List Cryptix.CertiFRI.P3.Digest64} {ε : ℝ},
  (∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply),
      Cryptix.CertiAkita.V7.LiveRows.Certified (test G) roots ε) →
    ∀
      (record :
        (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) →
          W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiAkita.Qrom.Chain.Row k) α)
      (P : W → (X → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop)
      (B : Cryptix.CertiAkita.Qrom.Prover X Cryptix.CertiAkita.V7.WireHash.Reply W) (Q V : ℕ),
      (∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply) (w : W),
          (record G w).QueryBound V) →
        (∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiAkita.V7.WireHash.Reply),
            Cryptix.CertiAkita.Qrom.witnesses (record G)
              (fun w H => P w (Cryptix.CertiAkita.Qrom.Restriction.merge e G (Cryptix.CertiAkita.V7.LiveRows.scalar H)))
              (Cryptix.CertiAkita.V7.LiveRows.bad labels prior n (test G))) →
          Cryptix.CertiAkita.Qrom.probability B Cryptix.CertiAkita.Qrom.xor Q P ≤
            Cryptix.CertiAkita.V7.LiveRows.price Q V ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.joint_bound

/--
info: @Cryptix.CertiAkita.V7.LiveRows.Selection.measured : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra k : ℕ}
  (s : Cryptix.CertiAkita.V7.LiveRows.Selection sys extra k) {W α : Type} [inst : Fintype W] (n : ℕ)
  (test :
    s.Other →
      Cryptix.CertiAkita.V7.DrawPins.Rows →
        List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  {roots : Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra → List Cryptix.CertiFRI.P3.Digest64} {ε : ℝ},
  (∀ (G : s.Other), Cryptix.CertiAkita.V7.LiveRows.Certified (test G) roots ε) →
    ∀ (record : s.Other → W → Cryptix.CertiAkita.V7.LiveRows.Selection.Comp α)
      (P : W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop)
      (B :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
          Cryptix.CertiAkita.V7.WireHash.Reply W)
      (Q V : ℕ),
      (∀ (G : s.Other) (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (record G w) V) →
        (∀ (G : s.Other),
            Cryptix.CertiAkita.Qrom.witnesses (record G)
              (fun w H =>
                P w (Cryptix.CertiAkita.Qrom.Restriction.merge s.joint G (Cryptix.CertiAkita.V7.LiveRows.scalar H)))
              (Cryptix.CertiAkita.V7.LiveRows.bad (Cryptix.CertiAkita.V7.LiveRows.label sys extra)
                (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra) n (test G))) →
          Cryptix.CertiAkita.Qrom.probability B Cryptix.CertiAkita.Qrom.xor Q P ≤
            Cryptix.CertiAkita.V7.LiveRows.price Q V ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.Selection.measured

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.scalar_bound

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.Selection.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.Selection.disjoint

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.Selection.tree_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.Selection.tree_read

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.Selection.chain_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.Selection.chain_read

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.tensor_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.tensor_cert

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.fold_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.fold_cert

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.terminal_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.terminal_cert

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.step_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.step_cost

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.estimate

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.joint_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.joint_bound

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.Selection.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.Selection.measured
