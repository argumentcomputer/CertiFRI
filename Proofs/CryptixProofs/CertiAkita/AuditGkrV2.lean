import CryptixProofs.CertiAkita.OuterV2Pinned
import CryptixProofs.CertiAkita.OuterV2Honest
import CryptixProofs.CertiAkita.OuterV2Cost
import CryptixProofs.CertiAkita.OuterV2Fast

/-!
# Statement locks for indexed GKR

Keep the exact probability experiment, authentication residual and
public pinned byte claim visible. The deterministic verifier theorem
and the ideal-oracle theorem quantify over different hash settings.
-/

open Cryptix.CertiAkita.OuterGkr.V2

/--
info: def Cryptix.CertiAkita.OuterGkr.V2.Matches : Tables → Cryptix.CertiAkita.OuterGkr.Context → ℕ → ByteArray → Prop :=
fun t ctx bits proof =>
  ∃ den,
    proof.extract 0 32 = den.encode ∧
      Cryptix.CertiAkita.OuterLogUp.boundary? ctx.alpha ctx.beta ctx.publicEntries den = some (root bits (t ctx.anchor))
-/
#guard_msgs (whitespace := lax) in
#print Matches

/--
info: def Cryptix.CertiAkita.OuterGkr.V2.FalseLeaf : Tables →
  Cryptix.CertiAkita.OuterGkr.Context → ℕ → ByteArray → Oracle → (Cryptix.CertiAkita.OuterGkr.State → Bool) → Prop :=
fun t ctx bits proof H check =>
  ∃ out,
    replayWith H ctx bits proof = some out ∧
      check out = true ∧ out.node ≠ Cryptix.CertiAkita.OuterGkr.evaluate out.point (t ctx.anchor)
-/
#guard_msgs (whitespace := lax) in
#print FalseLeaf

/--
info: def Cryptix.CertiAkita.OuterGkr.V2.LogUpOK : Cryptix.CertiAkita.OuterGkr.Context →
  ℕ → Array (List Cryptix.CertiAkita.OuterLogUp.Entry) → ByteArray → Prop :=
fun ctx bits groups proof =>
  ∃ den,
    Cryptix.CertiAkita.Fp128.Ext.read? proof 0 = some den ∧
      Cryptix.CertiAkita.OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true
-/
#guard_msgs (whitespace := lax) in
#print LogUpOK

/--
info: def Cryptix.CertiAkita.OuterGkr.V2.Pinned.verifyWith : Oracle → ByteArray → Bool :=
fun H bs =>
  if (bs.size != 32 + byteSize 5) = true then false
  else
    Option.any (fun v => verifyTableWith H (Pinned.ctx v) 5 Pinned.groups (Pinned.body bs))
      (Cryptix.CertiAkita.Fp128.Ext.read? bs 0)
-/
#guard_msgs (whitespace := lax) in
#print Pinned.verifyWith

/--
info: def Cryptix.CertiAkita.OuterGkr.V2.Pinned.header : ByteArray :=
(Cryptix.CertiAkita.Fp128.Ext.embed 6).encode ++ Pinned.honestDen.encode
-/
#guard_msgs (whitespace := lax) in
#print Pinned.header

/--
info: @Key.input_injective : ∀ {x y : Key}, x.input = y.input → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Key.input_injective

/--
info: parse_iff : ∀ (fan : Cryptix.CertiAkita.OuterGkr.Fan) (n : ℕ) (b : ByteArray) (x : Packet fan),
  parse? fan n b = some x ↔
    b.size = layerSize fan n ∧
      x.chain.size = n * fan.stage.size ∧ (fan = Cryptix.CertiAkita.OuterGkr.Fan.two → x.hi = zeroNonce) ∧ b = x.encode
-/
#guard_msgs (whitespace := lax) in
#check @parse_iff

/--
info: program_run : ∀ (H : Oracle) (ctx : Cryptix.CertiAkita.OuterGkr.Context) (bits : ℕ) (proof : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (program ctx bits proof) = replayWith H ctx bits proof
-/
#guard_msgs (whitespace := lax) in
#check @program_run

/--
info: program_cost : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) (bits : ℕ) (proof : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (program ctx bits proof) (queries bits)
-/
#guard_msgs (whitespace := lax) in
#check @program_cost

/--
info: mark_rate : ∀ (t : Tables) (k : Key), Cryptix.CertiFRI.Oracle.FractionLE (mark t k) (5 / 2 ^ 268)
-/
#guard_msgs (whitespace := lax) in
#check @mark_rate

/--
info: @recover_boundary : ∀ {t : Tables} {H : Oracle} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {bits : ℕ}
  {proof : ByteArray} {out : Cryptix.CertiAkita.OuterGkr.State},
  Clean t H (program ctx bits proof) →
    replayWith H ctx bits proof = some out →
      out.node = Cryptix.CertiAkita.OuterGkr.evaluate out.point (t ctx.anchor) →
        ∃ den,
          proof.extract 0 32 = den.encode ∧
            Cryptix.CertiAkita.OuterLogUp.boundary? ctx.alpha ctx.beta ctx.publicEntries den =
              some (root bits (t ctx.anchor))
-/
#guard_msgs (whitespace := lax) in
#check @recover_boundary

/--
info: @verify_reduction : ∀ {W : Type} [inst : Fintype W] (t : Tables) (bits : ℕ)
  (ctx : W → Cryptix.CertiAkita.OuterGkr.Context) (proof : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Key Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (check : W → Oracle → Cryptix.CertiAkita.OuterGkr.State → Bool),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      ¬Matches t (ctx w) bits (proof w) ∧ verifyWith H (ctx w) bits (proof w) (check w H) = true) ≤
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        FalseLeaf t (ctx w) bits (proof w) H (check w H)) +
      (↑(Q + 1 + queries bits) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @verify_reduction

/--
info: @table_bound_128 : ∀ {W : Type} [inst : Fintype W] (t : Tables) (bits : ℕ)
  (ctx : W → Cryptix.CertiAkita.OuterGkr.Context) (proof : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Key Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (groups : W → Array (List Cryptix.CertiAkita.OuterLogUp.Entry)),
  (∀ (w : W), leaves (ctx w) (groups w) = t (ctx w).anchor) →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        verifyTableWith H (ctx w) bits (groups w) (proof w) = true ∧ ¬LogUpOK (ctx w) bits (groups w) (proof w)) ≤
      (↑(Q + 1 + queries bits) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @table_bound_128

/--
info: @fixed_table_64 : ∀ {W : Type} [inst : Fintype W] (bits : ℕ) (proof : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Key Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (c : Cryptix.CertiAkita.OuterGkr.Context) (groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)),
  Q + 1 + queries bits ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        verifyTableWith H c bits groups (proof w) = true ∧ ¬LogUpOK c bits groups (proof w)) ≤
      1 / 2 ^ 133
-/
#guard_msgs (whitespace := lax) in
#check @fixed_table_64

/--
info: Pinned.table_iff : ∀ (v den : Cryptix.CertiAkita.Fp128.Ext),
  Cryptix.CertiAkita.OuterLogUp.verify (Pinned.ctx v).alpha (Pinned.ctx v).beta 5 Pinned.groups
        (Pinned.ctx v).publicEntries den =
      true ↔
    v = Cryptix.CertiAkita.Fp128.Ext.embed 6 ∧ den = Pinned.honestDen
-/
#guard_msgs (whitespace := lax) in
#check @Pinned.table_iff

/--
info: Pinned.accepts : ∀ (bs : ByteArray),
  Pinned.verify bs = true →
    bs.size = 1392 ∧
      ∃ v out,
        bs.extract 0 32 = v.encode ∧
          replay? (Pinned.ctx v) 5 (Pinned.body bs) = some out ∧
            out.point.length = 5 ∧
              out.node =
                Cryptix.CertiAkita.OuterGkr.evaluate out.point
                  (Cryptix.CertiAkita.OuterGkr.lookup
                    (Array.map (Cryptix.CertiAkita.OuterLogUp.group (Pinned.ctx v).alpha (Pinned.ctx v).beta)
                      Pinned.groups))
-/
#guard_msgs (whitespace := lax) in
#check @Pinned.accepts

/--
info: @Pinned.false_header_128 : ∀ {W : Type} [inst : Fintype W] (stdin : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Key Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Pinned.verifyWith H (stdin w) = true ∧ (stdin w).extract 0 64 ≠ Pinned.header) ≤
    (↑(Q + 13) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @Pinned.false_header_128

/--
info: @Pinned.false_header_64 : ∀ {W : Type} [inst : Fintype W] (stdin : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Key Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 13 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Pinned.verifyWith H (stdin w) = true ∧ (stdin w).extract 0 64 ≠ Pinned.header) ≤
      1 / 2 ^ 133
-/
#guard_msgs (whitespace := lax) in
#check @Pinned.false_header_64

/--
info: @Cost.exact_lengths : ∀ {H : Oracle} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {bits : ℕ} {b : ByteArray}
  {out : Cryptix.CertiAkita.OuterGkr.State},
  replayWith H ctx bits b = some out → Cost.lengths H (program ctx bits b) = Cost.schedule bits
-/
#guard_msgs (whitespace := lax) in
#check @Cost.exact_lengths

/--
info: @Cost.exact_compressions : ∀ {H : Oracle} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {bits : ℕ} {b : ByteArray}
  {out : Cryptix.CertiAkita.OuterGkr.State},
  replayWith H ctx bits b = some out →
    (List.map
          (fun kd =>
            (Cryptix.CertiAkita.OuterBlake.Hash.trace (Cryptix.CertiBlake2b.initState512 ByteArray.empty personal)
                kd.1.input).length)
          (Cryptix.CertiAkita.OracleReplay.trace H (program ctx bits b))).sum =
      Cost.compressions bits
-/
#guard_msgs (whitespace := lax) in
#check @Cost.exact_compressions

/--
info: Cost.wire_overhead : ∀ (bits : ℕ),
  byteSize bits = Cryptix.CertiAkita.OuterGkr.byteSize bits + 12 * (bits / 2) + 8 * (bits % 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cost.wire_overhead

/--
info: @Prover.chain_replay : ∀ {l : Layer} {tries : ℕ} {anchor : Cryptix.CertiBlake2b.Digest64}
  {lam : Cryptix.CertiAkita.Fp128.Ext} {node : Cryptix.CertiAkita.OuterLogUp.Node}
  {table : Array Cryptix.CertiAkita.OuterLogUp.Node} {chain : Cryptix.CertiAkita.OuterRound.Claim}
  {out : Cryptix.CertiAkita.OuterRound.Result},
  Prover.chain? l tries anchor lam node table = some (chain, out) →
    chain.anchor = anchor ∧
      chain.initial = Cryptix.CertiAkita.OuterLogUp.mix lam node ∧
        chain.proof.size = l.n * l.fan.stage.size ∧ (chain.replayWith fun k => (Key.sc l lam k).blake) = some out
-/
#guard_msgs (whitespace := lax) in
#check @Prover.chain_replay

/--
info: @Prover.generate_replay : ∀ {ctx : Cryptix.CertiAkita.OuterGkr.Context} {bits tries : ℕ}
  {groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)} {proof : ByteArray}
  {out : Cryptix.CertiAkita.OuterGkr.State},
  Prover.generate? ctx bits tries groups = some (proof, out) → replay? ctx bits proof = some out
-/
#guard_msgs (whitespace := lax) in
#check @Prover.generate_replay

/--
info: @Prover.generate_logup : ∀ {ctx : Cryptix.CertiAkita.OuterGkr.Context} {bits tries : ℕ}
  {groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)} {proof : ByteArray}
  {out : Cryptix.CertiAkita.OuterGkr.State},
  Prover.generate? ctx bits tries groups = some (proof, out) →
    ∃ den,
      proof.extract 0 32 = den.encode ∧
        Cryptix.CertiAkita.OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true
-/
#guard_msgs (whitespace := lax) in
#check @Prover.generate_logup

/--
info: @Prover.generate_verifyTable : ∀ {ctx : Cryptix.CertiAkita.OuterGkr.Context} {bits tries : ℕ}
  {groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)} {proof : ByteArray}
  {out : Cryptix.CertiAkita.OuterGkr.State},
  Prover.generate? ctx bits tries groups = some (proof, out) → verifyTable ctx bits groups proof = true
-/
#guard_msgs (whitespace := lax) in
#check @Prover.generate_verifyTable

/--
info: Prover.self_check_eq : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) (bits tries : ℕ)
  (groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)),
  prove? ctx bits tries groups = Prover.generate? ctx bits tries groups
-/
#guard_msgs (whitespace := lax) in
#check @Prover.self_check_eq

/--
info: Cache.prove_eq : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) (bits tries : ℕ)
  (groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)),
  Cache.prove? ctx bits tries groups = prove? ctx bits tries groups
-/
#guard_msgs (whitespace := lax) in
#check @Cache.prove_eq

/--
info: Cache.generate_eq : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) (bits tries : ℕ)
  (groups : Array (List Cryptix.CertiAkita.OuterLogUp.Entry)),
  Prover.generateBy (Prover.layerBy Cache.chain?) ctx bits tries groups = prove? ctx bits tries groups
-/
#guard_msgs (whitespace := lax) in
#check @Cache.generate_eq

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Key.input_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Key.input_injective

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parse_iff

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.program_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms program_run

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.program_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms program_cost

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.mark_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mark_rate

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.recover_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover_boundary

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.verify_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_reduction

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.table_bound_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms table_bound_128

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.fixed_table_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_table_64

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Pinned.table_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pinned.table_iff

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Pinned.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pinned.accepts

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Pinned.false_header_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pinned.false_header_128

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Pinned.false_header_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pinned.false_header_64

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Cost.exact_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cost.exact_lengths

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Cost.exact_compressions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cost.exact_compressions

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Cost.wire_overhead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cost.wire_overhead

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Prover.chain_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.chain_replay

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Prover.generate_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.generate_replay

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Prover.generate_logup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.generate_logup

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Prover.generate_verifyTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.generate_verifyTable

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Prover.self_check_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.self_check_eq

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Cache.prove_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cache.prove_eq

/--
info: 'Cryptix.CertiAkita.OuterGkr.V2.Cache.generate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cache.generate_eq
