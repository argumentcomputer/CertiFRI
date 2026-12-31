import CryptixProofs.CertiAkita.OuterDense
import CryptixProofs.CertiAkita.OuterPinned
import CryptixProofs.CertiAkita.OuterGkrSecurity
import CryptixProofs.CertiAkita.OuterGoldilocks
import CryptixProofs.CertiAkita.Shallow
import CryptixProofs.CertiAkita.OuterHash

/-!
# Statement locks for the quadratic components

The adaptive bound covers one sum-check chain. The GKR reduction
retains an explicit error term. The public product test has a direct
last evaluation. None of these results assigns security to an Ix route.
-/

open Cryptix.CertiAkita

/--
info: def Cryptix.CertiAkita.OuterRound.LowDegree : OuterRound.Stage → ℕ → (List Fp128.Ext → Fp128.Ext) → Prop :=
fun s n f =>
  ∀ (xs : List Fp128.Ext) (j : ℕ),
    xs.length + (j + 1) = n →
      ∃ p, p.natDegree ≤ s.degree ∧ ∀ (r : Fp128.Ext), Polynomial.eval r p = OuterRound.cube f j (xs ++ [r])
-/
#guard_msgs (whitespace := lax) in
#print OuterRound.LowDegree

/--
info: def Cryptix.CertiAkita.OuterRound.Claim.miss : {s : OuterRound.Stage} →
  {n : ℕ} → OuterRound.Claim → OuterRound.Tables → (OuterRound.Key s n → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {s} {n} c f H =>
  c.initial ≠ OuterRound.cube (f c.anchor) n [] ∧ ∃ out, c.replayWith H = some out ∧ out.value = f c.anchor out.point
-/
#guard_msgs (whitespace := lax) in
#print OuterRound.Claim.miss

/--
info: def Cryptix.CertiAkita.OuterRound.Claim.falseEvaluation : {s : OuterRound.Stage} →
  {n : ℕ} →
    OuterRound.Claim →
      OuterRound.Tables → (OuterRound.Key s n → Cryptix.CertiBlake2b.Digest64) → (OuterRound.Result → Bool) → Prop :=
fun {s} {n} c f H check => ∃ out, c.replayWith H = some out ∧ check out = true ∧ out.value ≠ f c.anchor out.point
-/
#guard_msgs (whitespace := lax) in
#print OuterRound.Claim.falseEvaluation

/--
info: def Cryptix.CertiAkita.OuterPinned.verifyWith : (OuterRound.Key OuterRound.Stage.air OuterPinned.rounds →
    Cryptix.CertiBlake2b.Digest64) →
  ByteArray → Bool :=
fun H b =>
  if (b.size != OuterPinned.bytes) = true then false
  else (Fp128.Ext.read? b 0).isSome && (OuterPinned.frame b).verifyWith H OuterPinned.exactValue
-/
#guard_msgs (whitespace := lax) in
#print OuterPinned.verifyWith

/--
info: def Cryptix.CertiAkita.OuterGkr.falseChildren : (fan : OuterGkr.Fan) →
  (n : ℕ) → (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Reference n) → OuterGkr.Frame → OuterGkr.Oracle fan n → Prop :=
fun fan n ref a H =>
  have data := ref (OuterGkr.mixLink fan a.current);
  ∃ out proof c,
    (OuterGkr.chain fan n a).replayWith H = some out ∧
      OuterGkr.finish fan n a out = true ∧
        OuterGkr.parseLayer? fan n a.packet = some (proof, c) ∧
          (a.current.point ≠ data.point.toList ∨ c ≠ OuterGkr.atChildren fan out.point data.table)
-/
#guard_msgs (whitespace := lax) in
#print OuterGkr.falseChildren

/--
info: Fp128.Ext.seven_not_square : ¬IsSquare 7
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.Ext.seven_not_square

/--
info: Fp128.Ext.card : Fintype.card Fp128.Ext = Fp128.q ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.Ext.card

/--
info: Fp128.Ext.readList_iff : ∀ (b : ByteArray) (i n : ℕ) (xs : List Fp128.Ext),
  Fp128.Ext.readList? b i n = some xs ↔ xs.length = n ∧ b.extract i (i + n * 32) = Fp128.Ext.encodeList xs
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.Ext.readList_iff

/--
info: Fp128.UnitShell.draw_rate_bits : ∀ (p : Fp128.UnitShell.Profile) (v : Vector Fp128.F p.d),
  Cryptix.CertiFRI.Oracle.FractionLE (fun d => Fp128.UnitShell.draw p d = v) (1 / 2 ^ p.k)
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.UnitShell.draw_rate_bits

/--
info: @Shallow.input_plan : ∀ {p p' : Shallow.Plan} {x : Shallow.Key p} {y : Shallow.Key p'},
  Shallow.input p x = Shallow.input p' y → p = p'
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.input_plan

/--
info: @Shallow.target_bound_64 : ∀ {W : Type} [inst : Fintype W] (p : Shallow.Plan)
  (target : (k : Shallow.Key p) → Vector Fp128.F (Shallow.profile p k).d) (output : W → Shallow.Key p)
  (A : Qrom.Prover (Shallow.Key p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 2 ≤ 2 ^ 64 → Qrom.probability A Qrom.xor Q (Shallow.hit p target output) ≤ 1 / 2 ^ 132
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.target_bound_64

/--
info: @OuterRound.Key.input_injective : ∀ {s : OuterRound.Stage} {n : ℕ} {x y : OuterRound.Key s n}, x.input = y.input → x = y
-/
#guard_msgs (whitespace := lax) in
#check @OuterRound.Key.input_injective

/--
info: @OuterRound.Claim.program_run : ∀ {s : OuterRound.Stage} {n : ℕ} (c : OuterRound.Claim)
  (H : OuterRound.Key s n → Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (c.program s n) = c.replayWith H
-/
#guard_msgs (whitespace := lax) in
#check @OuterRound.Claim.program_run

/--
info: OuterRound.denseMessage_next : ∀ (s : OuterRound.Stage) (n : ℕ) (f : List Fp128.Ext → Fp128.Ext) (past : List Fp128.Ext)
  (j : ℕ),
  past.length + (j + 1) = n →
    OuterRound.LowDegree s n f →
      ∀ (r : Fp128.Ext),
        (OuterRound.denseMessage s n f past (OuterRound.cube f (j + 1) past)).next (OuterRound.cube f (j + 1) past) r =
          OuterRound.cube f j (past ++ [r])
-/
#guard_msgs (whitespace := lax) in
#check @OuterRound.denseMessage_next

/--
info: @OuterRound.stage_bound : ∀ {s : OuterRound.Stage} {n : ℕ} {W : Type} [inst : Fintype W] (f : OuterRound.Tables),
  (∀ (a : Cryptix.CertiBlake2b.Digest64), OuterRound.LowDegree s n (f a)) →
    ∀ (input : W → OuterRound.Claim) (A : Qrom.Prover (OuterRound.Key s n) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
      (Qrom.probability A Qrom.xor Q fun w H => (input w).miss f H) ≤
        16 * ↑(Q + 1 + n) ^ 2 * (5 / 2 ^ 268) + 2 * ↑n / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @OuterRound.stage_bound

/--
info: @OuterRound.verify_reduction : ∀ {s : OuterRound.Stage} {n : ℕ} {W : Type} [inst : Fintype W] (f : OuterRound.Tables),
  (∀ (a : Cryptix.CertiBlake2b.Digest64), OuterRound.LowDegree s n (f a)) →
    ∀ (input : W → OuterRound.Claim) (A : Qrom.Prover (OuterRound.Key s n) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
      (check : W → (OuterRound.Key s n → Cryptix.CertiBlake2b.Digest64) → OuterRound.Result → Bool),
      (Qrom.probability A Qrom.xor Q fun w H =>
          have c := input w;
          c.initial ≠ OuterRound.cube (f c.anchor) n [] ∧ c.verifyWith H (check w H) = true) ≤
        (Qrom.probability A Qrom.xor Q fun w H => (input w).falseEvaluation f H (check w H)) +
          (↑(Q + 1 + n) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @OuterRound.verify_reduction

/--
info: OuterPinned.accepts : ∀ (b : ByteArray),
  OuterPinned.verify b = true →
    b.size = 3640 ∧
      b.extract 0 32 = (OuterPinned.frame b).initial.encode ∧
        ∃ out,
          (OuterPinned.frame b).replay OuterRound.Stage.air OuterPinned.rounds = some out ∧
            out.value = OuterPinned.table out.point
-/
#guard_msgs (whitespace := lax) in
#check @OuterPinned.accepts

/--
info: @OuterPinned.false_sum_128 : ∀ {W : Type} [inst : Fintype W] (stdin : W → ByteArray)
  (A : Qrom.Prover (OuterRound.Key OuterRound.Stage.air OuterPinned.rounds) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Qrom.probability A Qrom.xor Q fun w H =>
      OuterPinned.verifyWith H (stdin w) = true ∧
        (stdin w).extract 0 32 ≠ (OuterPinned.mass OuterPinned.rounds).encode) ≤
    (↑(Q + 1 + OuterPinned.rounds) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @OuterPinned.false_sum_128

/--
info: @OuterPinned.false_sum_64 : ∀ {W : Type} [inst : Fintype W] (stdin : W → ByteArray)
  (A : Qrom.Prover (OuterRound.Key OuterRound.Stage.air OuterPinned.rounds) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 1 + OuterPinned.rounds ≤ 2 ^ 64 →
    (Qrom.probability A Qrom.xor Q fun w H =>
        OuterPinned.verifyWith H (stdin w) = true ∧
          (stdin w).extract 0 32 ≠ (OuterPinned.mass OuterPinned.rounds).encode) ≤
      1 / 2 ^ 133
-/
#guard_msgs (whitespace := lax) in
#check @OuterPinned.false_sum_64

/--
info: OuterGoldilocks.native_iff : ∀ (r : OuterGoldilocks.Row), r.check = true ↔ ∃ x y, r = OuterGoldilocks.witness x y
-/
#guard_msgs (whitespace := lax) in
#check @OuterGoldilocks.native_iff

/--
info: OuterLogUp.verify_iff : ∀ (alpha beta : Fp128.Ext) (bits : ℕ) (groups : Array (List OuterLogUp.Entry))
  (publicEntries : List OuterLogUp.Entry) (den : Fp128.Ext),
  OuterLogUp.verify alpha beta bits groups publicEntries den = true ↔
    groups.size = 2 ^ bits ∧
      OuterLogUp.Clear alpha beta groups.toList.flatten ∧
        OuterLogUp.PublicClear alpha beta publicEntries ∧
          den.toK = OuterLogUp.product alpha beta groups.toList.flatten ∧
            OuterLogUp.total alpha beta groups.toList.flatten = OuterLogUp.total alpha beta publicEntries
-/
#guard_msgs (whitespace := lax) in
#check @OuterLogUp.verify_iff

/--
info: @OuterGkr.prove_correct : ∀ {ctx : OuterGkr.Context} {bits tries : ℕ} {groups : Array (List OuterLogUp.Entry)}
  {proof : ByteArray} {out : OuterGkr.State},
  OuterGkr.prove? ctx bits tries groups = some (proof, out) →
    OuterGkr.replay? ctx bits proof = some out ∧
      out.point.length = bits ∧
        out.node =
            OuterGkr.evaluate out.point (OuterGkr.lookup (Array.map (OuterLogUp.group ctx.alpha ctx.beta) groups)) ∧
          ∃ den,
            proof.extract 0 32 = den.encode ∧
              OuterLogUp.verify ctx.alpha ctx.beta bits groups ctx.publicEntries den = true
-/
#guard_msgs (whitespace := lax) in
#check @OuterGkr.prove_correct

/--
info: OuterGkr.lowDegree : ∀ (fan : OuterGkr.Fan) (r : List Fp128.Ext) (lam : Fp128.Ext) (f : ℕ → OuterLogUp.Node),
  OuterRound.LowDegree fan.stage r.length (OuterGkr.summand fan r lam f)
-/
#guard_msgs (whitespace := lax) in
#check @OuterGkr.lowDegree

/--
info: OuterGkr.layer_reduction : ∀ (fan : OuterGkr.Fan) (n : ℕ) (ref : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Reference n)
  {W : Type} [inst : Fintype W] (input : W → OuterGkr.Frame)
  (A : Qrom.Prover (OuterRound.Key fan.stage n) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Qrom.probability A Qrom.xor Q fun w H =>
      OuterGkr.wrongParent fan n ref (input w) ∧ OuterGkr.accepts fan n (input w) H) ≤
    (Qrom.probability A Qrom.xor Q fun w H => OuterGkr.falseChildren fan n ref (input w) H) +
      (↑(Q + 1 + n) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @OuterGkr.layer_reduction

/--
info: OuterGkr.fastMessage_eq : ∀ (fan : OuterGkr.Fan) (n : ℕ) (r : List Fp128.Ext) (lam : Fp128.Ext)
  (f : ℕ → OuterLogUp.Node),
  OuterGkr.fastMessage fan n r lam f = OuterRound.denseMessage fan.stage n (OuterGkr.summand fan r lam f)
-/
#guard_msgs (whitespace := lax) in
#check @OuterGkr.fastMessage_eq

/--
info: OuterGkr.Cost.layer_reads : ∀ (n : ℕ) (past : Fin n → List Fp128.Ext),
  (∀ (i : Fin n), (past i).length = ↑i) →
    ∀ (sample : Fin n → Fp128.Ext), ∑ i, OuterGkr.Cost.cubeReads (n - ↑i - 1) (past i ++ [sample i]) ≤ n * 2 ^ n
-/
#guard_msgs (whitespace := lax) in
#check @OuterGkr.Cost.layer_reads

/--
info: OuterBlake.Row.check_iff : ∀ (r : OuterBlake.Row) (a b c d x y : UInt64),
  r.check a b c d x y = true ↔ r = OuterBlake.witness a b c d x y
-/
#guard_msgs (whitespace := lax) in
#check @OuterBlake.Row.check_iff

/--
info: OuterBlake.Row.sound : ∀ (r : OuterBlake.Row) (a b c d x y : UInt64),
  r.check a b c d x y = true → r.result = Cryptix.CertiBlake2b.mix a b c d x y
-/
#guard_msgs (whitespace := lax) in
#check @OuterBlake.Row.sound

/--
info: OuterBlake.Compression.check_iff : ∀ (h : Cryptix.CertiBlake2b.Digest64) (m : Cryptix.CertiBlake2b.Block)
  (lo hi : UInt64) (last : Bool) (ts : List OuterBlake.Compression.Round) (expected : Cryptix.CertiBlake2b.Digest64),
  OuterBlake.Compression.check h m lo hi last ts expected = true ↔
    ts = OuterBlake.Compression.trace h m lo hi last ∧ Cryptix.CertiBlake2b.compress h m lo hi last = expected
-/
#guard_msgs (whitespace := lax) in
#check @OuterBlake.Compression.check_iff

/--
info: OuterBlake.Hash.check_iff : ∀ (init : Cryptix.CertiBlake2b.Digest64) (b : ByteArray) (ts : List OuterBlake.Hash.Segment)
  (out : Cryptix.CertiBlake2b.Digest64),
  OuterBlake.Hash.check init b ts out = true ↔
    ts = OuterBlake.Hash.trace init b ∧ Cryptix.CertiBlake2b.hashWithInit init b = out
-/
#guard_msgs (whitespace := lax) in
#check @OuterBlake.Hash.check_iff

/--
info: @OuterBlake.Hash.key_iff : ∀ {s : OuterRound.Stage} {n : ℕ} (k : OuterRound.Key s n) (ts : List OuterBlake.Hash.Segment)
  (d : Cryptix.CertiBlake2b.Digest64),
  have init := Cryptix.CertiBlake2b.initState512 ByteArray.empty OuterRound.personal;
  OuterBlake.Hash.check init k.input ts d = true ↔ ts = OuterBlake.Hash.trace init k.input ∧ k.blake = d
-/
#guard_msgs (whitespace := lax) in
#check @OuterBlake.Hash.key_iff

/--
info: 'Cryptix.CertiAkita.Fp128.Ext.seven_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.Ext.seven_not_square

/--
info: 'Cryptix.CertiAkita.Fp128.Ext.card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.Ext.card

/--
info: 'Cryptix.CertiAkita.Fp128.Ext.readList_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.Ext.readList_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.draw_rate_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.UnitShell.draw_rate_bits

/--
info: 'Cryptix.CertiAkita.Shallow.input_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.input_plan

/--
info: 'Cryptix.CertiAkita.Shallow.target_bound_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.target_bound_64

/--
info: 'Cryptix.CertiAkita.OuterRound.Key.input_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterRound.Key.input_injective

/--
info: 'Cryptix.CertiAkita.OuterRound.Claim.program_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterRound.Claim.program_run

/--
info: 'Cryptix.CertiAkita.OuterRound.denseMessage_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterRound.denseMessage_next

/--
info: 'Cryptix.CertiAkita.OuterRound.stage_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterRound.stage_bound

/--
info: 'Cryptix.CertiAkita.OuterRound.verify_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterRound.verify_reduction

/--
info: 'Cryptix.CertiAkita.OuterPinned.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterPinned.accepts

/--
info: 'Cryptix.CertiAkita.OuterPinned.false_sum_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterPinned.false_sum_128

/--
info: 'Cryptix.CertiAkita.OuterPinned.false_sum_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterPinned.false_sum_64

/--
info: 'Cryptix.CertiAkita.OuterGoldilocks.native_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterGoldilocks.native_iff

/--
info: 'Cryptix.CertiAkita.OuterLogUp.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterLogUp.verify_iff

/--
info: 'Cryptix.CertiAkita.OuterGkr.prove_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterGkr.prove_correct

/--
info: 'Cryptix.CertiAkita.OuterGkr.lowDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterGkr.lowDegree

/--
info: 'Cryptix.CertiAkita.OuterGkr.layer_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterGkr.layer_reduction

/--
info: 'Cryptix.CertiAkita.OuterGkr.fastMessage_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterGkr.fastMessage_eq

/--
info: 'Cryptix.CertiAkita.OuterGkr.Cost.layer_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterGkr.Cost.layer_reads

/--
info: 'Cryptix.CertiAkita.OuterBlake.Row.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterBlake.Row.check_iff

/--
info: 'Cryptix.CertiAkita.OuterBlake.Row.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterBlake.Row.sound

/--
info: 'Cryptix.CertiAkita.OuterBlake.Compression.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterBlake.Compression.check_iff

/--
info: 'Cryptix.CertiAkita.OuterBlake.Hash.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterBlake.Hash.check_iff

/--
info: 'Cryptix.CertiAkita.OuterBlake.Hash.key_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterBlake.Hash.key_iff
