import Cryptix.CertiAkita.AirBinding
import CryptixProofs.CertiAkita.AirAdaptive
import Cryptix.CertiAkita.AirRequest
import CryptixProofs.CertiAkita.AirExample
import CryptixProofs.CertiAkita.AirCost
import CryptixProofs.CertiAkita.AirFast

/-!
# Statement locks for the committed multiplication AIR

The combined reduction has one scalar-opening residual. For the
public recomputation backend a different grid at the same commitment
remains explicit. The deterministic acceptance statement and the
ideal-oracle bound have separate conclusions.
-/

open Cryptix.CertiAkita.OuterAir

/--
info: def Cryptix.CertiAkita.OuterAir.GatesOK : ℕ → Trace → Prop :=
fun n t => ∀ j < 14, ∀ i < 2 ^ n, gateColumn t j i = 0
-/
#guard_msgs (whitespace := lax) in
#print GatesOK

/--
info: def Cryptix.CertiAkita.OuterAir.Aligned : Reference →
  ℕ → Cryptix.CertiAkita.OuterGkr.Context → Commitment → Trace → Prop :=
fun ref n ctx cm t =>
  have st := bindTrace n ctx cm;
  ref st.anchor = (st.alpha, st.beta, t)
-/
#guard_msgs (whitespace := lax) in
#print Aligned

/--
info: def Cryptix.CertiAkita.OuterAir.Valid : ℕ →
  Cryptix.CertiAkita.OuterGkr.Context → Commitment → Trace → ByteArray → Prop :=
fun n ctx cm t b =>
  GatesOK n t ∧
    ∃ p, parse? n b = some p ∧ Cryptix.CertiAkita.OuterGkr.V2.LogUpOK (bindTrace n ctx cm) (n + 5) (groups n t) p.tree
-/
#guard_msgs (whitespace := lax) in
#print Valid

/--
info: def Cryptix.CertiAkita.OuterAir.FalseOpening : (n : ℕ) →
  Cryptix.CertiAkita.OuterGkr.Context → Commitment → Trace → ByteArray → ByteArray → Oracle n → Check → Prop :=
fun n ctx cm t proof opening H check =>
  ∃ req, requestWith H ctx cm proof = some req ∧ check cm req opening = true ∧ req.value ≠ eval req.point (packed n t)
-/
#guard_msgs (whitespace := lax) in
#print FalseOpening

/--
info: def Cryptix.CertiAkita.OuterAir.Disclosure.Certified : Disclosure.Setup →
  Cryptix.CertiAkita.OuterGkr.Context → Commitment → ByteArray → Prop :=
fun s ctx cm b =>
  ∃ t rs p,
    Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
      Cryptix.CertiAkita.Fp128.commit s t = cm ∧
        t = grid rs ∧
          (∀ (i : Fin 512), ∃ x y, rs.get i = Cryptix.CertiAkita.OuterGoldilocks.witness x y) ∧
            parse? 9 (Disclosure.prefixBytes b) = some p ∧
              Cryptix.CertiAkita.OuterGkr.V2.LogUpOK (bindTrace 9 ctx cm) 14 (groups 9 (asTrace t)) p.tree
-/
#guard_msgs (whitespace := lax) in
#print Disclosure.Certified

/--
info: def Cryptix.CertiAkita.OuterAir.Disclosure.OtherGrid : Disclosure.Setup → Disclosure.Grid → ByteArray → Prop :=
fun s g b =>
  ∃ t,
    Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
      t ≠ g ∧ Cryptix.CertiAkita.Fp128.commit s t = Cryptix.CertiAkita.Fp128.commit s g
-/
#guard_msgs (whitespace := lax) in
#print Disclosure.OtherGrid

/--
info: def Cryptix.CertiAkita.OuterAir.Example.modeled : Oracle 9 → ByteArray → Bool :=
fun H b =>
  if (b.size != Disclosure.frameSize) = true then false
  else
    Option.any (fun s => Disclosure.verifyWith H s Example.context Example.commitment b)
      (Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed)
-/
#guard_msgs (whitespace := lax) in
#print Example.modeled

/--
info: def Cryptix.CertiAkita.OuterAir.Example.Alternate : ByteArray → Prop :=
fun b =>
  ∃ s t,
    Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
      Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
        t ≠ grid Example.rows ∧ Cryptix.CertiAkita.Fp128.commit s t = Example.commitment
-/
#guard_msgs (whitespace := lax) in
#print Example.Alternate

/--
info: @Key.input_injective : ∀ {n : ℕ} {x y : Key n}, (x.domain, x.input) = (y.domain, y.input) → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Key.input_injective

/--
info: parse_iff : ∀ (n : ℕ) (b : ByteArray) (p : Packet),
  parse? n b = some p ↔
    n ≤ 252 ∧
      p.tree.size = Cryptix.CertiAkita.OuterGkr.V2.byteSize (n + 5) ∧
        p.nonces.size = 4 * (n + 1) ∧ p.rounds.size = n * Cryptix.CertiAkita.OuterRound.Stage.air.size ∧ b = p.encode
-/
#guard_msgs (whitespace := lax) in
#check @parse_iff

/--
info: @request_shape : ∀ {n : ℕ} {H : Oracle n} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment} {b : ByteArray}
  {req : Request},
  requestWith H ctx cm b = some req →
    n ≤ 252 ∧
      b.size = byteSize n ∧
        ∃ p h,
          parse? n b = some p ∧
            h.anchor = (bindTrace n ctx cm).anchor ∧
              Cryptix.CertiAkita.OuterGkr.V2.replayWith (fun k => H (Key.tree k)) (bindTrace n ctx cm) (n + 5) p.tree =
                  some h.state ∧
                OpeningAt H h p req
-/
#guard_msgs (whitespace := lax) in
#check @request_shape

/--
info: @request_length : ∀ {n : ℕ} {H : Oracle n} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment} {b : ByteArray}
  {req : Request}, requestWith H ctx cm b = some req → req.point.length = n + 5
-/
#guard_msgs (whitespace := lax) in
#check @request_length

/--
info: @binding_injective : ∀ {n m : ℕ} {x y : Cryptix.CertiAkita.OuterGkr.Context} {a b : Commitment},
  n ≤ 252 →
    m ≤ 252 → binding n x a = binding m y b → n = m ∧ x.anchor = y.anchor ∧ x.alpha = y.alpha ∧ x.beta = y.beta ∧ a = b
-/
#guard_msgs (whitespace := lax) in
#check @binding_injective

/--
info: target_eq : ∀ (xs : List Cryptix.CertiAkita.Fp128.Ext) (j : ℕ), target xs j = xs[j]?.getD 0
-/
#guard_msgs (whitespace := lax) in
#check @target_eq

/--
info: Disclosure.same_iff : ∀ (a b : Commitment), Disclosure.same a b = true ↔ a = b
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.same_iff

/--
info: packed_eval : ∀ (xs ys : List Cryptix.CertiAkita.Fp128.Ext) (t : Trace),
  eval (xs ++ ys) (packed xs.length t) = eval ys (row xs t)
-/
#guard_msgs (whitespace := lax) in
#check @packed_eval

/--
info: powers_rate : ∀ (v w : Values),
  (∃ j < 32, v j ≠ w j) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun d => ∃ r, Cryptix.CertiAkita.OuterRound.draw? d = some r ∧ eval (powers 5 r) v = eval (powers 5 r) w)
      (31 / 2 ^ 268)
-/
#guard_msgs (whitespace := lax) in
#check @powers_rate

/--
info: gates_values : ∀ (r : Cryptix.CertiAkita.OuterGoldilocks.Row),
  gates (values r) = List.map Cryptix.CertiAkita.Fp128.Ext.embed r.gates
-/
#guard_msgs (whitespace := lax) in
#check @gates_values

/--
info: native_iff : ∀ (r : Cryptix.CertiAkita.OuterGoldilocks.Row),
  (ranges (values r) ∧ ∀ g ∈ gates (values r), g = 0) ↔ ∃ x y, r = Cryptix.CertiAkita.OuterGoldilocks.witness x y
-/
#guard_msgs (whitespace := lax) in
#check @native_iff

/--
info: leaf_eval : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) (z col : List Cryptix.CertiAkita.Fp128.Ext) (t : Trace),
  col.length = 5 →
    Cryptix.CertiAkita.OuterGkr.evaluate (z ++ col) (Cryptix.CertiAkita.OuterGkr.V2.leaves ctx (groups z.length t)) =
      leaf ctx col (row z t)
-/
#guard_msgs (whitespace := lax) in
#check @leaf_eval

/--
info: summand_sum : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) {n : ℕ} (h : Head n)
  (ys : List Cryptix.CertiAkita.Fp128.Ext),
  ys.length = n →
    ∀ (lam : Cryptix.CertiAkita.Fp128.Ext) (t : Trace),
      Cryptix.CertiAkita.OuterRound.cube (summand ctx h ys lam t) n [] =
        Cryptix.CertiAkita.OuterLogUp.mix lam
            (Cryptix.CertiAkita.OuterGkr.evaluate h.state.point
              (Cryptix.CertiAkita.OuterGkr.V2.leaves ctx (groups n t))) +
          lam * lam * Cryptix.CertiAkita.OuterRound.horner lam (Cryptix.CertiAkita.OuterAir.residual ys t)
-/
#guard_msgs (whitespace := lax) in
#check @summand_sum

/--
info: partial_degree : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) {n : ℕ} (h : Head n)
  (ys : List Cryptix.CertiAkita.Fp128.Ext) (lam : Cryptix.CertiAkita.Fp128.Ext) (t : Trace)
  (pre post : List Cryptix.CertiAkita.Fp128.Ext) (j : ℕ),
  Cryptix.CertiAkita.OuterGkr.D 3 fun r =>
    Cryptix.CertiAkita.OuterRound.cube (summand ctx h ys lam t) j (pre ++ r :: post)
-/
#guard_msgs (whitespace := lax) in
#check @partial_degree

/--
info: @program_run : ∀ {n : ℕ} (H : Oracle n) (ctx : Cryptix.CertiAkita.OuterGkr.Context) (cm : Commitment) (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (program n ctx cm b) = requestWith H ctx cm b
-/
#guard_msgs (whitespace := lax) in
#check @program_run

/--
info: program_cost : ∀ (n : ℕ) (ctx : Cryptix.CertiAkita.OuterGkr.Context) (cm : Commitment) (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (program n ctx cm b) (queries n)
-/
#guard_msgs (whitespace := lax) in
#check @program_cost

/--
info: @mark_rate : ∀ {n : ℕ} (ctx : Cryptix.CertiAkita.OuterGkr.Context) (t : Trace) (k : Key n),
  Cryptix.CertiFRI.Oracle.FractionLE (mark ctx t k) (31 / 2 ^ 268)
-/
#guard_msgs (whitespace := lax) in
#check @mark_rate

/--
info: @recover : ∀ {n : ℕ} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment} {t : Trace} {H : Oracle n}
  {b : ByteArray} {req : Request},
  Clean (bindTrace n ctx cm) t H (program n ctx cm b) →
    requestWith H ctx cm b = some req → req.value = eval req.point (packed n t) → Valid n ctx cm t b
-/
#guard_msgs (whitespace := lax) in
#check @recover

/--
info: @verify_reduction : ∀ {W : Type} [inst : Fintype W] (n : ℕ) (ctx : Cryptix.CertiAkita.OuterGkr.Context)
  (cm : Commitment) (t : Trace) (proof : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover (Key n) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (opening : W → ByteArray)
  (check : W → Oracle n → Check),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      ¬Valid n ctx cm t (proof w) ∧ verifyWith H ctx cm (proof w) (opening w) (check w H) = true) ≤
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        FalseOpening n ctx cm t (proof w) (opening w) H (check w H)) +
      (↑(Q + 1 + queries n) / 2 ^ 128) ^ 2 / 8
-/
#guard_msgs (whitespace := lax) in
#check @verify_reduction

/--
info: @miss_bound_64 : ∀ {W : Type} [inst : Fintype W] (n : ℕ) (ctx : Cryptix.CertiAkita.OuterGkr.Context) (cm : Commitment)
  (t : Trace) (proof : W → ByteArray) (A : Cryptix.CertiAkita.Qrom.Prover (Key n) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  Q + 1 + queries n ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H => Miss n ctx cm t (proof w) H) ≤
      1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#check @miss_bound_64

/--
info: @Prover.generate_trace : ∀ {n tries : ℕ} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {t : Trace} {req : Request}
  {cm : Commitment} {proof : ByteArray},
  Prover.generate? n tries ctx cm t = some (proof, req) →
    request? n ctx cm proof = some req ∧
      ∃ p z r,
        parse? n proof = some p ∧
          z.length = n ∧
            p.targets = List.map (row z t) (List.range 32) ∧
              req.point = z ++ powers 5 r ∧ req.value = eval (powers 5 r) p.val
-/
#guard_msgs (whitespace := lax) in
#check @Prover.generate_trace

/--
info: @Prover.generate_verify : ∀ {n tries : ℕ} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment} {t : Trace}
  {proof : ByteArray} {req : Request},
  Prover.generate? n tries ctx cm t = some (proof, req) →
    ∀ (opening : ByteArray) (check : Check), verify n ctx cm proof opening check = check cm req opening
-/
#guard_msgs (whitespace := lax) in
#check @Prover.generate_verify

/--
info: Prover.self_check_eq : ∀ (n tries : ℕ) (ctx : Cryptix.CertiAkita.OuterGkr.Context) (cm : Commitment) (t : Trace),
  prove? n tries ctx cm t = Prover.generate? n tries ctx cm t
-/
#guard_msgs (whitespace := lax) in
#check @Prover.self_check_eq

/--
info: Prover.message_eq : ∀ (ctx : Cryptix.CertiAkita.OuterGkr.Context) {n : ℕ} (h : Head n)
  (ys : List Cryptix.CertiAkita.Fp128.Ext) (lam : Cryptix.CertiAkita.Fp128.Ext) (t : Trace),
  Prover.message ctx h ys lam t =
    Cryptix.CertiAkita.OuterRound.denseMessage Cryptix.CertiAkita.OuterRound.Stage.air n (summand ctx h ys lam t)
-/
#guard_msgs (whitespace := lax) in
#check @Prover.message_eq

/--
info: grid_native_iff : ∀ (g : Grid),
  Disclosure.Small g ∧ padded g = true ∧ GatesOK 9 (asTrace g) ↔
    ∃ rs, g = grid rs ∧ ∀ (i : Fin 512), ∃ x y, rs.get i = Cryptix.CertiAkita.OuterGoldilocks.witness x y
-/
#guard_msgs (whitespace := lax) in
#check @grid_native_iff

/--
info: Disclosure.decode_iff : ∀ (b : ByteArray) (t : Disclosure.Grid),
  Disclosure.decode? b = some t ↔ Disclosure.Small t ∧ Disclosure.encode t = b
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.decode_iff

/--
info: @Disclosure.prove_verify : ∀ {s : Disclosure.Setup} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {tries : ℕ}
  {g : Disclosure.Grid} {cm : Commitment} {b : ByteArray},
  Disclosure.prove? s ctx tries g = some (cm, b) → Disclosure.verify s ctx cm b = true
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.prove_verify

/--
info: @Disclosure.public_bound : ∀ {W : Type} [inst : Fintype W] (s : Disclosure.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Disclosure.Grid) (input : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Disclosure.verifyWith H s ctx (Cryptix.CertiAkita.Fp128.commit s g) (input w) = true ∧
        ¬Disclosure.Certified s ctx (Cryptix.CertiAkita.Fp128.commit s g) (input w)) ≤
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Disclosure.verifyWith H s ctx (Cryptix.CertiAkita.Fp128.commit s g) (input w) = true ∧
          Disclosure.OtherGrid s g (input w)) +
      (↑(Q + 84) / 2 ^ 128) ^ 2 / 8
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.public_bound

/--
info: @Disclosure.original_bound : ∀ {W : Type} [inst : Fintype W] (s : Disclosure.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Disclosure.Grid) (input : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 84 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Disclosure.verifyWith H s ctx (Cryptix.CertiAkita.Fp128.commit s g) (input w) = true ∧
          Disclosure.decode? (Disclosure.openingBytes (input w)) = some g ∧
            ¬Disclosure.Certified s ctx (Cryptix.CertiAkita.Fp128.commit s g) (input w)) ≤
      1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.original_bound

/--
info: Example.accepts : ∀ (b : ByteArray),
  Example.verify b = true →
    b.size = Disclosure.frameSize ∧
      ∃ s r t,
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
          request? 9 Example.context Example.commitment (Disclosure.prefixBytes b) = some r ∧
            r.point.length = 14 ∧
              Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
                padded t = true ∧
                  Cryptix.CertiAkita.Fp128.commit s t = Example.commitment ∧
                    r.value = eval r.point (packed 9 (asTrace t))
-/
#guard_msgs (whitespace := lax) in
#check @Example.accepts

/--
info: Example.native : Disclosure.Small (grid Example.rows) ∧
  padded (grid Example.rows) = true ∧ GatesOK 9 (asTrace (grid Example.rows))
-/
#guard_msgs (whitespace := lax) in
#check @Example.native

/--
info: Example.modeled_blake : ∀ (b : ByteArray), Example.modeled Key.blake b = Example.verify b
-/
#guard_msgs (whitespace := lax) in
#check @Example.modeled_blake

/--
info: Example.alternate_collision : ∀ (b : ByteArray),
  Example.Alternate b →
    ∀ (s : Disclosure.Setup),
      Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s →
        Cryptix.CertiAkita.Fp128.commit s (grid Example.rows) = Example.commitment →
          Disclosure.OtherGrid s (grid Example.rows) b
-/
#guard_msgs (whitespace := lax) in
#check @Example.alternate_collision

/--
info: @Example.pinned_bound : ∀ {W : Type} [inst : Fintype W] (stdin : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Example.modeled H (stdin w) = true ∧ ¬Example.Correct (stdin w)) ≤
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Example.modeled H (stdin w) = true ∧ Example.Alternate (stdin w)) +
      (↑(Q + 84) / 2 ^ 128) ^ 2 / 8
-/
#guard_msgs (whitespace := lax) in
#check @Example.pinned_bound

/--
info: @Example.pinned_bound_64 : ∀ {W : Type} [inst : Fintype W] (stdin : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 84 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Example.modeled H (stdin w) = true ∧ ¬Example.Correct (stdin w)) ≤
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Example.modeled H (stdin w) = true ∧ Example.Alternate (stdin w)) +
        1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#check @Example.pinned_bound_64

/--
info: @Cost.exact_lengths : ∀ {n : ℕ} {H : Oracle n} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment}
  {b : ByteArray} {q : Request}, requestWith H ctx cm b = some q → Cost.lengths H (program n ctx cm b) = Cost.schedule n
-/
#guard_msgs (whitespace := lax) in
#check @Cost.exact_lengths

/--
info: @Cost.exact_queries : ∀ {n : ℕ} {H : Oracle n} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment}
  {b : ByteArray} {q : Request},
  requestWith H ctx cm b = some q → (Cryptix.CertiAkita.OracleReplay.trace H (program n ctx cm b)).length = queries n
-/
#guard_msgs (whitespace := lax) in
#check @Cost.exact_queries

/--
info: @Cost.exact_compressions : ∀ {n : ℕ} {H : Oracle n} {ctx : Cryptix.CertiAkita.OuterGkr.Context} {cm : Commitment}
  {b : ByteArray} {q : Request},
  requestWith H ctx cm b = some q →
    (List.map
          (fun kd =>
            (Cryptix.CertiAkita.OuterBlake.Hash.trace (Cryptix.CertiBlake2b.initState512 ByteArray.empty kd.1.domain)
                kd.1.input).length)
          (Cryptix.CertiAkita.OracleReplay.trace H (program n ctx cm b))).sum =
      Cost.compressions n
-/
#guard_msgs (whitespace := lax) in
#check @Cost.exact_compressions

/--
info: @program_scope : ∀ {n : ℕ} (H : Oracle n) (ctx : Cryptix.CertiAkita.OuterGkr.Context) (cm : Commitment) (b : ByteArray)
  {k : Key n} {d : Cryptix.CertiBlake2b.Digest64},
  (k, d) ∈ Cryptix.CertiAkita.OracleReplay.trace H (program n ctx cm b) → k.scope = (bindTrace n ctx cm).anchor
-/
#guard_msgs (whitespace := lax) in
#check @program_scope

/--
info: @adaptive_reduction : ∀ {W : Type} [inst : Fintype W] (n : ℕ) (ref : Reference)
  (ctx : W → Cryptix.CertiAkita.OuterGkr.Context) (cm : W → Commitment) (t : W → Trace) (proof opening : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover (Key n) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (check : W → Oracle n → Check),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      ¬Valid n (ctx w) (cm w) (t w) (proof w) ∧ verifyWith H (ctx w) (cm w) (proof w) (opening w) (check w H) = true) ≤
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        verifyWith H (ctx w) (cm w) (proof w) (opening w) (check w H) = true ∧
          (¬Aligned ref n (ctx w) (cm w) (t w) ∨
            FalseOpening n (ctx w) (cm w) (t w) (proof w) (opening w) H (check w H))) +
      (↑(Q + 1 + queries n) / 2 ^ 128) ^ 2 / 8
-/
#guard_msgs (whitespace := lax) in
#check @adaptive_reduction

/--
info: Cryptix.CertiAkita.HashPrefix.resume_eq : ∀ (personal pre rest : ByteArray),
  0 < rest.size →
    Cryptix.CertiAkita.HashPrefix.resume (Cryptix.CertiAkita.HashPrefix.prepare personal pre) rest =
      Cryptix.CertiBlake2b.hashWithPersonal personal (pre ++ rest)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.HashPrefix.resume_eq

/--
info: Cryptix.CertiAkita.WorkSearch.cached_eq : ∀ (tries : ℕ) (personal pre post : ByteArray)
  (hash : Cryptix.CertiAkita.OuterGkr.V2.Nonce → Cryptix.CertiBlake2b.Digest64),
  (∀ (n : Cryptix.CertiAkita.OuterGkr.V2.Nonce),
      hash n = Cryptix.CertiBlake2b.hashWithPersonal personal (pre ++ (↑n ++ post))) →
    Cryptix.CertiAkita.WorkSearch.cached tries personal pre post = Cryptix.CertiAkita.WorkSearch.search tries hash
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WorkSearch.cached_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Key.input_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Key.input_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parse_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.request_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms request_shape

/--
info: 'Cryptix.CertiAkita.OuterAir.request_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms request_length

/--
info: 'Cryptix.CertiAkita.OuterAir.binding_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binding_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.target_eq' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms target_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.same_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.same_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.packed_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_eval

/--
info: 'Cryptix.CertiAkita.OuterAir.powers_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powers_rate

/--
info: 'Cryptix.CertiAkita.OuterAir.gates_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gates_values

/--
info: 'Cryptix.CertiAkita.OuterAir.native_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.leaf_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leaf_eval

/--
info: 'Cryptix.CertiAkita.OuterAir.summand_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms summand_sum

/--
info: 'Cryptix.CertiAkita.OuterAir.partial_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms partial_degree

/--
info: 'Cryptix.CertiAkita.OuterAir.program_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms program_run

/--
info: 'Cryptix.CertiAkita.OuterAir.program_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms program_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.mark_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mark_rate

/--
info: 'Cryptix.CertiAkita.OuterAir.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover

/--
info: 'Cryptix.CertiAkita.OuterAir.verify_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.miss_bound_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms miss_bound_64

/--
info: 'Cryptix.CertiAkita.OuterAir.Prover.generate_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.generate_trace

/--
info: 'Cryptix.CertiAkita.OuterAir.Prover.generate_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.generate_verify

/--
info: 'Cryptix.CertiAkita.OuterAir.Prover.self_check_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.self_check_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Prover.message_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prover.message_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.grid_native_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grid_native_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.decode_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.prove_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.prove_verify

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.public_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.public_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.original_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.original_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.native' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.native

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.modeled_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.modeled_blake

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.alternate_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.alternate_collision

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.pinned_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.pinned_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.pinned_bound_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.pinned_bound_64

/--
info: 'Cryptix.CertiAkita.OuterAir.Cost.exact_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cost.exact_lengths

/--
info: 'Cryptix.CertiAkita.OuterAir.Cost.exact_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cost.exact_queries

/--
info: 'Cryptix.CertiAkita.OuterAir.Cost.exact_compressions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cost.exact_compressions

/--
info: 'Cryptix.CertiAkita.OuterAir.program_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms program_scope

/--
info: 'Cryptix.CertiAkita.OuterAir.adaptive_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_reduction

/--
info: 'Cryptix.CertiAkita.HashPrefix.resume_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.HashPrefix.resume_eq

/--
info: 'Cryptix.CertiAkita.WorkSearch.cached_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WorkSearch.cached_eq
