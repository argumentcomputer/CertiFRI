import CryptixProofs.CertiAkita.V7TailWordsTest

/-!
# Physical query tail statement and axiom checks

The masks, full-message key, ordered call trace, residual buffer and
the projected challenge tuple are verified on the same hash table.
Uniformity of any particular supplied row is a separate question.
-/

open Cryptix.CertiAkita.V7.Tail

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.staged : Cryptix.CertiAkita.V7.Physical.Hash →
  Cryptix.CertiAkita.V7.Physical.State →
    List ℕ → Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.V7.Physical.State :=
fun H s arities poly =>
  (Cryptix.CertiAkita.V7.Physical.challenger H).observeAll s (Cryptix.CertiFRI.Fri.finalMessageMulti arities poly)
-/
#guard_msgs (whitespace := lax) in
#print Words.staged

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.entry : Cryptix.CertiAkita.V7.Physical.Hash →
  Cryptix.CertiAkita.V7.Physical.State →
    List ℕ →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.V7.V7Challenger :=
fun H s arities poly w => (Words.staged H s arities poly).inner.observeBase w
-/
#guard_msgs (whitespace := lax) in
#print Words.entry

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.pending : Cryptix.CertiAkita.V7.Physical.State →
  List ℕ → Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.Goldilocks → ByteArray :=
fun s arities poly w =>
  s.inner.pending ++
    (Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiFRI.Fri.finalMessageMulti arities poly) ++
      Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Observation.base w))
-/
#guard_msgs (whitespace := lax) in
#print Words.pending

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.key : Cryptix.CertiAkita.V7.Physical.State →
  List ℕ →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiAkita.V7.Physical.Key :=
fun s arities poly w =>
  Cryptix.CertiAkita.V7.Physical.Key.absorb (s.inner.round + 1) s.inner.state (Words.pending s arities poly w)
-/
#guard_msgs (whitespace := lax) in
#print Words.key

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.counter : Cryptix.CertiAkita.V7.Physical.Hash →
  UInt64 → Cryptix.CertiFRI.P3.Digest64 → ℕ → UInt64 :=
fun H r d k =>
  (Cryptix.CertiFRI.P3.V7.digest64Words (H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d (k / 8).toUInt64))).getD
    (k % 8) 0
-/
#guard_msgs (whitespace := lax) in
#print Words.counter

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.result : Cryptix.CertiAkita.V7.Physical.Hash →
  Cryptix.CertiAkita.V7.Physical.State →
    List ℕ → Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.Goldilocks → ℕ → ℕ → Bool × List ℕ :=
fun H s arities poly w height n =>
  have ch := Cryptix.CertiAkita.V7.Physical.challenger H;
  have pow := ch.checkWitness (Words.staged H s arities poly) 28 w;
  (pow.1, ch.sampleIndices height n pow.2)
-/
#guard_msgs (whitespace := lax) in
#print Words.result

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Tail.Words.Response : Type :=
Bool × List ℕ
-/
#guard_msgs (whitespace := lax) in
#print Words.Response

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.collect : ℕ →
  Bool → ℕ → List ℕ → Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option Words.Response) :=
fun height ok x x_1 =>
  Nat.brecOn (motive := fun x => List ℕ → Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option Words.Response)) x
    (Words.collect._f height ok) x_1
-/
#guard_msgs (whitespace := lax) in
#print Words.collect

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.reader : ℕ → ℕ → Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option Words.Response) :=
fun height n => Cryptix.CertiFRI.P3.HonestRunOracle.Rd.read fun x => Words.collect height (x.toNat % 2 ^ 28 == 0) n []
-/
#guard_msgs (whitespace := lax) in
#print Words.reader

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.program : Cryptix.CertiFRI.P3.V7.V7Challenger →
  ℕ → ℕ → Cryptix.CertiAkita.V7.Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × Option Words.Response) :=
fun c height n => Cryptix.CertiAkita.V7.Physical.scan (Words.reader height n) c
-/
#guard_msgs (whitespace := lax) in
#print Words.program

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.after : Cryptix.CertiAkita.V7.Physical.Hash →
  ℕ → Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiFRI.P3.V7.V7Challenger :=
fun H x x_1 =>
  Nat.brecOn (motive := fun x => Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiFRI.P3.V7.V7Challenger) x
    (Words.after._f H) x_1
-/
#guard_msgs (whitespace := lax) in
#print Words.after

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.row : Cryptix.CertiAkita.V7.Physical.Hash →
  UInt64 → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.Qrom.Chain.Row 23 :=
fun H r d j =>
  Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d (↑j).toUInt64))
-/
#guard_msgs (whitespace := lax) in
#print Words.row

/--
info: def Cryptix.CertiAkita.V7.Tail.Words.actualRow : Cryptix.CertiAkita.V7.Physical.Hash →
  Cryptix.CertiAkita.V7.Physical.State →
    List ℕ →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiAkita.Qrom.Chain.Row 23 :=
fun H s arities poly w => Words.row H (s.inner.round + 1) (H (Words.key s arities poly w))
-/
#guard_msgs (whitespace := lax) in
#print Words.actualRow

/--
info: Words.pending_ne : ∀ (s : Cryptix.CertiAkita.V7.Physical.State) (arities : List ℕ)
  (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  (Words.pending s arities poly w).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Words.pending_ne

/--
info: Words.ready : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State) (arities : List ℕ)
  (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5), s.ok = true → (Words.staged H s arities poly).ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Words.ready

/--
info: Words.entry_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    have z := Words.entry H s arities poly w;
    z.pending = Words.pending s arities poly w ∧ z.state = s.inner.state ∧ z.round = s.inner.round
-/
#guard_msgs (whitespace := lax) in
#check @Words.entry_eq

/--
info: Words.key_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State) (arities : List ℕ)
  (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true → Cryptix.CertiAkita.V7.Physical.absorbKey (Words.entry H s arities poly w) = Words.key s arities poly w
-/
#guard_msgs (whitespace := lax) in
#check @Words.key_eq

/--
info: Words.flush_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    have z := Words.entry H s arities poly w;
    Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.flush z) =
      { absorbDomain := z.absorbDomain, squeezeDomain := z.squeezeDomain, state := H (Words.key s arities poly w),
        round := s.inner.round + 1, pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }
-/
#guard_msgs (whitespace := lax) in
#check @Words.flush_eq

/--
info: Words.cursor : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State) (arities : List ℕ)
  (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    Cryptix.CertiAkita.V7.Physical.Cursor H (s.inner.round + 1) (H (Words.key s arities poly w)) 0 0
      (Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.flush (Words.entry H s arities poly w)))
-/
#guard_msgs (whitespace := lax) in
#check @Words.cursor

/--
info: Words.counter_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ (k : ℕ),
      Cryptix.CertiAkita.V7.Physical.rawWord H k (Words.entry H s arities poly w) =
        Words.counter H (s.inner.round + 1) (H (Words.key s arities poly w)) k
-/
#guard_msgs (whitespace := lax) in
#check @Words.counter_eq

/--
info: Words.bits : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) {s : Cryptix.CertiAkita.V7.Physical.State},
  s.ok = true →
    ∀ {b : ℕ},
      b ≤ 32 →
        (Cryptix.CertiAkita.V7.Physical.challenger H).sampleBits s b =
          ((Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.word s.inner)).2.toNat % 2 ^ b,
            { inner := (Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.word s.inner)).1 })
-/
#guard_msgs (whitespace := lax) in
#check @Words.bits

/--
info: Words.indices : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) {s : Cryptix.CertiAkita.V7.Physical.State},
  s.ok = true →
    ∀ {b : ℕ},
      b ≤ 32 →
        ∀ (n : ℕ),
          (Cryptix.CertiAkita.V7.Physical.challenger H).sampleIndices b n s =
            List.ofFn fun j => (Cryptix.CertiAkita.V7.Physical.rawWord H (↑j) s.inner).toNat % 2 ^ b
-/
#guard_msgs (whitespace := lax) in
#check @Words.indices

/--
info: Words.grind : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State) (arities : List ℕ)
  (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    have z := Words.entry H s arities poly w;
    (Cryptix.CertiAkita.V7.Physical.challenger H).checkWitness (Words.staged H s arities poly) 28 w =
      ((Cryptix.CertiAkita.V7.Physical.rawWord H 0 z).toNat % 2 ^ 28 == 0,
        { inner := (Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.word z)).1 })
-/
#guard_msgs (whitespace := lax) in
#check @Words.grind

/--
info: Words.result_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ {height : ℕ},
      height ≤ 32 →
        ∀ (n : ℕ),
          have u := Words.counter H (s.inner.round + 1) (H (Words.key s arities poly w));
          Words.result H s arities poly w height n =
            ((u 0).toNat % 2 ^ 28 == 0, List.ofFn fun j => (u (↑j + 1)).toNat % 2 ^ height)
-/
#guard_msgs (whitespace := lax) in
#check @Words.result_eq

/--
info: Words.collect_bound : ∀ (height : ℕ) (ok : Bool) (n : ℕ) (acc : List ℕ),
  Cryptix.CertiAkita.V7Sample.Within n (Words.collect height ok n acc)
-/
#guard_msgs (whitespace := lax) in
#check @Words.collect_bound

/--
info: Words.reader_bound : ∀ (height n : ℕ), Cryptix.CertiAkita.V7Sample.Within (n + 1) (Words.reader height n)
-/
#guard_msgs (whitespace := lax) in
#check @Words.reader_bound

/--
info: Words.bound : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (height n : ℕ),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Words.program c height n) ((n + 8) / 8 + 1)
-/
#guard_msgs (whitespace := lax) in
#check @Words.bound

/--
info: Words.after_succ : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Words.after H (n + 1) c =
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.word (Words.after H n c))).1
-/
#guard_msgs (whitespace := lax) in
#check @Words.after_succ

/--
info: Words.after_flush : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Words.after H (n + 1) (Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.flush c)) =
    Words.after H (n + 1) c
-/
#guard_msgs (whitespace := lax) in
#check @Words.after_flush

/--
info: Words.advance : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) {c : Cryptix.CertiFRI.P3.V7.V7Challenger} {r : UInt64}
  {d : Cryptix.CertiFRI.P3.Digest64} {i : ℕ},
  Cryptix.CertiAkita.V7.Physical.Cursor H r d 0 i c →
    ∀ (n : ℕ), Cryptix.CertiAkita.V7.Physical.Cursor H r d 0 (i + n) (Words.after H n c)
-/
#guard_msgs (whitespace := lax) in
#check @Words.advance

/--
info: Words.collect_run : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (height : ℕ) (ok : Bool) (n : ℕ) (acc : List ℕ)
  (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.scan (Words.collect height ok n acc) c) =
    (Words.after H n c,
      some (ok, acc.reverse ++ List.ofFn fun j => (Cryptix.CertiAkita.V7.Physical.rawWord H (↑j) c).toNat % 2 ^ height))
-/
#guard_msgs (whitespace := lax) in
#check @Words.collect_run

/--
info: Words.collect_consumed : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (height : ℕ) (ok : Bool) (n : ℕ) (acc : List ℕ)
  (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiAkita.V7.Physical.consumed H (Words.collect height ok n acc) c = n
-/
#guard_msgs (whitespace := lax) in
#check @Words.collect_consumed

/--
info: Words.consumed : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (height n : ℕ),
  Cryptix.CertiAkita.V7.Physical.consumed H (Words.reader height n) c = n + 1
-/
#guard_msgs (whitespace := lax) in
#check @Words.consumed

/--
info: Words.run : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (height n : ℕ),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Words.program c height n) =
    (Words.after H (n + 1) c,
      some
        ((Cryptix.CertiAkita.V7.Physical.rawWord H 0 c).toNat % 2 ^ 28 == 0,
          List.ofFn fun j => (Cryptix.CertiAkita.V7.Physical.rawWord H (↑j + 1) c).toNat % 2 ^ height))
-/
#guard_msgs (whitespace := lax) in
#check @Words.run

/--
info: Words.trace_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (height n : ℕ),
  have u := Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.flush c);
  Cryptix.CertiAkita.OracleReplay.trace H (Words.program c height n) =
    Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.Physical.flush c) ++
      Cryptix.CertiAkita.V7.Physical.sequence H u (Cryptix.CertiAkita.V7.Physical.needed u (n + 1))
-/
#guard_msgs (whitespace := lax) in
#check @Words.trace_eq

/--
info: Words.after_data : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) {c : Cryptix.CertiFRI.P3.V7.V7Challenger} {r : UInt64}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.Physical.Cursor H r d 0 0
      (Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.flush c)) →
    ∀ (n : ℕ),
      have out := Words.after H (n + 1) c;
      out.pending.size = 0 ∧
        out.round = r ∧
          out.state = d ∧
            out.outWords =
                Cryptix.CertiFRI.P3.V7.digest64Words
                  (H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d (n / 8).toUInt64)) ∧
              out.outPos = n % 8 + 1 ∧ out.squeezeCtr = (n / 8).toUInt64 + 1
-/
#guard_msgs (whitespace := lax) in
#check @Words.after_data

/--
info: Words.row_word : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : Fin 192), word (Words.row H r d) i = Words.counter H r d ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Words.row_word

/--
info: Words.ignore_padding : ∀ (height : ℕ) {u v : Cryptix.CertiAkita.Qrom.Chain.Row 23},
  (∀ (k : Fin 192), ↑k < 188 → word u k = word v k) → projection height u = projection height v
-/
#guard_msgs (whitespace := lax) in
#check @Words.ignore_padding

/--
info: Words.projected : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ {height : ℕ},
      height ≤ 32 →
        have v := projection height (Words.actualRow H s arities poly w);
        Words.result H s arities poly w height 187 = (↑v.1 == 0, List.ofFn fun i => ↑(v.2 i))
-/
#guard_msgs (whitespace := lax) in
#check @Words.projected

/--
info: Words.program_eq : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ {height : ℕ},
      height ≤ 32 →
        ∀ (n : ℕ),
          have z := Words.entry H s arities poly w;
          Cryptix.CertiFRI.Oracle.OracleComp.run H (Words.program z height n) =
            (Words.after H (n + 1) z, some (Words.result H s arities poly w height n))
-/
#guard_msgs (whitespace := lax) in
#check @Words.program_eq

/--
info: Words.program_projection : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ {height : ℕ},
      height ≤ 32 →
        have z := Words.entry H s arities poly w;
        have v := projection height (Words.actualRow H s arities poly w);
        Cryptix.CertiFRI.Oracle.OracleComp.run H (Words.program z height 187) =
          (Words.after H 188 z, some (↑v.1 == 0, List.ofFn fun i => ↑(v.2 i)))
-/
#guard_msgs (whitespace := lax) in
#check @Words.program_projection

/--
info: Words.program_trace : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ (height n : ℕ),
      have k := Words.key s arities poly w;
      Cryptix.CertiAkita.OracleReplay.trace H (Words.program (Words.entry H s arities poly w) height n) =
        (k, H k) ::
          List.ofFn fun i =>
            have q := Cryptix.CertiAkita.V7.Physical.Key.squeeze (s.inner.round + 1) (H k) (↑i).toUInt64;
            (q, H q)
-/
#guard_msgs (whitespace := lax) in
#check @Words.program_trace

/--
info: Words.dynamic_trace : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ (height : ℕ),
      have k := Words.key s arities poly w;
      Cryptix.CertiAkita.OracleReplay.trace H (Words.program (Words.entry H s arities poly w) height 187) =
        (k, H k) ::
          List.ofFn fun i =>
            have q := Cryptix.CertiAkita.V7.Physical.Key.squeeze (s.inner.round + 1) (H k) (↑i).toUInt64;
            (q, H q)
-/
#guard_msgs (whitespace := lax) in
#check @Words.dynamic_trace

/--
info: Words.dynamic_length : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    ∀ (height : ℕ),
      (Cryptix.CertiAkita.OracleReplay.trace H (Words.program (Words.entry H s arities poly w) height 187)).length = 25
-/
#guard_msgs (whitespace := lax) in
#check @Words.dynamic_length

/--
info: Words.dynamic_bound : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks)
  (height : ℕ),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Words.program (Words.entry H s arities poly w) height 187) 25
-/
#guard_msgs (whitespace := lax) in
#check @Words.dynamic_bound

/--
info: Words.dynamic_end : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash) (s : Cryptix.CertiAkita.V7.Physical.State)
  (arities : List ℕ) (poly : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (w : Cryptix.CertiFRI.P3.Goldilocks),
  s.ok = true →
    have v := Words.after H 188 (Words.entry H s arities poly w);
    v.pending.size = 0 ∧
      v.round = s.inner.round + 1 ∧
        v.state = H (Words.key s arities poly w) ∧
          v.outWords =
              Cryptix.CertiFRI.P3.V7.digest64Words (H (Cryptix.CertiAkita.V7.Physical.Key.squeeze v.round v.state 23)) ∧
            v.outPos = 4 ∧ v.squeezeCtr = 24 ∧ v.outWords.size - v.outPos = 4
-/
#guard_msgs (whitespace := lax) in
#check @Words.dynamic_end

/--
info: @Words.bit_accounting : ∀ {height : ℕ},
  height ≤ 32 → 28 + 187 * height ≤ 6012 ∧ 28 + 187 * height + (64 - 28 + 187 * (64 - height)) + 4 * 64 = 24 * 512
-/
#guard_msgs (whitespace := lax) in
#check @Words.bit_accounting

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.pending_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.pending_ne

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.ready

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.entry_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.key_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.key_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.flush_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.cursor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.cursor

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.counter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.counter_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.bits

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.indices

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.grind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.grind

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.result_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.result_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.collect_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.collect_bound

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.reader_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.reader_bound

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.bound

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.after_succ' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.after_succ

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.after_flush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.after_flush

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.advance

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.collect_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.collect_run

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.collect_consumed' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.collect_consumed

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.consumed' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.consumed

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.run

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.trace_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.after_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.after_data

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.row_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.row_word

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.ignore_padding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.ignore_padding

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.projected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.projected

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.program_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.program_eq

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.program_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.program_projection

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.program_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.program_trace

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.dynamic_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.dynamic_trace

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.dynamic_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.dynamic_length

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.dynamic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.dynamic_bound

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.dynamic_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.dynamic_end

/--
info: 'Cryptix.CertiAkita.V7.Tail.Words.bit_accounting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Words.bit_accounting
