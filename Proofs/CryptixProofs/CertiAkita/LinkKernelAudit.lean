import CryptixProofs.CertiAkita.LinkResult

/-! Quadratic sumcheck replay, sign histograms and public coefficients. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.LinkKernel.signed : ℤ → Cryptix.CertiAkita.Fp128.F :=
fun x =>
  match x with
  | Int.ofNat n => Fin.ofNat Cryptix.CertiAkita.Fp128.q n
  | Int.negSucc n => -Fin.ofNat Cryptix.CertiAkita.Fp128.q (n + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.signed

/--
info: def Cryptix.CertiAkita.LinkKernel.horner : Cryptix.CertiAkita.Fp128.F → Array ℤ → Cryptix.CertiAkita.Fp128.F :=
fun r values => Array.foldr (fun v acc => Cryptix.CertiAkita.LinkKernel.signed v + r * acc) 0 values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.horner

/--
info: def Cryptix.CertiAkita.LinkKernel.initial : Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.Fp128.F :=
fun t =>
  have rows :=
    Array.ofFn fun k =>
      Cryptix.CertiAkita.LinkKernel.horner t.r
        (t.moments.extract (↑k * Cryptix.CertiAkita.LinkWire.momentCount)
          ((↑k + 1) * Cryptix.CertiAkita.LinkWire.momentCount));
  Array.foldr (fun v acc => v + t.s * acc) 0 rows + t.w * Cryptix.CertiAkita.LinkKernel.horner t.w t.reports
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.initial

/--
info: def Cryptix.CertiAkita.LinkKernel.final? : Cryptix.CertiAkita.LinkWire.Transcript → Option Cryptix.CertiAkita.Fp128.F :=
fun t => Cryptix.CertiAkita.BookSum.replay? t.nv 2 (Cryptix.CertiAkita.LinkKernel.initial t) none t.bodies t.point
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.final?

/--
info: def Cryptix.CertiAkita.LinkKernel.byteValues : Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun r =>
  (have out := Array.mkEmpty 2048;
    have pow := 1;
    do
    let __s ←
      forIn [:8] (out, pow) fun j __s =>
          have out := __s.1;
          have pow := __s.2;
          have out := out.push 0;
          do
          let __s ←
            forIn [:8] (out, pow) fun b __s =>
                have out := __s.1;
                have pow := __s.2;
                do
                let __s ←
                  forIn [:2 ^ b] out fun i __s =>
                      have out := __s;
                      have out := out.push (out.getD (j * 256 + i) 0 + pow);
                      pure (ForInStep.yield out)
                have out : Array Cryptix.CertiAkita.Fp128.F := __s
                have pow : Cryptix.CertiAkita.Fp128.F := pow * r
                pure (ForInStep.yield (out, pow))
          have out : Array Cryptix.CertiAkita.Fp128.F := __s.1
          have pow : Cryptix.CertiAkita.Fp128.F := __s.2
          pure (ForInStep.yield (out, pow))
    have out : Array Cryptix.CertiAkita.Fp128.F := __s.1
    pure out).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.byteValues

/--
info: def Cryptix.CertiAkita.LinkKernel.bits : Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun table word =>
  (have acc := 0;
    do
    let __s ←
      forIn [:8] acc fun i __s =>
          have acc := __s;
          have acc := acc + table.getD (256 * i + word >>> (i * 8) % 256) 0;
          pure (ForInStep.yield acc)
    have acc : Cryptix.CertiAkita.Fp128.F := __s
    pure acc).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.bits

/--
info: def Cryptix.CertiAkita.LinkKernel.byteCount : ℕ :=
Cryptix.CertiAkita.LinkWire.reportCount / 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.byteCount

/--
info: def Cryptix.CertiAkita.LinkKernel.readSigns : Array ℕ → Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun counts total =>
  Array.ofFn fun i =>
    (have sum := 0;
      do
      let __s ←
        forIn [:256] sum fun b __s =>
            have sum := __s;
            if b.testBit (↑i % 8) = true then
              have sum := sum + counts.getD (256 * (↑i / 8) + b) 0;
              pure (ForInStep.yield sum)
            else pure (ForInStep.yield sum)
      have sum : ℕ := __s
      pure (Fin.ofNat Cryptix.CertiAkita.Fp128.q (sum + sum) - total)).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.readSigns

/--
info: structure Cryptix.CertiAkita.LinkKernel.Partial : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkKernel.Partial.coeffs : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkKernel.Partial.signs : Array Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.LinkKernel.Partial.mk (coeffs signs : Array Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.LinkKernel.Partial
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.Partial

/--
info: def Cryptix.CertiAkita.LinkKernel.marginal : Cryptix.CertiFRI.P3.Digest64 →
  ℕ →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.LinkKernel.Partial :=
fun seed side table weights axis =>
  (have counts := Array.replicate (256 * Cryptix.CertiAkita.LinkKernel.byteCount) 0;
    have coeffs := Array.replicate 5 0;
    have total := 0;
    do
    let __s ←
      forIn [:axis.size] (counts, coeffs, total) fun i __s =>
          have counts := __s.1;
          have __s := __s.2;
          have coeffs := __s.1;
          have total := __s.2;
          have v := weights.getD i 0;
          have vec := (axis.getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toBasis;
          do
          let __s ←
            forIn [:5] coeffs fun k __s =>
                have coeffs := __s;
                have x :=
                  Cryptix.CertiAkita.LinkKernel.bits table (vec.getD k Cryptix.CertiFRI.P3.Goldilocks.zero).toNat;
                have coeffs := coeffs.modify k fun x_1 => x_1 + v * x;
                pure (ForInStep.yield coeffs)
          have coeffs : Array Cryptix.CertiAkita.Fp128.F := __s
          have bytes : ByteArray := Cryptix.CertiAkita.LinkWire.signBytes seed side i
          let __s ←
            forIn [:Cryptix.CertiAkita.LinkKernel.byteCount] counts fun j __s =>
                have counts := __s;
                have b := bytes[j]?.getD 0;
                have counts := counts.modify (256 * j + b.toNat) fun x => x + ↑v;
                pure (ForInStep.yield counts)
          have counts : Array ℕ := __s
          have total : Cryptix.CertiAkita.Fp128.F := total + v
          pure (ForInStep.yield (counts, coeffs, total))
    have counts : Array ℕ := __s.1
    have __s : Array Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Fp128.F := __s.2
    have coeffs : Array Cryptix.CertiAkita.Fp128.F := __s.1
    have total : Cryptix.CertiAkita.Fp128.F := __s.2
    pure { coeffs := coeffs, signs := Cryptix.CertiAkita.LinkKernel.readSigns counts total }).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.marginal

/--
info: def Cryptix.CertiAkita.LinkKernel.weighted : Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.Fp128.F :=
fun s w l h =>
  (have acc := 0;
    do
    let __s ←
      forIn [:5] acc fun a __s =>
          have acc := __s;
          do
          let __s ←
            forIn [:5] acc fun b __s =>
                have acc := __s;
                have mul := if 5 ≤ a + b then 3 else 1;
                have acc := acc + mul * l.coeffs.getD a 0 * h.coeffs.getD b 0 * s ^ ((a + b) % 5);
                pure (ForInStep.yield acc)
          have acc : Cryptix.CertiAkita.Fp128.F := __s
          pure (ForInStep.yield acc)
    have acc : Cryptix.CertiAkita.Fp128.F := __s
    have signs : Cryptix.CertiAkita.Fp128.F := 0
    let __s ←
      forIn [:Cryptix.CertiAkita.LinkWire.reportCount] signs fun j __s =>
          have signs := __s;
          have i := Cryptix.CertiAkita.LinkWire.reportCount - 1 - j;
          have signs := (signs + l.signs.getD i 0 * h.signs.getD i 0) * w;
          pure (ForInStep.yield signs)
    have signs : Cryptix.CertiAkita.Fp128.F := __s
    pure (4 * acc + signs)).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.weighted

/--
info: def Cryptix.CertiAkita.LinkKernel.weight? : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiAkita.LinkAxis.Axes → Option Cryptix.CertiAkita.Fp128.F :=
fun t axes => do
  guard (((t.nv == 30 || t.nv == 32) && t.point.size == t.nv) = true)
  have k : ℕ := t.nv / 2
  guard ((axes.a.size == 2 ^ k && axes.b.size == 2 ^ k) = true)
  have table : Array Cryptix.CertiAkita.Fp128.F := Cryptix.CertiAkita.LinkKernel.byteValues t.r
  have l : Cryptix.CertiAkita.LinkKernel.Partial :=
    Cryptix.CertiAkita.LinkKernel.marginal t.seed 0 table (Cryptix.CertiAkita.BookScan.eqs (t.point.extract 0 k)) axes.a
  have h : Cryptix.CertiAkita.LinkKernel.Partial :=
    Cryptix.CertiAkita.LinkKernel.marginal t.seed 1 table (Cryptix.CertiAkita.BookScan.eqs (t.point.extract k t.nv))
      axes.b
  pure (Cryptix.CertiAkita.LinkKernel.weighted t.s t.w l h)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.weight?

/--
info: def Cryptix.CertiAkita.LinkKernel.check : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.Fp128.F → Bool :=
fun t axes value =>
  match Cryptix.CertiAkita.LinkKernel.final? t, Cryptix.CertiAkita.LinkKernel.weight? t axes with
  | some claim, some weight => decide (claim = value * weight)
  | x, x_1 => false
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.check

/--
info: def Cryptix.CertiAkita.LinkKernel.wordPoly : Cryptix.CertiAkita.BookSum.K → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun r word => ∑ u, if word.testBit ↑u = true then r ^ ↑u else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.wordPoly

/--
info: def Cryptix.CertiAkita.LinkKernel.Coefficients : {I : Type} →
  [Fintype I] →
    Cryptix.CertiAkita.LinkKernel.Partial →
      (I → Cryptix.CertiAkita.LinkLift.K) → (I → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiAkita.LinkLift.K → Prop :=
fun {I} [Fintype I] p z A r =>
  p.coeffs.size = 5 ∧
    ∀ (a : Fin 5),
      Cryptix.CertiAkita.Fp128.Ext.scalar (p.coeffs.getD (↑a) 0) = Cryptix.CertiAkita.LinkCombined.linear z A r a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.Coefficients

/--
info: def Cryptix.CertiAkita.LinkKernel.Signs : {I : Type} →
  [Fintype I] →
    Cryptix.CertiAkita.LinkKernel.Partial → (I → Cryptix.CertiAkita.LinkLift.K) → (Fin 704 → I → Bool) → Prop :=
fun {I} [Fintype I] p z d =>
  p.signs.size = 704 ∧
    ∀ (k : Fin 704),
      Cryptix.CertiAkita.Fp128.Ext.scalar (p.signs.getD (↑k) 0) = Cryptix.CertiAkita.LinkCombined.signAxis z d k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.Signs

/--
info: def Cryptix.CertiAkita.LinkKernel.countStep : ByteArray → Cryptix.CertiAkita.Fp128.F → Array ℕ → ℕ → Array ℕ :=
fun bytes v counts j => counts.modify (256 * j + (bytes[j]?.getD 0).toNat) fun x => x + ↑v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.countStep

/--
info: def Cryptix.CertiAkita.LinkKernel.tally : Cryptix.CertiFRI.P3.Digest64 →
  ℕ → Array Cryptix.CertiAkita.Fp128.F → Array ℕ → ℕ → Array ℕ :=
fun seed side weights counts i =>
  List.foldl
    (Cryptix.CertiAkita.LinkKernel.countStep (Cryptix.CertiAkita.LinkWire.signBytes seed side i) (weights.getD i 0))
    counts (List.range Cryptix.CertiAkita.LinkKernel.byteCount)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.tally

/--
info: def Cryptix.CertiAkita.LinkKernel.histogram : Cryptix.CertiFRI.P3.Digest64 →
  ℕ → Array Cryptix.CertiAkita.Fp128.F → ℕ → Array ℕ :=
fun seed side weights n =>
  List.foldl (Cryptix.CertiAkita.LinkKernel.tally seed side weights)
    (Array.replicate (256 * Cryptix.CertiAkita.LinkKernel.byteCount) 0) (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.histogram

/--
info: def Cryptix.CertiAkita.LinkKernel.total : Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun weights n => List.foldl (fun s i => s + weights.getD i 0) 0 (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.total

/--
info: def Cryptix.CertiAkita.LinkKernel.contribution : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiFRI.P3.GoldilocksExt5 → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun table weights axis i k =>
  have vec := (axis.getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toBasis;
  weights.getD i 0 * Cryptix.CertiAkita.LinkKernel.bits table (vec.getD k Cryptix.CertiFRI.P3.Goldilocks.zero).toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.contribution

/--
info: def Cryptix.CertiAkita.LinkKernel.update : (ℕ → Cryptix.CertiAkita.Fp128.F) →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun f coeffs k => coeffs.modify k fun x => x + f k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.update

/--
info: def Cryptix.CertiAkita.LinkKernel.addLimbs : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Array Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun table weights axis coeffs i =>
  List.foldl (Cryptix.CertiAkita.LinkKernel.update (Cryptix.CertiAkita.LinkKernel.contribution table weights axis i))
    coeffs (List.range 5)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.addLimbs

/--
info: def Cryptix.CertiAkita.LinkKernel.coefficients : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiFRI.P3.GoldilocksExt5 → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun table weights axis n =>
  List.foldl (Cryptix.CertiAkita.LinkKernel.addLimbs table weights axis) (Array.replicate 5 0) (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.coefficients

/--
info: def Cryptix.CertiAkita.LinkKernel.bytePoly : Cryptix.CertiAkita.BookSum.K → ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun r j n x => ∑ b ∈ Finset.range n, if x.testBit b = true then r ^ (j * 8 + b) else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.bytePoly

/--
info: def Cryptix.CertiAkita.LinkKernel.grow : ℕ →
  Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun base p xs n => List.foldl (fun a i => a.push (a.getD (base + i) 0 + p)) xs (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.grow

/--
info: @[reducible] def Cryptix.CertiAkita.LinkKernel.ByteState : Type :=
Array Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Fp128.F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.ByteState

/--
info: def Cryptix.CertiAkita.LinkKernel.byteStep : Cryptix.CertiAkita.Fp128.F →
  ℕ → Cryptix.CertiAkita.LinkKernel.ByteState → ℕ → Cryptix.CertiAkita.LinkKernel.ByteState :=
fun r j s b => (Cryptix.CertiAkita.LinkKernel.grow (j * 256) s.2 s.1 (2 ^ b), s.2 * r)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.byteStep

/--
info: def Cryptix.CertiAkita.LinkKernel.byte : Cryptix.CertiAkita.Fp128.F →
  ℕ → Cryptix.CertiAkita.LinkKernel.ByteState → ℕ → Cryptix.CertiAkita.LinkKernel.ByteState :=
fun r j s n => List.foldl (Cryptix.CertiAkita.LinkKernel.byteStep r j) (s.1.push 0, s.2) (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.byte

/--
info: def Cryptix.CertiAkita.LinkKernel.pairTerm : Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.LinkKernel.Partial → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun s l h a b =>
  have m := if 5 ≤ a + b then 3 else 1;
  m * l.coeffs.getD a 0 * h.coeffs.getD b 0 * s ^ ((a + b) % 5)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.pairTerm

/--
info: def Cryptix.CertiAkita.LinkKernel.momentProduct : Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.Fp128.F :=
fun s l h =>
  List.foldl
    (fun acc a => List.foldl (fun v b => v + Cryptix.CertiAkita.LinkKernel.pairTerm s l h a b) acc (List.range 5)) 0
    (List.range 5)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.momentProduct

/--
info: def Cryptix.CertiAkita.LinkKernel.reverseProduct : ℕ →
  (ℕ → Cryptix.CertiAkita.Fp128.F) →
    Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun n f w init => List.foldl (fun acc j => (acc + f (n - 1 - j)) * w) init (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.reverseProduct

/--
info: def Cryptix.CertiAkita.LinkKernel.signProduct : Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.LinkKernel.Partial → Cryptix.CertiAkita.Fp128.F :=
fun w l h =>
  Cryptix.CertiAkita.LinkKernel.reverseProduct Cryptix.CertiAkita.LinkWire.reportCount
    (fun i => l.signs.getD i 0 * h.signs.getD i 0) w 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.signProduct

/--
info: def Cryptix.CertiAkita.LinkKernel.octet : ByteArray → ℕ → ℕ :=
fun bytes j => (bytes[j]?.getD 0).toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.octet

/--
info: def Cryptix.CertiAkita.LinkKernel.countAt : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ℕ → ℕ :=
fun seed side i k => Cryptix.CertiAkita.LinkKernel.octet (Cryptix.CertiAkita.LinkWire.signBytes seed side i) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.countAt

/--
info: def Cryptix.CertiAkita.LinkKernel.selected : Array ℕ → ℕ → ℕ → ℕ :=
fun counts k b => if b.testBit (k % 8) = true then counts.getD (256 * (k / 8) + b) 0 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.selected

/--
info: def Cryptix.CertiAkita.LinkKernel.positive : Cryptix.CertiFRI.P3.Digest64 →
  ℕ → Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ :=
fun seed side weights i k =>
  if (Cryptix.CertiAkita.LinkKernel.countAt seed side i (k / 8)).testBit (k % 8) = true then ↑(weights.getD i 0) else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.positive

/--
info: def Cryptix.CertiAkita.LinkKernel.Replay : ℕ →
  Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.Fp128.F → Prop :=
fun nv t last =>
  ∃ start,
    Cryptix.CertiAkita.Fp128.Ext.scalar start = Cryptix.CertiAkita.LinkKernel.claim t ∧
      Cryptix.CertiAkita.BookSum.Accepted nv 2 start none t.bodies t.point last
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.Replay

/--
info: def Cryptix.CertiAkita.LinkKernel.reports : Cryptix.CertiAkita.LinkWire.Transcript → Fin 704 → ℤ :=
fun t i => t.reports.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.reports

/--
info: def Cryptix.CertiAkita.LinkKernel.claim : Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.BookSum.K :=
fun t =>
  Cryptix.CertiAkita.LinkSign.mix
    (Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
      (Cryptix.CertiAkita.Fp128.Ext.scalar t.r) (Cryptix.CertiAkita.Fp128.Ext.scalar t.s))
    (Cryptix.CertiAkita.LinkSign.claimed (Cryptix.CertiAkita.LinkKernel.reports t))
    (Cryptix.CertiAkita.Fp128.Ext.scalar t.w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.claim

/--
info: def Cryptix.CertiAkita.LinkKernel.component : Cryptix.CertiAkita.LinkWire.Transcript →
  Fin 5 → Cryptix.CertiAkita.Fp128.F :=
fun t k =>
  Cryptix.CertiAkita.LinkKernel.horner t.r
    (t.moments.extract (↑k * Cryptix.CertiAkita.LinkWire.momentCount)
      ((↑k + 1) * Cryptix.CertiAkita.LinkWire.momentCount))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.component

/--
info: def Cryptix.CertiAkita.LinkKernel.constant : Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.Fp128.F :=
fun t => Array.foldr (fun v acc => v + t.s * acc) 0 (Array.ofFn (Cryptix.CertiAkita.LinkKernel.component t))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkKernel.constant

/--
info: Cryptix.CertiAkita.LinkKernel.check_iff : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (axes : Cryptix.CertiAkita.LinkAxis.Axes) (value : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.LinkKernel.check t axes value = true ↔
    ∃ claim weight,
      Cryptix.CertiAkita.LinkKernel.final? t = some claim ∧
        Cryptix.CertiAkita.LinkKernel.weight? t axes = some weight ∧ claim = value * weight
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.check_iff

/--
info: @Cryptix.CertiAkita.LinkKernel.marginal_eqs : ∀ {seed : Cryptix.CertiFRI.P3.Digest64} {side n : ℕ}
  {r : Cryptix.CertiAkita.Fp128.F} {point : Array Cryptix.CertiAkita.Fp128.F}
  {axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5},
  axis.size = n →
    2 ^ point.size = n →
      Cryptix.CertiAkita.LinkKernel.Coefficients
        (Cryptix.CertiAkita.LinkKernel.marginal seed side (Cryptix.CertiAkita.LinkKernel.byteValues r)
          (Cryptix.CertiAkita.BookScan.eqs point) axis)
        (fun i => Cryptix.CertiAkita.BookRhs.basis point ↑i)
        (fun i => (axis.getD (↑i) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel)
        (Cryptix.CertiAkita.Fp128.Ext.scalar r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.marginal_eqs

/--
info: @Cryptix.CertiAkita.LinkKernel.weighted_public : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  {s w : Cryptix.CertiAkita.Fp128.F} {r : Cryptix.CertiAkita.BookSum.K} {l h : Cryptix.CertiAkita.LinkKernel.Partial}
  {u : I → Cryptix.CertiAkita.BookSum.K} {v : J → Cryptix.CertiAkita.BookSum.K} {A : I → Cryptix.CertiFRI.P3.Fp5Model}
  {B : J → Cryptix.CertiFRI.P3.Fp5Model} {draws : Cryptix.CertiAkita.LinkSign.Signs I J},
  Cryptix.CertiAkita.LinkKernel.Coefficients l u A r →
    Cryptix.CertiAkita.LinkKernel.Coefficients h v B r →
      (Cryptix.CertiAkita.LinkKernel.Signs l u fun k => (draws k).1) →
        (Cryptix.CertiAkita.LinkKernel.Signs h v fun k => (draws k).2) →
          Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.weighted s w l h) =
            ∑ i,
              ∑ j,
                u i * v j *
                  Cryptix.CertiAkita.LinkCombined.publicWeight A B draws r (Cryptix.CertiAkita.Fp128.Ext.scalar s)
                    (Cryptix.CertiAkita.Fp128.Ext.scalar w) i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.weighted_public

/--
info: Cryptix.CertiAkita.LinkKernel.byteValues_size : ∀ (r : Cryptix.CertiAkita.Fp128.F),
  (Cryptix.CertiAkita.LinkKernel.byteValues r).size = 2048
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.byteValues_size

/--
info: Cryptix.CertiAkita.LinkKernel.byteValues_at : ∀ (r : Cryptix.CertiAkita.Fp128.F) (j x : ℕ),
  j < 8 →
    x < 256 →
      Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.LinkKernel.byteValues r).getD (256 * j + x) 0) =
        Cryptix.CertiAkita.LinkKernel.bytePoly (Cryptix.CertiAkita.Fp128.Ext.scalar r) j 8 x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.byteValues_at

/--
info: Cryptix.CertiAkita.LinkKernel.fold_sum : ∀ (n : ℕ) (step : Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F)
  (term : ℕ → Cryptix.CertiAkita.BookSum.K) (init : Cryptix.CertiAkita.Fp128.F),
  (∀ (a : Cryptix.CertiAkita.Fp128.F),
      ∀ i < n, Cryptix.CertiAkita.Fp128.Ext.scalar (step a i) = Cryptix.CertiAkita.Fp128.Ext.scalar a + term i) →
    Cryptix.CertiAkita.Fp128.Ext.scalar (List.foldl step init (List.range n)) =
      Cryptix.CertiAkita.Fp128.Ext.scalar init + ∑ i, term ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.fold_sum

/--
info: Cryptix.CertiAkita.LinkKernel.split_word : ∀ (r : Cryptix.CertiAkita.BookSum.K) (word : ℕ),
  ∑ j, Cryptix.CertiAkita.LinkKernel.bytePoly r (↑j) 8 (word >>> (↑j * 8) % 256) =
    Cryptix.CertiAkita.LinkKernel.wordPoly r word
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.split_word

/--
info: Cryptix.CertiAkita.LinkKernel.scalar_bits : ∀ (r : Cryptix.CertiAkita.Fp128.F) (word : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.LinkKernel.bits (Cryptix.CertiAkita.LinkKernel.byteValues r) word) =
    Cryptix.CertiAkita.LinkKernel.wordPoly (Cryptix.CertiAkita.Fp128.Ext.scalar r) word
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.scalar_bits

/--
info: Cryptix.CertiAkita.LinkKernel.component_word : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5) (a : Fin 5),
  (x.toBasis.getD (↑a) Cryptix.CertiFRI.P3.Goldilocks.zero).toNat =
    ZMod.val (Cryptix.CertiAkita.LinkLift.component x.toModel a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.component_word

/--
info: Cryptix.CertiAkita.LinkKernel.bits_left : ∀ (r : Cryptix.CertiAkita.Fp128.F) (x : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (a : Fin 5),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.LinkKernel.bits (Cryptix.CertiAkita.LinkKernel.byteValues r)
        (x.toBasis.getD (↑a) Cryptix.CertiFRI.P3.Goldilocks.zero).toNat) =
    Cryptix.CertiAkita.LinkLift.left x.toModel (Cryptix.CertiAkita.Fp128.Ext.scalar r) a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.bits_left

/--
info: Cryptix.CertiAkita.LinkKernel.coefficients_spec : ∀ (table weights : Array Cryptix.CertiAkita.Fp128.F)
  (axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (n : ℕ),
  (Cryptix.CertiAkita.LinkKernel.coefficients table weights axis n).size = 5 ∧
    ∀ (k : Fin 5),
      Cryptix.CertiAkita.Fp128.Ext.scalar
          ((Cryptix.CertiAkita.LinkKernel.coefficients table weights axis n).getD (↑k) 0) =
        ∑ i, Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.contribution table weights axis ↑i ↑k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.coefficients_spec

/--
info: @Cryptix.CertiAkita.LinkKernel.marginal_coeffs : ∀ {seed : Cryptix.CertiFRI.P3.Digest64} {side n : ℕ}
  {r : Cryptix.CertiAkita.Fp128.F} {weights : Array Cryptix.CertiAkita.Fp128.F}
  {axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {z : Fin n → Cryptix.CertiAkita.BookSum.K}
  {A : Fin n → Cryptix.CertiFRI.P3.Fp5Model},
  axis.size = n →
    (∀ (i : Fin n), Cryptix.CertiAkita.Fp128.Ext.scalar (weights.getD (↑i) 0) = z i) →
      (∀ (i : Fin n), (axis.getD (↑i) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel = A i) →
        Cryptix.CertiAkita.LinkKernel.Coefficients
          (Cryptix.CertiAkita.LinkKernel.marginal seed side (Cryptix.CertiAkita.LinkKernel.byteValues r) weights axis) z
          A (Cryptix.CertiAkita.Fp128.Ext.scalar r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.marginal_coeffs

/--
info: @Cryptix.CertiAkita.LinkKernel.range_fold : ∀ {T : Type} (n : ℕ) (init : T) (f : ℕ → T → T),
  (forIn [:n] init fun i x => pure (ForInStep.yield (f i x))) = pure (List.foldl (fun x i => f i x) init (List.range n))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.range_fold

/--
info: Cryptix.CertiAkita.LinkKernel.marginal_eq : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ)
  (table weights : Array Cryptix.CertiAkita.Fp128.F) (axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  Cryptix.CertiAkita.LinkKernel.marginal seed side table weights axis =
    { coeffs := Cryptix.CertiAkita.LinkKernel.coefficients table weights axis axis.size,
      signs :=
        Cryptix.CertiAkita.LinkKernel.readSigns (Cryptix.CertiAkita.LinkKernel.histogram seed side weights axis.size)
          (Cryptix.CertiAkita.LinkKernel.total weights axis.size) }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.marginal_eq

/--
info: Cryptix.CertiAkita.LinkKernel.marginal_signs : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ)
  (table weights : Array Cryptix.CertiAkita.Fp128.F) (axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Cryptix.CertiAkita.LinkKernel.marginal seed side table weights axis).signs =
    Cryptix.CertiAkita.LinkKernel.readSigns (Cryptix.CertiAkita.LinkKernel.histogram seed side weights axis.size)
      (Cryptix.CertiAkita.LinkKernel.total weights axis.size)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.marginal_signs

/--
info: Cryptix.CertiAkita.LinkKernel.byte_low : ∀ (r : Cryptix.CertiAkita.BookSum.K) (j n x : ℕ),
  x < 2 ^ n → Cryptix.CertiAkita.LinkKernel.bytePoly r j (n + 1) x = Cryptix.CertiAkita.LinkKernel.bytePoly r j n x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.byte_low

/--
info: Cryptix.CertiAkita.LinkKernel.byte_high : ∀ (r : Cryptix.CertiAkita.BookSum.K) (j n x : ℕ),
  x < 2 ^ n →
    Cryptix.CertiAkita.LinkKernel.bytePoly r j (n + 1) (2 ^ n + x) =
      Cryptix.CertiAkita.LinkKernel.bytePoly r j n x + r ^ (j * 8 + n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.byte_high

/--
info: Cryptix.CertiAkita.LinkKernel.grow_spec : ∀ (base : ℕ) (p : Cryptix.CertiAkita.Fp128.F)
  (xs : Array Cryptix.CertiAkita.Fp128.F) (n : ℕ),
  base + n ≤ xs.size →
    (Cryptix.CertiAkita.LinkKernel.grow base p xs n).size = xs.size + n ∧
      (∀ i < xs.size, (Cryptix.CertiAkita.LinkKernel.grow base p xs n).getD i 0 = xs.getD i 0) ∧
        ∀ i < n, (Cryptix.CertiAkita.LinkKernel.grow base p xs n).getD (xs.size + i) 0 = xs.getD (base + i) 0 + p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.grow_spec

/--
info: Cryptix.CertiAkita.LinkKernel.byte_spec : ∀ (r : Cryptix.CertiAkita.Fp128.F) (j : ℕ)
  (s : Cryptix.CertiAkita.LinkKernel.ByteState),
  s.1.size = j * 256 →
    Cryptix.CertiAkita.Fp128.Ext.scalar s.2 = Cryptix.CertiAkita.Fp128.Ext.scalar r ^ (j * 8) →
      ∀ (n : ℕ),
        (Cryptix.CertiAkita.LinkKernel.byte r j s n).1.size = j * 256 + 2 ^ n ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.byte r j s n).2 =
              Cryptix.CertiAkita.Fp128.Ext.scalar r ^ (j * 8 + n) ∧
            (∀ i < j * 256, (Cryptix.CertiAkita.LinkKernel.byte r j s n).1.getD i 0 = s.1.getD i 0) ∧
              ∀ x < 2 ^ n,
                Cryptix.CertiAkita.Fp128.Ext.scalar
                    ((Cryptix.CertiAkita.LinkKernel.byte r j s n).1.getD (j * 256 + x) 0) =
                  Cryptix.CertiAkita.LinkKernel.bytePoly (Cryptix.CertiAkita.Fp128.Ext.scalar r) j n x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.byte_spec

/--
info: Cryptix.CertiAkita.LinkKernel.weighted_parts : ∀ (s w : Cryptix.CertiAkita.Fp128.F)
  (l h : Cryptix.CertiAkita.LinkKernel.Partial),
  Cryptix.CertiAkita.LinkKernel.weighted s w l h =
    4 * Cryptix.CertiAkita.LinkKernel.momentProduct s l h + Cryptix.CertiAkita.LinkKernel.signProduct w l h
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.weighted_parts

/--
info: Cryptix.CertiAkita.LinkKernel.pairTerm_model : ∀ (s : Cryptix.CertiAkita.Fp128.F)
  (l h : Cryptix.CertiAkita.LinkKernel.Partial) (a b : Fin 5),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.pairTerm s l h ↑a ↑b) =
    ↑(Cryptix.CertiAkita.LinkLift.factor a b) * Cryptix.CertiAkita.Fp128.Ext.scalar (l.coeffs.getD (↑a) 0) *
        Cryptix.CertiAkita.Fp128.Ext.scalar (h.coeffs.getD (↑b) 0) *
      Cryptix.CertiAkita.Fp128.Ext.scalar s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.pairTerm_model

/--
info: Cryptix.CertiAkita.LinkKernel.momentProduct_model : ∀ (s : Cryptix.CertiAkita.Fp128.F)
  (l h : Cryptix.CertiAkita.LinkKernel.Partial),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.momentProduct s l h) =
    ∑ a,
      ∑ b,
        ↑(Cryptix.CertiAkita.LinkLift.factor a b) * Cryptix.CertiAkita.Fp128.Ext.scalar (l.coeffs.getD (↑a) 0) *
            Cryptix.CertiAkita.Fp128.Ext.scalar (h.coeffs.getD (↑b) 0) *
          Cryptix.CertiAkita.Fp128.Ext.scalar s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.momentProduct_model

/--
info: Cryptix.CertiAkita.LinkKernel.reverseProduct_model : ∀ (n : ℕ) (f : ℕ → Cryptix.CertiAkita.Fp128.F)
  (w init : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.reverseProduct n f w init) =
    Cryptix.CertiAkita.Fp128.Ext.scalar init * Cryptix.CertiAkita.Fp128.Ext.scalar w ^ n +
      ∑ j, Cryptix.CertiAkita.Fp128.Ext.scalar w ^ (↑j + 1) * Cryptix.CertiAkita.Fp128.Ext.scalar (f ↑j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.reverseProduct_model

/--
info: Cryptix.CertiAkita.LinkKernel.signProduct_model : ∀ (w : Cryptix.CertiAkita.Fp128.F)
  (l h : Cryptix.CertiAkita.LinkKernel.Partial),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.signProduct w l h) =
    ∑ k,
      Cryptix.CertiAkita.Fp128.Ext.scalar w ^ (↑k + 1) *
        (Cryptix.CertiAkita.Fp128.Ext.scalar (l.signs.getD (↑k) 0) *
          Cryptix.CertiAkita.Fp128.Ext.scalar (h.signs.getD (↑k) 0))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.signProduct_model

/--
info: @Cryptix.CertiAkita.LinkKernel.weighted_eq : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  {s w : Cryptix.CertiAkita.Fp128.F} {r : Cryptix.CertiAkita.BookSum.K} {l h : Cryptix.CertiAkita.LinkKernel.Partial}
  {u : I → Cryptix.CertiAkita.BookSum.K} {v : J → Cryptix.CertiAkita.BookSum.K} {A : I → Cryptix.CertiFRI.P3.Fp5Model}
  {B : J → Cryptix.CertiFRI.P3.Fp5Model} {draws : Cryptix.CertiAkita.LinkSign.Signs I J},
  Cryptix.CertiAkita.LinkKernel.Coefficients l u A r →
    Cryptix.CertiAkita.LinkKernel.Coefficients h v B r →
      (Cryptix.CertiAkita.LinkKernel.Signs l u fun k => (draws k).1) →
        (Cryptix.CertiAkita.LinkKernel.Signs h v fun k => (draws k).2) →
          Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.weighted s w l h) =
            Cryptix.CertiAkita.LinkCombined.contract u v A B draws r (Cryptix.CertiAkita.Fp128.Ext.scalar s)
              (Cryptix.CertiAkita.Fp128.Ext.scalar w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.weighted_eq

/--
info: Cryptix.CertiAkita.LinkKernel.total_eq : ∀ (weights : Array Cryptix.CertiAkita.Fp128.F) (n : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.total weights n) =
    ∑ i ∈ Finset.range n, Cryptix.CertiAkita.Fp128.Ext.scalar (weights.getD i 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.total_eq

/--
info: Cryptix.CertiAkita.LinkKernel.read_model : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ)
  (weights : Array Cryptix.CertiAkita.Fp128.F) (n : ℕ) (k : Fin 704),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      ((Cryptix.CertiAkita.LinkKernel.readSigns (Cryptix.CertiAkita.LinkKernel.histogram seed side weights n)
            (Cryptix.CertiAkita.LinkKernel.total weights n)).getD
        (↑k) 0) =
    ∑ i,
      Cryptix.CertiAkita.Fp128.Ext.scalar (weights.getD (↑i) 0) *
        Cryptix.CertiAkita.LinkSign.sign
          ((Cryptix.CertiAkita.LinkKernel.countAt seed side (↑i) (↑k / 8)).testBit (↑k % 8))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.read_model

/--
info: @Cryptix.CertiAkita.LinkKernel.signs_model : ∀ {seed : Cryptix.CertiFRI.P3.Digest64} {side n : ℕ}
  {table weights : Array Cryptix.CertiAkita.Fp128.F} {axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5}
  {z : Fin n → Cryptix.CertiAkita.BookSum.K} {draws : Fin 704 → Fin n → Bool},
  axis.size = n →
    n ≤ 2 ^ 32 →
      side < 2 →
        (∀ (i : Fin n), Cryptix.CertiAkita.Fp128.Ext.scalar (weights.getD (↑i) 0) = z i) →
          (∀ (k : Fin 704) (i : Fin n), Cryptix.CertiAkita.LinkWire.sign? seed side ↑i ↑k = some (draws k i)) →
            Cryptix.CertiAkita.LinkKernel.Signs (Cryptix.CertiAkita.LinkKernel.marginal seed side table weights axis) z
              draws
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.signs_model

/--
info: Cryptix.CertiAkita.LinkKernel.octet_lt : ∀ (bytes : ByteArray) (j : ℕ),
  Cryptix.CertiAkita.LinkKernel.octet bytes j < 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.octet_lt

/--
info: Cryptix.CertiAkita.LinkKernel.histogram_size : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ)
  (weights : Array Cryptix.CertiAkita.Fp128.F) (n : ℕ),
  (Cryptix.CertiAkita.LinkKernel.histogram seed side weights n).size = 256 * Cryptix.CertiAkita.LinkKernel.byteCount
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.histogram_size

/--
info: Cryptix.CertiAkita.LinkKernel.histogram_bucket : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ)
  (weights : Array Cryptix.CertiAkita.Fp128.F) (n k b : ℕ),
  k < Cryptix.CertiAkita.LinkKernel.byteCount →
    b < 256 →
      (Cryptix.CertiAkita.LinkKernel.histogram seed side weights n).getD (256 * k + b) 0 =
        ∑ i ∈ Finset.range n, if Cryptix.CertiAkita.LinkKernel.countAt seed side i k = b then ↑(weights.getD i 0) else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.histogram_bucket

/--
info: Cryptix.CertiAkita.LinkKernel.readSigns_eq : ∀ (counts : Array ℕ) (v : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.LinkKernel.readSigns counts v =
    Array.ofFn fun k =>
      have a := ∑ b ∈ Finset.range 256, Cryptix.CertiAkita.LinkKernel.selected counts (↑k) b;
      Fin.ofNat Cryptix.CertiAkita.Fp128.q (a + a) - v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.readSigns_eq

/--
info: Cryptix.CertiAkita.LinkKernel.positive_sum : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ)
  (weights : Array Cryptix.CertiAkita.Fp128.F) (n : ℕ) (k : Fin 704),
  ∑ b ∈ Finset.range 256,
      Cryptix.CertiAkita.LinkKernel.selected (Cryptix.CertiAkita.LinkKernel.histogram seed side weights n) (↑k) b =
    ∑ i ∈ Finset.range n, Cryptix.CertiAkita.LinkKernel.positive seed side weights i ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.positive_sum

/--
info: @Cryptix.CertiAkita.LinkKernel.final_iff : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {last : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    (Cryptix.CertiAkita.LinkKernel.final? t = some last ↔ Cryptix.CertiAkita.LinkKernel.Replay nv t last)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.final_iff

/--
info: @Cryptix.CertiAkita.LinkKernel.Replay.unique : ∀ {nv : ℕ} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {last other : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkKernel.Replay nv t last → Cryptix.CertiAkita.LinkKernel.Replay nv t other → last = other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.Replay.unique

/--
info: @Cryptix.CertiAkita.LinkKernel.quadratic_bodies : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t → ∀ b ∈ t.bodies.toList, ∃ c₀ c₂, b = #[c₀, c₂]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.quadratic_bodies

/--
info: @Cryptix.CertiAkita.LinkKernel.final_exists : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∃ last, Cryptix.CertiAkita.LinkKernel.final? t = some last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.final_exists

/--
info: @Cryptix.CertiAkita.LinkKernel.check_model : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (axes : Cryptix.CertiAkita.LinkAxis.Axes) (value : Cryptix.CertiAkita.Fp128.F),
      Cryptix.CertiAkita.LinkKernel.check t axes value = true ↔
        ∃ last weight,
          Cryptix.CertiAkita.LinkKernel.Replay nv t last ∧
            Cryptix.CertiAkita.LinkKernel.weight? t axes = some weight ∧
              Cryptix.CertiAkita.Fp128.Ext.scalar last =
                Cryptix.CertiAkita.Fp128.Ext.scalar value * Cryptix.CertiAkita.Fp128.Ext.scalar weight
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.check_model

/--
info: Cryptix.CertiAkita.LinkKernel.scalar_signed : ∀ (x : ℤ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.signed x) = ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.scalar_signed

/--
info: @Cryptix.CertiAkita.LinkKernel.foldr_model : ∀ {A : Type} (f : A → Cryptix.CertiAkita.Fp128.F)
  (r : Cryptix.CertiAkita.Fp128.F) {n : ℕ} (xs : Fin n → A),
  Cryptix.CertiAkita.Fp128.Ext.scalar (List.foldr (fun v acc => f v + r * acc) 0 (List.ofFn xs)) =
    ∑ i, Cryptix.CertiAkita.Fp128.Ext.scalar (f (xs i)) * Cryptix.CertiAkita.Fp128.Ext.scalar r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.foldr_model

/--
info: @Cryptix.CertiAkita.LinkKernel.slice_entries : ∀ {xs : Array ℤ} {start n : ℕ},
  start + n ≤ xs.size → (xs.extract start (start + n)).toList = List.ofFn fun i => xs.getD (start + ↑i) 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.slice_entries

/--
info: Cryptix.CertiAkita.LinkKernel.horner_slice : ∀ (r : Cryptix.CertiAkita.Fp128.F) {xs : Array ℤ} {start n : ℕ},
  start + n ≤ xs.size →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.horner r (xs.extract start (start + n))) =
      ∑ i, ↑(xs.getD (start + ↑i) 0) * Cryptix.CertiAkita.Fp128.Ext.scalar r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.horner_slice

/--
info: Cryptix.CertiAkita.LinkKernel.horner_array : ∀ (r : Cryptix.CertiAkita.Fp128.F) {xs : Array ℤ} {n : ℕ},
  xs.size = n →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.horner r xs) =
      ∑ i, ↑(xs.getD (↑i) 0) * Cryptix.CertiAkita.Fp128.Ext.scalar r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.horner_array

/--
info: Cryptix.CertiAkita.LinkKernel.scalar_component : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.moments.size = 5 * 127 →
    ∀ (k : Fin 5),
      Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.component t k) =
        ∑ i, ↑(Cryptix.CertiAkita.LinkLift.unflatten t.moments k i) * Cryptix.CertiAkita.Fp128.Ext.scalar t.r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.scalar_component

/--
info: Cryptix.CertiAkita.LinkKernel.scalar_constant : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.moments.size = 5 * 127 →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.constant t) =
      Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
        (Cryptix.CertiAkita.Fp128.Ext.scalar t.r) (Cryptix.CertiAkita.Fp128.Ext.scalar t.s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.scalar_constant

/--
info: Cryptix.CertiAkita.LinkKernel.scalar_reports : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.reports.size = 704 →
    Cryptix.CertiAkita.Fp128.Ext.scalar (t.w * Cryptix.CertiAkita.LinkKernel.horner t.w t.reports) =
      ∑ i,
        Cryptix.CertiAkita.Fp128.Ext.scalar t.w ^ (↑i + 1) *
          Cryptix.CertiAkita.LinkSign.claimed (Cryptix.CertiAkita.LinkKernel.reports t) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.scalar_reports

/--
info: Cryptix.CertiAkita.LinkKernel.initial_eq : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.reports.size = 704 →
    t.moments.size = 5 * 127 →
      Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.initial t) =
        Cryptix.CertiAkita.LinkKernel.claim t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.initial_eq

/--
info: @Cryptix.CertiAkita.LinkKernel.initial_receipt : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.initial t) =
      Cryptix.CertiAkita.LinkKernel.claim t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkKernel.initial_receipt

/--
info: 'Cryptix.CertiAkita.LinkKernel.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.check_iff

/--
info: 'Cryptix.CertiAkita.LinkKernel.marginal_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.marginal_eqs

/--
info: 'Cryptix.CertiAkita.LinkKernel.weighted_public' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.weighted_public

/--
info: 'Cryptix.CertiAkita.LinkKernel.byteValues_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.byteValues_size

/--
info: 'Cryptix.CertiAkita.LinkKernel.byteValues_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.byteValues_at

/--
info: 'Cryptix.CertiAkita.LinkKernel.fold_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.fold_sum

/--
info: 'Cryptix.CertiAkita.LinkKernel.split_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.split_word

/--
info: 'Cryptix.CertiAkita.LinkKernel.scalar_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.scalar_bits

/--
info: 'Cryptix.CertiAkita.LinkKernel.component_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.component_word

/--
info: 'Cryptix.CertiAkita.LinkKernel.bits_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.bits_left

/--
info: 'Cryptix.CertiAkita.LinkKernel.coefficients_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.coefficients_spec

/--
info: 'Cryptix.CertiAkita.LinkKernel.marginal_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.marginal_coeffs

/--
info: 'Cryptix.CertiAkita.LinkKernel.range_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.range_fold

/--
info: 'Cryptix.CertiAkita.LinkKernel.marginal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.marginal_eq

/--
info: 'Cryptix.CertiAkita.LinkKernel.marginal_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.marginal_signs

/--
info: 'Cryptix.CertiAkita.LinkKernel.byte_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.byte_low

/--
info: 'Cryptix.CertiAkita.LinkKernel.byte_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.byte_high

/--
info: 'Cryptix.CertiAkita.LinkKernel.grow_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.grow_spec

/--
info: 'Cryptix.CertiAkita.LinkKernel.byte_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.byte_spec

/--
info: 'Cryptix.CertiAkita.LinkKernel.weighted_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.weighted_parts

/--
info: 'Cryptix.CertiAkita.LinkKernel.pairTerm_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.pairTerm_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.momentProduct_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.momentProduct_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.reverseProduct_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.reverseProduct_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.signProduct_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.signProduct_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.weighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.weighted_eq

/--
info: 'Cryptix.CertiAkita.LinkKernel.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.total_eq

/--
info: 'Cryptix.CertiAkita.LinkKernel.read_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.read_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.signs_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.signs_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.octet_lt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.octet_lt

/--
info: 'Cryptix.CertiAkita.LinkKernel.histogram_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.histogram_size

/--
info: 'Cryptix.CertiAkita.LinkKernel.histogram_bucket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.histogram_bucket

/--
info: 'Cryptix.CertiAkita.LinkKernel.readSigns_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.readSigns_eq

/--
info: 'Cryptix.CertiAkita.LinkKernel.positive_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.positive_sum

/--
info: 'Cryptix.CertiAkita.LinkKernel.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.final_iff

/--
info: 'Cryptix.CertiAkita.LinkKernel.Replay.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.Replay.unique

/--
info: 'Cryptix.CertiAkita.LinkKernel.quadratic_bodies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.quadratic_bodies

/--
info: 'Cryptix.CertiAkita.LinkKernel.final_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.final_exists

/--
info: 'Cryptix.CertiAkita.LinkKernel.check_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.check_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.scalar_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.scalar_signed

/--
info: 'Cryptix.CertiAkita.LinkKernel.foldr_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.foldr_model

/--
info: 'Cryptix.CertiAkita.LinkKernel.slice_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.slice_entries

/--
info: 'Cryptix.CertiAkita.LinkKernel.horner_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.horner_slice

/--
info: 'Cryptix.CertiAkita.LinkKernel.horner_array' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.horner_array

/--
info: 'Cryptix.CertiAkita.LinkKernel.scalar_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.scalar_component

/--
info: 'Cryptix.CertiAkita.LinkKernel.scalar_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.scalar_constant

/--
info: 'Cryptix.CertiAkita.LinkKernel.scalar_reports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.scalar_reports

/--
info: 'Cryptix.CertiAkita.LinkKernel.initial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.initial_eq

/--
info: 'Cryptix.CertiAkita.LinkKernel.initial_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkKernel.initial_receipt
