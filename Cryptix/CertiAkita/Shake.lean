import Cryptix.CertiAkita.Oracle
import Cryptix.Sha3

/-!
# Local SHAKE256 profile for CertiAkita

This versioned format is specific to the single-fold Lean implementation.
It does not implement the Rust wire or transcript format. The small ring
challenge family and the generic modulus are for functional experiments.

Each hash input starts with a NUL-terminated ASCII domain. Naturals use
unsigned LEB128. Lists start with their element count. Field elements are
canonical residues in exactly ceil(log₂(q)/8) little-endian bytes and ring
elements encode their constant coefficient first. The seed and the chaining
digest are each 32 bytes. Transcript draws reserve the first 32 output bytes
for the next digest, separate from the challenge tape.
-/

namespace Cryptix.CertiAkita.Shake

variable {q : Nat} [NeZero q]

private def domain (label : String) : ByteArray :=
  ("Cryptix.CertiAkita/local/SHAKE256/v1/" ++ label).toUTF8.push 0

private def putNat (out : ByteArray) (x : Nat) : ByteArray := Id.run do
  let mut out := out
  for i in [0:x.log2 / 7 + 1] do
    let y := x >>> (7*i)
    out := out.push ((y % 128 + if y ≥ 128 then 128 else 0).toUInt8)
  return out

private def bits (q : Nat) := (q-1).log2 + 1
private def bytes (q : Nat) := (bits q + 7) / 8

private def putScalar (out : ByteArray) (x : Fin q) : ByteArray := Id.run do
  let mut out := out
  for i in [0:bytes q] do
    out := out.push (x.val >>> (8*i)).toUInt8
  return out

private def putRing (out : ByteArray) (x : R q) : ByteArray :=
  putScalar (putScalar out x.re) x.im

private def rings (xs : List (R q)) : ByteArray :=
  xs.foldl putRing (putNat .empty xs.length)

private def readLE (b : ByteArray) (start width : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [0:width] do
    x := x + ((b[start+i]?.getD 0).toNat <<< (8*i))
  return x

/-! ## Shared setup stream (34–36) -/

private def setupWidth (q : Nat) : Nat :=
  let k := q.log2 + 1
  (max (2*k) (k+128) + 7) / 8

/-- Cache the first `len` coefficients. Each indexed setup draw uses wide
modular reduction. The seed and modulus alone determine the infinite stream. -/
def setupPrefix (q : Nat) [NeZero q] (seed : ByteArray) (len : Nat) : Array (Fin q) :=
  let key := putNat (domain "setup" ++ seed) q
  let width := setupWidth q
  Array.ofFn (n := len) fun i =>
    Fin.ofNat q (readLE (Sha3.shake256 (putNat key i.val) width) 0 width)

theorem setupPrefix_agree (seed : ByteArray) {i m n : Nat} (hi : i < m) (hm : m ≤ n) :
    (setupPrefix q seed m)[i]? = (setupPrefix q seed n)[i]? := by
  simp [setupPrefix, hi, Nat.lt_of_lt_of_le hi hm]

/-- Ring widths of A, B/D, both F/H stages and the terminal A are
`2*n`, `2^vars*n`, `m` and `2`. Each ring entry uses two coefficients. -/
private def setupSize (vars n m : Nat) : Nat :=
  (2 * max (max (2*n) (2^vars*n)) (max m 2)).nextPowerOfTwo

/-! ## Public-coin draws -/

structure State where
  digest : ByteArray
  valid : Bool

private def absorb (s : State) (label : String) (msg : ByteArray) : State :=
  { s with digest := Sha3.shake256 (domain label ++ s.digest ++ msg) 32 }

private def attempts := 128

/-- Accept only a masked candidate strictly below q. For a uniform tape
the mask gives every candidate the same number of preimages. -/
private def first? (q : Nat) (candidate : Nat → Nat) (i : Nat) : Nat → Option (Fin q)
  | 0 => none
  | n+1 =>
    let x := candidate i
    if h : x < q then some ⟨x, h⟩ else first? q candidate (i+1) n

private def draw (q : Nat) [NeZero q] (label : String) (s : State) : Fin q × State :=
  let k := bytes q
  let tape := Sha3.shake256 (domain label ++ s.digest) (32 + attempts*k)
  let x := first? q (fun i => readLE tape (32 + i*k) k % (2 ^ bits q)) 0 attempts
  (x.getD 0, ⟨tape.extract 0 32, s.valid && x.isSome⟩)

private def draws (q : Nat) [NeZero q] (label : String) (s : State) :
    Nat → List (Fin q) × State
  | 0 => ([], s)
  | n+1 =>
    let (x, s) := draw q label s
    let (xs, s) := draws q label s n
    (x :: xs, s)

private theorem draws_length (label : String) (s : State) (n : Nat) :
    (draws q label s n).1.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [draws, ih]

/-- One domain-separated query per block, with a fixed signed monomial
family. The nonce is already bound in `s`. -/
private def monomials (label : String) (s : State) (count : Nat) : Array (R q) :=
  let key := domain label ++ s.digest
  Array.ofFn (n := count) fun i =>
    let tape := Sha3.shake256 (putNat key i.val) 1
    match readLE tape 0 1 % 4 with
    | 0 => ⟨1, 0⟩
    | 1 => ⟨-1, 0⟩
    | 2 => ⟨0, 1⟩
    | _ => ⟨0, -1⟩

/-! ## Message order of Figs. 4 and 7 -/

private def preamble (seed : ByteArray) (p : Params q) (tries : Nat) : ByteArray :=
  [q, p.vars, p.n, p.m, p.cap, tries, p.count, p.width, p.aux, p.layout.size,
   p.tail, setupSize p.vars p.n p.m, setupWidth q, attempts].foldl putNat
    (domain "statement" ++ seed)

/-- Keep the terminal cache outside the index lookup. A function result
here would let the compiler eta-expand through the last index and repeat
all terminal hashes on every access. -/
@[noinline, nospecialize]
private def finishWith {α : Type} (p : Params q) (use : Array (R q) → α)
    (s : State) (claim : Fin q) (partials : List (R q)) (nonce : Nat) : α :=
  let buf := putNat (putScalar .empty claim ++ rings partials) nonce
  use (monomials "terminal-block" (absorb s "terminal" buf) (2^p.tail))

private def oracle (seed : ByteArray) (p : Params q) (tries : Nat) : Oracle q State where
  start cm r v opening :=
    let buf := putRing (preamble seed p tries) cm
    let buf := r.coords.foldl putScalar (putNat buf r.coords.length)
    let buf := putRing (putScalar buf v) opening
    let s := State.mk (Sha3.shake256 (putNat buf 0) 32) true -- fixed root nonce
    let cache := monomials (q := q) "root-block" s p.count
    (fun i => cache[i]?.getD 0, s)
  bindImages s images :=
    let s := absorb s "inner-images" (rings images)
    let (α, s) := draw q "alpha" s
    let (tau0, s) := draws q "tau0" s (p.tail+2)
    let (tau1, s) := draws q "tau1" s 4
    ((α, tau0, tau1), s)
  range s msg :=
    let buf := putScalar (putScalar .empty msg.linear) msg.quadratic
    draw q "range-point" (absorb s "range-message" buf)
  combine s claim :=
    let s := absorb s "mapped-claim" (putScalar .empty claim)
    let (ζ, s) := draw q "zeta-bin" s
    let (γ, s) := draw q "gamma" s
    ((ζ, γ), s)
  fused s msg :=
    let buf := putScalar (putScalar (putScalar .empty msg.constant) msg.quadratic) msg.cubic
    draw q "fused-point" (absorb s "fused-message" buf)
  finish := finishWith p (fun cache i => cache[i]?.getD 0)
  valid := State.valid
  tries := tries

/-- Construct the public parameters and matching oracle from a 32-byte seed.
The source arity is `vars + 2`. The caller selects the modulus, size,
terminal coefficient cap and terminal nonce budget. No primality test or
security certification is performed. -/
def setup? (q : Nat) [NeZero q] (seed : ByteArray) (vars cap tries : Nat) :
    Option (Params q × Oracle q State) :=
  if seed.size ≠ 32 ∨ q ≤ 2 ∨ tries = 0 then none
  else
    let m := bits q
    let n := (m+1)/2
    let cache := setupPrefix q seed (setupSize vars n m)
    let p : Params q := ⟨fun i => cache[i]?.getD 0, vars, n, m, cap⟩
    some (p, oracle seed p tries)

/-- The two computed gadget depths cover every field residue. -/
theorem setup_covers {seed : ByteArray} {vars cap tries : Nat}
    {p : Params q} {o : Oracle q State}
    (h : setup? q seed vars cap tries = some (p, o)) : p.Covers := by
  unfold setup? at h
  split at h
  · contradiction
  · have hq : q-1 ≠ 0 := by omega
    have hm : q ≤ 2 ^ bits q := by
      have := (Nat.log2_lt hq).mp (Nat.lt_succ_self (q-1).log2)
      unfold bits
      omega
    have hn : q ≤ 4 ^ ((bits q + 1) / 2) := by
      apply Nat.le_trans hm
      rw [show 4 = 2^2 from rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    cases h
    exact ⟨hn, hm⟩

/-- A successful setup fixes both point dimensions and the terminal budget. -/
theorem setup_shape {seed : ByteArray} {vars cap tries : Nat}
    {p : Params q} {o : Oracle q State}
    (h : setup? q seed vars cap tries = some (p, o)) :
    p.vars = vars ∧ o.tries = tries ∧ ∀ st ts,
      (o.bindImages st ts).1.2.1.length = p.tail + 2 ∧
      (o.bindImages st ts).1.2.2.length = 4 := by
  unfold setup? at h
  split at h
  · contradiction
  · cases h
    refine ⟨rfl, rfl, ?_⟩
    intro st ts
    simp [oracle, draws_length]

end Cryptix.CertiAkita.Shake
