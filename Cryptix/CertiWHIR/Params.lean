import Cryptix.CertiFRI.P3.V7Transcript

/-!
# `Cryptix.CertiWHIR` Parameters, `Ix 0.6.0` Framing, and Certified Dyadic Johnson Bounds

Pure Mathlib-free parameter specification and kernel-checkable dyadic Johnson
parameter certificates (zero floating point, inspired by
`LeanVM.Protocol.Whir.Params.Cert`).

## Locked `Ix 0.6.0` framing
* `IxVersion = [0x00, 0x06]`
* Transparent `v7-whir-128` header prefix: `[0xF9, 0x04, 0x00, 0x06]`
* Hiding `v7-whir-128-zk` header prefix: `[0xF9, 0x05, 0x00, 0x06]` (ZOOK + `64 B` leaf salts)

## Ladder geometry
For `logNumRows = m`, `logBlowup0 = b_0`, `foldingFactor = k`, `domainShrink = s`:
* `roundVars r    = m - r * k`
* `roundBlowup r  = b_0 + r * (k - s)`
* `roundDomain r  = m + b_0 - r * s`
* `roundLeaves r  = roundDomain r - k`
* After `numRounds` rounds, `roundVars numRounds = logFinalPolyLen`.
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI.P3.V7

/-- Protocol version bytes for `Ix 0.6.0` exact-match framing. -/
def ixVersion : ByteArray := ByteArray.mk #[0x00, 0x06]

/-- 4-byte wire header prefix for transparent `v7-whir-128`. -/
def transparentHeaderPrefix : ByteArray := ByteArray.mk #[0xF9, 0x04, 0x00, 0x06]

/-- 4-byte wire header prefix for hiding `v7-whir-128-zk` (ZOOK + `64 B` leaf salts). -/
def zkHeaderPrefix : ByteArray := ByteArray.mk #[0xF9, 0x05, 0x00, 0x06]

/-- Proof privacy mode. -/
inductive WhirMode where
  | transparent
  | zk
  deriving DecidableEq, Repr, Inhabited

namespace WhirMode

/-- Exact 4-byte `Ix 0.6.0` header prefix for `m`. -/
def headerPrefix : WhirMode → ByteArray
  | .transparent => transparentHeaderPrefix
  | .zk => zkHeaderPrefix

/-- Merkle leaf `BLAKE2b-512` domain tag for `m`. -/
def leafDomain : WhirMode → Blake2bDomain
  | .transparent => .whirLeaf
  | .zk => .whirZkLeaf

/-- Leaf salt byte length (`0` for transparent, `64` for `v7-whir-128-zk`). -/
def defaultSaltBytes : WhirMode → Nat
  | .transparent => 0
  | .zk => 64

end WhirMode

/-- Complete executable parameter tuple for a `Cryptix.CertiWHIR` opening. -/
structure WhirParams where
  /-- Log number of hypercube rows (`m`, so `N = 2^m`). -/
  logNumRows : Nat
  /-- Number of base-field columns committed at round 0 (`C`). -/
  numCols : Nat
  /-- Initial log inverse rate `b_0` (rate `2^(-b_0)`). -/
  logBlowup0 : Nat
  /-- Folding factor `k` per round (`2^k`-ary leaf packing). -/
  foldingFactor : Nat
  /-- Domain log-size shrink per round (`1` bit in locked presets). -/
  domainShrink : Nat
  /-- Log length of the final residual polynomial sent in the clear (`fln`). -/
  logFinalPolyLen : Nat
  /-- Number of out-of-domain evaluation samples per commitment (`ood`). -/
  oodSamples : Nat
  /-- Proof-of-work grinding bits before each round's query sampling (`qpow`). -/
  queryPowBits : Nat
  /-- Per-leaf salt size in bytes (`64` in ZK mode, `0` in transparent mode). -/
  zkSaltBytes : Nat
  /-- Query counts `[q_0, q_1, ..., q_{R-1}]` for each folding round. -/
  queries : List Nat
  /-- Transparent vs hiding ZK (ZOOK + salted Merkle) mode. -/
  mode : WhirMode
  /-- Merkle cap height (locked to `0` for single-root pruned binary MMCS). -/
  capHeight : Nat
  deriving DecidableEq, Repr, Inhabited

namespace WhirParams

def numRounds (p : WhirParams) : Nat := p.queries.length

def roundVars (p : WhirParams) (r : Nat) : Nat :=
  p.logNumRows - r * p.foldingFactor

def roundBlowup (p : WhirParams) (r : Nat) : Nat :=
  p.logBlowup0 + r * (p.foldingFactor - p.domainShrink)

def roundDomain (p : WhirParams) (r : Nat) : Nat :=
  p.logNumRows + p.logBlowup0 - r * p.domainShrink

def roundLeaves (p : WhirParams) (r : Nat) : Nat :=
  p.roundDomain r - p.foldingFactor

/-- MSB-blinded polynomial parameters (`P_ext(X) = P_col(X) + X^N P_rnd(X)`):
adds 1 MSB hypercube variable (`logNumRows + 1`, `logFinalPolyLen + 1`) while keeping
the same folding factor, round count, initial blowup, and query counts. -/
def zkExtParams (p : WhirParams) : WhirParams :=
  { p with
    logNumRows := p.logNumRows + 1
    logFinalPolyLen := p.logFinalPolyLen + 1 }

/-- Active WHIR ladder parameters executed by the verifier core:
identical to `p` in transparent mode, and `p.zkExtParams` (MSB-blinded) in ZK mode. -/
def activeParams (p : WhirParams) : WhirParams :=
  match p.mode with
  | .transparent => p
  | .zk => p.zkExtParams

/-- Structural validity check for a WHIR ladder (including MSB-blinded active domain
bounds, `0 < roundLeaves < 63`, `q > 0`, `qpow < 64`, and ZK blinding budget
`q_0 * 2^k ≤ 2^m`). -/
def shapeValid (p : WhirParams) : Bool :=
  let pAct := p.activeParams
  p.capHeight == 0 &&
  p.numCols > 0 &&
  p.foldingFactor > 0 &&
  p.domainShrink <= p.foldingFactor &&
  p.numRounds > 0 &&
  p.logNumRows == p.logFinalPolyLen + p.numRounds * p.foldingFactor &&
  p.queryPowBits < 64 &&
  p.queries.all (· > 0) &&
  pAct.roundDomain 0 <= 32 &&
  (List.range pAct.numRounds).all (fun r =>
    0 < pAct.roundLeaves r && pAct.roundLeaves r < 63) &&
  (match p.mode with
   | .transparent => p.zkSaltBytes == 0
   | .zk =>
     p.zkSaltBytes == 64 &&
     p.queries.headD 0 * (2 ^ p.foldingFactor) <= 2 ^ p.logNumRows)

/-- Serialize `p` into a canonical little-endian domain-separation byte sequence
bound into `whirTranscriptInit`. -/
def encodeSeedHeader (p : WhirParams) : ByteArray :=
  let bs := p.mode.headerPrefix
  let bs := pushU64LE bs p.logNumRows.toUInt64
  let bs := pushU64LE bs p.numCols.toUInt64
  let bs := pushU64LE bs p.logBlowup0.toUInt64
  let bs := pushU64LE bs p.foldingFactor.toUInt64
  let bs := pushU64LE bs p.domainShrink.toUInt64
  let bs := pushU64LE bs p.logFinalPolyLen.toUInt64
  let bs := pushU64LE bs p.oodSamples.toUInt64
  let bs := pushU64LE bs p.queryPowBits.toUInt64
  let bs := pushU64LE bs p.zkSaltBytes.toUInt64
  let bs := pushU64LE bs p.numRounds.toUInt64
  p.queries.foldl (fun acc q => pushU64LE acc q.toUInt64) bs

end WhirParams

/-! ## Locked 128-bit PQ presets (`N = 2^20`, `k = 3`, `domainShrink = 1`, `fln = 8`, `qpow = 28`) -/

/-- Locked `v7-J` `N=2^20, C=20, k=3` preset:
* `.transparent`: `b0 = 5`, queries `[100, 70, 54, 44]`
* `.zk` (MSB-blinded `m_ext = 21`, `fln_ext = 9`): `b0 = 6`, queries `[84, 61, 49, 41]`
  (keeps full Hop-4 + GKR LogUp `v7-zk` proof `< 500 KiB` and passes full 20-col MCA!). -/
def v7JParams (mode : WhirMode := .transparent) : WhirParams :=
  match mode with
  | .transparent =>
    { logNumRows := 20, numCols := 20, logBlowup0 := 5, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 0, queries := [100, 70, 54, 44],
      mode := .transparent, capHeight := 0 }
  | .zk =>
    { logNumRows := 20, numCols := 20, logBlowup0 := 6, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 64, queries := [84, 61, 49, 41],
      mode := .zk, capHeight := 0 }

/-- Locked `CDHZ25` `N=2^20, C=20, k=3` preset:
* `.transparent`: `b0 = 5`, queries `[106, 73, 56, 46]`
* `.zk` (MSB-blinded `m_ext = 21`, `fln_ext = 9`): `b0 = 6`, queries `[86, 63, 50, 41]`
  (keeps full Hop-4 + GKR LogUp `v7-zk` proof `< 500 KiB`!). -/
def cdhz25Params (mode : WhirMode := .transparent) : WhirParams :=
  match mode with
  | .transparent =>
    { logNumRows := 20, numCols := 20, logBlowup0 := 5, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 0, queries := [106, 73, 56, 46],
      mode := .transparent, capHeight := 0 }
  | .zk =>
    { logNumRows := 20, numCols := 20, logBlowup0 := 6, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 64, queries := [86, 63, 50, 41],
      mode := .zk, capHeight := 0 }

/-- Locked `v7-J` `N=2^20, C=10, b0=4, k=3` preset (`[120, 80, 60, 48]`). -/
def v7JC10B4Params (mode : WhirMode := .transparent) : WhirParams :=
  { logNumRows := 20, numCols := 10, logBlowup0 := 4, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := mode.defaultSaltBytes, queries := [120, 80, 60, 48],
    mode := mode, capHeight := 0 }

/-! ## Pure-`Nat` certified dyadic Johnson parameter checker (zero floats) -/

/-- Denominator `2^40` of the dyadic bracket `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`. -/
def certSqrtDen : Nat := 2 ^ 40

/-- Denominator `2^22` of the dyadic Johnson slack `η = e / 2^22`. -/
def certSlackDen : Nat := 2 ^ 22

/-- Dyadic Johnson certificate for one WHIR folding round (pure `Nat`, zero floats),
mirroring `LeanVM.Protocol.Whir.Params.Cert`. -/
structure WhirRoundCert where
  /-- Message variables `κ` (degree bound `D = 2^κ - 1`). -/
  kappa : Nat
  /-- Log inverse rate `R` (code length `n = 2^(κ + R)`). -/
  logInvRate : Nat
  /-- Dyadic Johnson slack numerator `η = e / 2^22`. -/
  slackNum : Nat
  /-- Lower end of dyadic bracket `s / 2^40 ≤ √(D / n) ≤ (s + 1) / 2^40`. -/
  sqrtNum : Nat
  /-- Number of queries `t` at this round. -/
  numQueries : Nat
  /-- Query proof-of-work grinding bits `qpow`. -/
  queryPowBits : Nat
  /-- Target RBR security exponent `secBits` (e.g. `261` for `(3/4) / 2^261`). -/
  targetBits : Nat
  /-- Rational prefactor numerator (`3` for `(3/4) / 2^261`, `1` for `1 / 2^secBits`). -/
  prefactorNum : Nat
  /-- Rational prefactor denominator (`4` for `(3/4) / 2^261`, `1` for `1 / 2^secBits`). -/
  prefactorDen : Nat
  deriving DecidableEq, Repr, Inhabited

namespace WhirRoundCert

def n (c : WhirRoundCert) : Nat := 2 ^ (c.kappa + c.logInvRate)
def D (c : WhirRoundCert) : Nat := 2 ^ c.kappa - 1

def thrHi (c : WhirRoundCert) : Nat :=
  (((c.sqrtNum + 1) * certSlackDen + c.slackNum * certSqrtDen) * c.n +
    certSqrtDen * certSlackDen - 1) / (certSqrtDen * certSlackDen)

def thrLo (c : WhirRoundCert) : Nat :=
  ((c.sqrtNum * certSlackDen + c.slackNum * certSqrtDen) * c.n +
    certSqrtDen * certSlackDen - 1) / (certSqrtDen * certSlackDen)

def mHi (c : WhirRoundCert) : Nat :=
  max (((c.sqrtNum + 1) * certSlackDen + 2 * c.slackNum * certSqrtDen - 1) /
    (2 * c.slackNum * certSqrtDen)) 3

def muHi (c : WhirRoundCert) : Nat :=
  ((2 * c.mHi + 1) * certSqrtDen + 2 * c.sqrtNum - 1) / (2 * c.sqrtNum) - 1

def hHi (c : WhirRoundCert) : Nat :=
  ((2 * c.mHi + 1) ^ 2 * c.n + 12 * c.D - 1) / (12 * c.D) - 1

def excNum (c : WhirRoundCert) : Nat :=
  ((2 * c.muHi - 1) * c.hHi + (c.n - c.D - 1) * c.muHi) * (c.thrLo - c.D) +
    (c.n - c.D) * (c.hHi + c.muHi + 4 * c.D * c.muHi * c.hHi)

def excHi (c : WhirRoundCert) : Nat :=
  c.excNum / (c.thrLo - c.D)

/-- Pure-`Nat` Johnson & query-soundness check:
1. Code validity (`κ ≥ 1, R ≥ 1, e > 0, s > 0`).
2. Certified dyadic bracket `s / 2^40 ≤ √(D / n) ≤ (s + 1) / 2^40`.
3. Outward-rounded threshold, multiplicity `mHi`, degree `muHi`, height `hHi`,
   and exception count `excHi` inequalities.
4. Exact query soundness bound:
   `prefactorDen * (thrHi - 1)^t * 2^(targetBits - qpow) ≤ prefactorNum * n^t`.
5. `excHi` strictly fits well below `2^64` (negligible over `|Fp^5| ≈ 2^320`). -/
def checkOK (c : WhirRoundCert) : Bool :=
  let den := certSqrtDen * certSlackDen
  let nv := c.n
  let dv := c.D
  let th := c.thrHi
  let tl := c.thrLo
  let mh := c.mHi
  let muh := c.muHi
  let hh := c.hHi
  let en := c.excNum
  let eh := c.excHi
  decide (
    1 ≤ c.kappa ∧
    1 ≤ c.logInvRate ∧
    0 < c.slackNum ∧
    0 < c.sqrtNum ∧
    0 < c.numQueries ∧
    0 < c.prefactorNum ∧
    0 < c.prefactorDen ∧
    c.queryPowBits ≤ c.targetBits ∧
    c.sqrtNum ^ 2 * nv ≤ dv * certSqrtDen ^ 2 ∧
    dv * certSqrtDen ^ 2 ≤ (c.sqrtNum + 1) ^ 2 * nv ∧
    ((c.sqrtNum + 1) * certSlackDen + c.slackNum * certSqrtDen) * nv ≤ th * den ∧
    (tl - 1) * den < (c.sqrtNum * certSlackDen + c.slackNum * certSqrtDen) * nv ∧
    1 ≤ tl ∧
    (c.sqrtNum + 1) * certSlackDen ≤ mh * (2 * c.slackNum * certSqrtDen) ∧
    3 ≤ mh ∧
    (2 * mh + 1) * certSqrtDen ≤ 2 * (muh + 1) * c.sqrtNum ∧
    (2 * mh + 1) ^ 2 * nv ≤ 12 * dv * (hh + 1) ∧
    dv < tl ∧
    en < (eh + 1) * (tl - dv) ∧
    eh < 2 ^ 64 ∧
    c.prefactorDen * ((th - 1) ^ c.numQueries) * (2 ^ (c.targetBits - c.queryPowBits)) ≤
      c.prefactorNum * (nv ^ c.numQueries))

end WhirRoundCert

/-- Full ladder certificate for a `WhirParams` configuration. -/
structure WhirParamCert where
  params : WhirParams
  rounds : List WhirRoundCert
  deriving DecidableEq, Repr, Inhabited

namespace WhirParamCert

/-- Verify the entire `WhirParamCert` against its active ladder geometry
(`p.activeParams`: transparent `p`, or MSB-blinded `p.zkExtParams` in ZK mode) and
per-round dyadic Johnson + query soundness bounds in pure `Nat` arithmetic. -/
def checkOK (cert : WhirParamCert) : Bool :=
  let p := cert.params
  let pAct := p.activeParams
  p.shapeValid &&
  cert.rounds.length == p.numRounds &&
  (List.range p.numRounds).all fun r =>
    match cert.rounds[r]?, p.queries[r]? with
    | some rc, some qr =>
      rc.kappa == pAct.roundVars r &&
      rc.logInvRate == pAct.roundBlowup r &&
      rc.numQueries == qr &&
      rc.queryPowBits == p.queryPowBits &&
      rc.checkOK
    | _, _ => false

end WhirParamCert

/-- Kernel-certified `v7-J` ladder at `(3/4) / 2^261` (`qpow = 28`):
* `.transparent`: `κ = [20, 17, 14, 11]`, `R = [5, 7, 9, 11]`, `q = [100, 70, 54, 44]`
* `.zk` (MSB-blinded): `κ = [21, 18, 15, 12]`, `R = [6, 8, 10, 12]`, `q = [84, 61, 49, 41]`. -/
def v7JCert (mode : WhirMode := .transparent) : WhirParamCert where
  params := v7JParams mode
  rounds := match mode with
    | .transparent => [
        ⟨20, 5,  45164, 194367939316, 100, 28, 261, 3, 4⟩,
        ⟨17, 7,  22532,  97183645270,  70, 28, 261, 3, 4⟩,
        ⟨14, 9,  12136,  48590525066,  54, 28, 261, 3, 4⟩,
        ⟨11, 11,  6722,  24290071633,  44, 28, 261, 3, 4⟩
      ]
    | .zk => [
        ⟨21, 6,  85000, 137438920703,  84, 28, 261, 3, 4⟩,
        ⟨18, 8,  33505,  68719345663,  61, 28, 261, 3, 4⟩,
        ⟨15, 10, 23342,  34359214075,  49, 28, 261, 3, 4⟩,
        ⟨12, 12, 15545,  17177771903,  41, 28, 261, 3, 4⟩
      ]

/-- Kernel-certified `CDHZ25` ladder at `(3/4) / 2^261` (`qpow = 28`):
* `.transparent`: `κ = [20, 17, 14, 11]`, `R = [5, 7, 9, 11]`, `q = [106, 73, 56, 46]`
* `.zk` (MSB-blinded): `κ = [21, 18, 15, 12]`, `R = [6, 8, 10, 12]`, `q = [86, 63, 50, 41]`. -/
def cdhz25Cert (mode : WhirMode := .transparent) : WhirParamCert where
  params := cdhz25Params mode
  rounds := match mode with
    | .transparent => [
        ⟨20, 5, 85050, 194367939316, 106, 28, 261, 3, 4⟩,
        ⟨17, 7, 43247,  97183645270,  73, 28, 261, 3, 4⟩,
        ⟨14, 9, 23974,  48590525066,  56, 28, 261, 3, 4⟩,
        ⟨11, 11, 15919, 24290071633,  46, 28, 261, 3, 4⟩
      ]
    | .zk => [
        ⟨21, 6, 114896, 137438920703, 86, 28, 261, 3, 4⟩,
        ⟨18, 8,  59476,  68719345663, 63, 28, 261, 3, 4⟩,
        ⟨15, 10, 33883,  34359214075, 50, 28, 261, 3, 4⟩,
        ⟨12, 12, 15545,  17177771903, 41, 28, 261, 3, 4⟩
      ]

/-- Kernel-certified `v7-J` `N=2^20, C=10, b0=4, k=3` `[120, 80, 60, 48]` ladder
at `(3/4) / 2^261` (`qpow = 28`). -/
def v7JC10B4Cert (mode : WhirMode := .transparent) : WhirParamCert where
  params := v7JC10B4Params mode
  rounds := match mode with
    | .transparent => [
        ⟨20, 4, 20326, 274877775871, 120, 28, 261, 3, 4⟩,
        ⟨17, 6, 15392, 137438429182,  80, 28, 261, 3, 4⟩,
        ⟨14, 8, 10364,  68717379551,  60, 28, 261, 3, 4⟩,
        ⟨11, 10,  6554, 34351348735,  48, 28, 261, 3, 4⟩
      ]
    | .zk => [
        ⟨21, 4, 40652, 274877841407, 120, 28, 261, 3, 4⟩,
        ⟨18, 6, 30783, 137438691327,  80, 28, 261, 3, 4⟩,
        ⟨15, 8, 20724,  68718428151,  60, 28, 261, 3, 4⟩,
        ⟨12, 10, 13091, 34355543807,  48, 28, 261, 3, 4⟩
      ]

theorem v7JCert_transparent_ok : (v7JCert .transparent).checkOK = true := by decide +kernel
theorem v7JCert_zk_ok : (v7JCert .zk).checkOK = true := by decide +kernel
theorem cdhz25Cert_transparent_ok : (cdhz25Cert .transparent).checkOK = true := by decide +kernel
theorem cdhz25Cert_zk_ok : (cdhz25Cert .zk).checkOK = true := by decide +kernel
theorem v7JC10B4Cert_transparent_ok : (v7JC10B4Cert .transparent).checkOK = true := by decide +kernel
theorem v7JC10B4Cert_zk_ok : (v7JC10B4Cert .zk).checkOK = true := by decide +kernel

end Cryptix.CertiWHIR
