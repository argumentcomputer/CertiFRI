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
`q_0 * 2^k + 5 * (oodSamples + 2) ≤ 2^m`, matching `whir.rs::validate_zk`). -/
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
     p.queries.headD 0 * (2 ^ p.foldingFactor) + 5 * (p.oodSamples + 2) <= 2 ^ p.logNumRows)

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
3. Strict Johnson threshold validity (`n * D < thrLo^2 ∧ thrLo ≤ n ∧ thrHi ≤ n`),
   outward-rounded threshold, multiplicity `mHi`, degree `muHi`, height `hHi`,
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
    nv * dv < tl ^ 2 ∧
    tl ≤ nv ∧
    th ≤ nv ∧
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

/-! ## Locked `Ix 0.6.0` Option D2 (`WHIR-in-WHIR`) 128-bit PQ Presets (`R ∈ {5, 6}`)

Certified at `(7 / 8) / 2^259` per-round RBR error (`targetBits = 259, prefactorNum = 7,
prefactorDen = 8`), pairing with the tight `8 * ε` fiber transition + Young's-inequality
QROM composition to yield unconditional 128-bit PQ QROM soundness `≤ ((Q + Nv) / 2^128)^2`.
-/

/-- `Hop 4` `v7-J` (`m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7, R = 5`):
* `.zk` (`F9 05`, `qpow = 32`, MSB-blinded `m_ext = 23, d0 = 31`): queries `[63, 48, 40, 35, 31]`
  (full Hop-4 envelope `~488.4 KiB < 512,000 B`).
* `.transparent` (`F9 04`, `qpow = 28`, `d0 = 30`): queries `[64, 49, 41, 35, 31]`
  (full Hop-4 envelope `~437–445 KiB < 512,000 B`). -/
def hop4V7JParams (mode : WhirMode := .zk) : WhirParams :=
  match mode with
  | .zk =>
    { logNumRows := 22, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 7, oodSamples := 2, queryPowBits := 32,
      zkSaltBytes := 64, queries := [63, 48, 40, 35, 31],
      mode := .zk, capHeight := 0 }
  | .transparent =>
    { logNumRows := 22, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 7, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 0, queries := [64, 49, 41, 35, 31],
      mode := .transparent, capHeight := 0 }

/-- `Hop 4` `CDHZ25` (`m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7, R = 5`):
* `.zk` (`F9 05`, locked `qpow = 34`, MSB-blinded `m_ext = 23, d0 = 31`): queries `[64, 49, 41, 35, 31]`
  (full Hop-4 envelope `~495.1 KiB < 512,000 B` with real 4-ary GKR `air_section = 44.50 KiB`;
  note Rust `hop4_cdhz25_zk(qpow)` adjusts query counts if invoked with `qpow < 34`, while Lean
  locks the certified `qpow = 34` profile).
* `.transparent` (`F9 04`, `qpow = 28`, `d0 = 30`): queries `[66, 51, 42, 36, 32]`. -/
def hop4Cdhz25Params (mode : WhirMode := .zk) : WhirParams :=
  match mode with
  | .zk =>
    { logNumRows := 22, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 7, oodSamples := 2, queryPowBits := 34,
      zkSaltBytes := 64, queries := [64, 49, 41, 35, 31],
      mode := .zk, capHeight := 0 }
  | .transparent =>
    { logNumRows := 22, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 7, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 0, queries := [66, 51, 42, 36, 32],
      mode := .transparent, capHeight := 0 }

/-- `Hop 3` `v7-J` Transparent `S = 1` high-blowup `b0 = 8` tier (`F9 04`, `qpow = 32`,
`m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, ood = 2, R = 5`, `d0 = 32`,
queries `[65, 49, 41, 35, 32]`, full envelope `~482.92 KiB < 512,000 B`,
`~6,057` Merkle `BLAKE2b` compressions fitting 1-hop `Hop 4` `m = 22` `WhirVerAir`). -/
def hop3V7J1ShB8Params : WhirParams :=
  { logNumRows := 24, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 32,
    zkSaltBytes := 0, queries := [65, 49, 41, 35, 32],
    mode := .transparent, capHeight := 0 }

/-- `Hop 4` `v7-J` `m = 24` Transparent direct / `Hop 4a` bridge tier (`F9 04`, `qpow = 32`,
`m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, ood = 2, R = 5`, `d0 = 32`, `4,177,920` macro-rows,
queries `[65, 49, 41, 35, 32]`, full envelope `~482.92 KiB < 512,000 B`).
Serves both direct `S ≤ 8` transparent `Hop 4` and the `Hop 4a` bridge feeding `Hop 4b` (`m = 22` ZK). -/
def hop4V7JM24TransParams : WhirParams := hop3V7J1ShB8Params

/-- `Hop 4` `CDHZ25` `m = 24` Transparent direct / `Hop 4a` bridge tier (`F9 04`, `qpow = 32`,
`m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, ood = 2, R = 5`, `d0 = 32`, `4,177,920` macro-rows,
queries `[66, 50, 42, 36, 33]`, full envelope `~491.48 KiB < 512,000 B`). -/
def hop4Cdhz25M24TransParams : WhirParams :=
  { logNumRows := 24, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 32,
    zkSaltBytes := 0, queries := [66, 50, 42, 36, 33],
    mode := .transparent, capHeight := 0 }

/-- Option A (`m_4 = 23`, `#1295`) `Hop 4` `v7-J` ZOOK MSB ZK 128-bit PQ preset (`F9 05`,
`m = 23 -> m_ext = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 8, ood = 2, qpow = 32, salt = 64, R = 5`,
`d0 = 32`, queries `[65, 49, 41, 35, 32]`, full envelope `~526.2 KiB < 560,000 B`). -/
def hop4V7JM23ZkParams : WhirParams :=
  { logNumRows := 23, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 32,
    zkSaltBytes := 64, queries := [65, 49, 41, 35, 32],
    mode := .zk, capHeight := 0 }

/-- Option A (`m_4 = 23`, `#1295`) `Hop 4` `CDHZ25` ZOOK MSB ZK 128-bit PQ preset (`F9 05`,
`m = 23 -> m_ext = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 8, ood = 2, qpow = 34, salt = 64, R = 5`,
`d0 = 32`, queries `[65, 49, 41, 36, 32]`, full envelope `~527.8 KiB < 560,000 B`). -/
def hop4Cdhz25M23ZkParams : WhirParams :=
  { logNumRows := 23, numCols := 20, logBlowup0 := 8, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 34,
    zkSaltBytes := 64, queries := [65, 49, 41, 36, 32],
    mode := .zk, capHeight := 0 }

/-- Option A (`m_4 = 23`, `#1295`) `Hop 4` `v7-J` Transparent 128-bit PQ preset (`F9 04`,
`m = 23, C = 20, b0 = 9, k = 3, s = 1, fln = 8, ood = 2, qpow = 28, R = 5`, `d0 = 32`,
queries `[58, 46, 39, 34, 31]`, full envelope `~449.5 KiB < 512,000 B`). -/
def hop4V7JM23TransParams : WhirParams :=
  { logNumRows := 23, numCols := 20, logBlowup0 := 9, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [58, 46, 39, 34, 31],
    mode := .transparent, capHeight := 0 }

/-- Option A (`m_4 = 23`, `#1295`) `Hop 4` `CDHZ25` Transparent 128-bit PQ preset (`F9 04`,
`m = 23, C = 20, b0 = 9, k = 3, s = 1, fln = 8, ood = 2, qpow = 28, R = 5`, `d0 = 32`,
queries `[60, 47, 40, 35, 32]`, full envelope `~460.6 KiB < 512,000 B`). -/
def hop4Cdhz25M23TransParams : WhirParams :=
  { logNumRows := 23, numCols := 20, logBlowup0 := 9, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [60, 47, 40, 35, 32],
    mode := .transparent, capHeight := 0 }

/-- `Hop 3` `v7-J` Transparent `S = 1` fast tier (`hop3Tier = 1`, `F9 04`,
`m = 24, C = 20, b0 = 5, k = 3, s = 1, fln = 9, qpow = 28, R = 5`, `d0 = 29`, `80 GiB` LDE). -/
def hop3V7J1ShParams : WhirParams :=
  { logNumRows := 24, numCols := 20, logBlowup0 := 5, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [100, 69, 54, 44, 37],
    mode := .transparent, capHeight := 0 }

/-- `Hop 3` `v7-J` Transparent `S ≤ 5` tier (`hop3Tier = 2`, `F9 04`,
`m = 26, C = 20, b0 = 5, k = 3, s = 1, fln = 8, qpow = 28, R = 6`, `d0 = 31`, `~8,874` BLAKE2b comps). -/
def hop3V7J5ShParams : WhirParams :=
  { logNumRows := 26, numCols := 20, logBlowup0 := 5, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [101, 69, 54, 44, 38, 33],
    mode := .transparent, capHeight := 0 }

/-- `Hop 3` `v7-J` Transparent `S ≤ 5` low-blowup Lean-certified `b0 = 4` backup preset (`F9 04`,
`m = 26, C = 20, b0 = 4, k = 3, s = 1, fln = 8, qpow = 28, R = 6`, `d0 = 30`, `160 GiB` LDE;
synced with Rust `WhirParams::hop3_v7_j_5sh_b4`). -/
def hop3V7J5ShB4Params : WhirParams :=
  { logNumRows := 26, numCols := 20, logBlowup0 := 4, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [126, 81, 60, 48, 40, 35],
    mode := .transparent, capHeight := 0 }

/-- `Hop 3` `v7-J` Transparent `S ≤ 8` general tier (`hop3Tier = 0`, `F9 04`,
`m = 27, C = 20, b0 = 5, k = 3, s = 1, fln = 9, qpow = 28, R = 6`, `d0 = 32`, `~9,421` BLAKE2b comps
verified inside `Hop 4a` `m = 24`'s `4,177,920`-macro-row capacity). -/
def hop3V7J8ShParams : WhirParams :=
  { logNumRows := 27, numCols := 20, logBlowup0 := 5, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [103, 70, 54, 45, 38, 34],
    mode := .transparent, capHeight := 0 }

/-- `Hop 3` `v7-J` Transparent `S ≤ 8` low-blowup variant (`F9 04`,
`m = 27, C = 20, b0 = 4, k = 3, s = 1, fln = 9, qpow = 28, R = 6`, `d0 = 31`, `320 GiB` LDE). -/
def hop3V7J8ShB4Params : WhirParams :=
  { logNumRows := 27, numCols := 20, logBlowup0 := 4, foldingFactor := 3,
    domainShrink := 1, logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 28,
    zkSaltBytes := 0, queries := [128, 81, 61, 49, 41, 35],
    mode := .transparent, capHeight := 0 }

/-- Kernel-certified `Hop 4` `v7-J` ladder at `(7 / 8) / 2^259`. -/
def hop4V7JCert (mode : WhirMode := .zk) : WhirParamCert where
  params := hop4V7JParams mode
  rounds := match mode with
    | .zk => [
        ⟨23,  8, 82266, 68719472639, 63, 32, 259, 7, 8⟩,
        ⟨20, 10, 26627, 34359721983, 48, 32, 259, 7, 8⟩,
        ⟨17, 12, 14835, 17179803647, 40, 32, 259, 7, 8⟩,
        ⟨14, 14, 13856,  8589672443, 35, 32, 259, 7, 8⟩,
        ⟨11, 16,  9194,  4293918591, 31, 32, 259, 7, 8⟩
      ]
    | .transparent => [
        ⟨22,  8, 80800, 68719468543, 64, 28, 259, 7, 8⟩,
        ⟨19, 10, 28271, 34359705599, 49, 28, 259, 7, 8⟩,
        ⟨16, 12, 18642, 17179738111, 41, 28, 259, 7, 8⟩,
        ⟨13, 14, 10306,  8589410287, 35, 28, 259, 7, 8⟩,
        ⟨10, 16,  7481,  4292869631, 31, 28, 259, 7, 8⟩
      ]

/-- Kernel-certified `Hop 4` `CDHZ25` ladder at `(7 / 8) / 2^259`. -/
def hop4Cdhz25Cert (mode : WhirMode := .zk) : WhirParamCert where
  params := hop4Cdhz25Params mode
  rounds := match mode with
    | .zk => [
        ⟨23,  8, 103825, 68719472639, 64, 34, 259, 7, 8⟩,
        ⟨20, 10,  42386, 34359721983, 49, 34, 259, 7, 8⟩,
        ⟨17, 12,  27628, 17179803647, 41, 34, 259, 7, 8⟩,
        ⟨14, 14,  15740,  8589672443, 35, 34, 259, 7, 8⟩,
        ⟨11, 16,   9195,  4293918591, 31, 34, 259, 7, 8⟩
      ]
    | .transparent => [
        ⟨22,  8, 107800, 68719468543, 66, 28, 259, 7, 8⟩,
        ⟨19, 10,  50050, 34359705599, 51, 28, 259, 7, 8⟩,
        ⟨16, 12,  26850, 17179738111, 42, 28, 259, 7, 8⟩,
        ⟨13, 14,  16100,  8589410287, 36, 28, 259, 7, 8⟩,
        ⟨10, 16,  11650,  4292869631, 32, 28, 259, 7, 8⟩
      ]

/-- Kernel-certified `Hop 3` `S = 1` (`b0 = 8`) / `Hop 4` `v7-J` `m = 24` Transparent ladder
at `(7 / 8) / 2^259` (`qpow = 32`, `d0 = 32`, `[65, 49, 41, 35, 32]`). -/
def hop3V7J1ShB8Cert : WhirParamCert where
  params := hop3V7J1ShB8Params
  rounds := [
    ⟨24,  8, 109800, 68719474687, 65, 32, 259, 7, 8⟩,
    ⟨21, 10,  37547, 34359730175, 49, 32, 259, 7, 8⟩,
    ⟨18, 12,  24531, 17179836415, 41, 32, 259, 7, 8⟩,
    ⟨15, 14,  13856,  8589803518, 35, 32, 259, 7, 8⟩,
    ⟨12, 16,  14196,  4294442975, 32, 32, 259, 7, 8⟩
  ]

/-- Kernel-certified `Hop 4` `v7-J` `m = 24` Transparent ladder at `(7 / 8) / 2^259`. -/
def hop4V7JM24TransCert : WhirParamCert := hop3V7J1ShB8Cert

/-- Kernel-certified `Hop 4` `CDHZ25` `m = 24` Transparent ladder at `(7 / 8) / 2^259`
(`qpow = 32`, `d0 = 32`, `[66, 50, 42, 36, 33]`). -/
def hop4Cdhz25M24TransCert : WhirParamCert where
  params := hop4Cdhz25M24TransParams
  rounds := [
    ⟨24,  8, 123707, 68719474687, 66, 32, 259, 7, 8⟩,
    ⟨21, 10,  48742, 34359730175, 50, 32, 259, 7, 8⟩,
    ⟨18, 12,  33156, 17179836415, 42, 32, 259, 7, 8⟩,
    ⟨15, 14,  20063,  8589803518, 36, 32, 259, 7, 8⟩,
    ⟨12, 16,  19114,  4294442975, 33, 32, 259, 7, 8⟩
  ]

/-- Kernel-certified Option A (`m_4 = 23`) `Hop 4` `v7-J` ZK ladder at `(7 / 8) / 2^259`
(`qpow = 32`, `m_ext = 24`, `d0 = 32`, `[65, 49, 41, 35, 32]`). -/
def hop4V7JM23ZkCert : WhirParamCert where
  params := hop4V7JM23ZkParams
  rounds := [
    ⟨24,  8, 109800, 68719474687, 65, 32, 259, 7, 8⟩,
    ⟨21, 10,  37547, 34359730175, 49, 32, 259, 7, 8⟩,
    ⟨18, 12,  24531, 17179836415, 41, 32, 259, 7, 8⟩,
    ⟨15, 14,  13856,  8589803518, 35, 32, 259, 7, 8⟩,
    ⟨12, 16,  14196,  4294442975, 32, 32, 259, 7, 8⟩
  ]

/-- Kernel-certified Option A (`m_4 = 23`) `Hop 4` `CDHZ25` ZK ladder at `(7 / 8) / 2^259`
(`qpow = 34`, `m_ext = 24`, `d0 = 32`, `[65, 49, 41, 36, 32]`). -/
def hop4Cdhz25M23ZkCert : WhirParamCert where
  params := hop4Cdhz25M23ZkParams
  rounds := [
    ⟨24,  8, 117818, 68719474687, 65, 34, 259, 7, 8⟩,
    ⟨21, 10,  42386, 34359730175, 49, 34, 259, 7, 8⟩,
    ⟨18, 12,  27628, 17179836415, 41, 34, 259, 7, 8⟩,
    ⟨15, 14,  22137,  8589803518, 36, 34, 259, 7, 8⟩,
    ⟨12, 16,  15550,  4294442975, 32, 34, 259, 7, 8⟩
  ]

/-- Kernel-certified Option A (`m_4 = 23`) `Hop 4` `v7-J` Transparent ladder at `(7 / 8) / 2^259`
(`qpow = 28`, `b0 = 9`, `d0 = 32`, `[58, 46, 39, 34, 31]`). -/
def hop4V7JM23TransCert : WhirParamCert where
  params := hop4V7JM23TransParams
  rounds := [
    ⟨23,  9, 78367, 48592005103, 58, 28, 259, 7, 8⟩,
    ⟨20, 11, 27039, 24295992414, 46, 28, 259, 7, 8⟩,
    ⟨17, 13, 19533, 12147955658, 39, 28, 259, 7, 8⟩,
    ⟨14, 15,  9609,  6073815633, 34, 28, 259, 7, 8⟩,
    ⟨11, 17,  8537,  3036258954, 31, 28, 259, 7, 8⟩
  ]

/-- Kernel-certified Option A (`m_4 = 23`) `Hop 4` `CDHZ25` Transparent ladder at `(7 / 8) / 2^259`
(`qpow = 28`, `b0 = 9`, `d0 = 32`, `[60, 47, 40, 35, 32]`). -/
def hop4Cdhz25M23TransCert : WhirParamCert where
  params := hop4Cdhz25M23TransParams
  rounds := [
    ⟨23,  9, 104850, 48592005103, 60, 28, 259, 7, 8⟩,
    ⟨20, 11,  45950, 24295992414, 47, 28, 259, 7, 8⟩,
    ⟨17, 13,  30000, 12147955658, 40, 28, 259, 7, 8⟩,
    ⟨14, 15,  19900,  6073815633, 35, 28, 259, 7, 8⟩,
    ⟨11, 17,  16150,  3036258954, 32, 28, 259, 7, 8⟩
  ]

/-- Kernel-certified `Hop 3` `v7-J` `S = 1` ladder at `(7 / 8) / 2^259`. -/
def hop3V7J1ShCert : WhirParamCert where
  params := hop3V7J1ShParams
  rounds := [
    ⟨24,  5, 103241, 194368026205, 100, 28, 259, 7, 8⟩,
    ⟨21,  7,  40444,  97183992828,  69, 28, 259, 7, 8⟩,
    ⟨18,  9,  30334,  48591915317,  54, 28, 259, 7, 8⟩,
    ⟨15, 11,  17203,  24295633269,  44, 28, 259, 7, 8⟩,
    ⟨12, 13,   8832,  12146518998,  37, 28, 259, 7, 8⟩
  ]

/-- Kernel-certified `Hop 3` `v7-J` `S ≤ 5` (`b0 = 5`) ladder at `(7 / 8) / 2^259`. -/
def hop3V7J5ShCert : WhirParamCert where
  params := hop3V7J5ShParams
  rounds := [
    ⟨26,  5, 116750, 194368030550, 101, 28, 259, 7, 8⟩,
    ⟨23,  7,  40444,  97184010206,  69, 28, 259, 7, 8⟩,
    ⟨20,  9,  30334,  48591984829,  54, 28, 259, 7, 8⟩,
    ⟨17, 11,  17202,  24295911317,  44, 28, 259, 7, 8⟩,
    ⟨14, 13,  15488,  12147631266,  38, 28, 259, 7, 8⟩,
    ⟨11, 15,   9015,   6072517908,  33, 28, 259, 7, 8⟩
  ]

/-- Kernel-certified `Hop 3` `v7-J` `S ≤ 5` (`b0 = 4`) ladder at `(7 / 8) / 2^259`. -/
def hop3V7J5ShB4Cert : WhirParamCert where
  params := hop3V7J5ShB4Params
  rounds := [
    ⟨26,  4, 127164, 274877904895, 126, 28, 259, 7, 8⟩,
    ⟨23,  6,  55742, 137438945279,  81, 28, 259, 7, 8⟩,
    ⟨20,  8,  28076,  68719443967,  60, 28, 259, 7, 8⟩,
    ⟨17, 10,  17777,  34359607295,  48, 28, 259, 7, 8⟩,
    ⟨14, 12,  10396,  17179344887,  40, 28, 259, 7, 8⟩,
    ⟨11, 14,  10312,   8587837183,  35, 28, 259, 7, 8⟩
  ]

/-- Kernel-certified `Hop 3` `v7-J` `S ≤ 8` (`b0 = 5`, `d0 = 32`) ladder at `(7 / 8) / 2^259`. -/
def hop3V7J8ShCert : WhirParamCert where
  params := hop3V7J8ShParams
  rounds := [
    ⟨27,  5, 143602, 194368031274, 103, 28, 259, 7, 8⟩,
    ⟨24,  7,  54315,  97184013102,  70, 28, 259, 7, 8⟩,
    ⟨21,  9,  30334,  48591996414,  54, 28, 259, 7, 8⟩,
    ⟨18, 11,  26465,  24295957658,  45, 28, 259, 7, 8⟩,
    ⟨15, 13,  15488,  12147816634,  38, 28, 259, 7, 8⟩,
    ⟨12, 15,  14478,   6073259499,  34, 28, 259, 7, 8⟩
  ]

/-- Kernel-certified `Hop 3` `v7-J` `S ≤ 8` (`b0 = 4`, `d0 = 31`) ladder at `(7 / 8) / 2^259`. -/
def hop3V7J8ShB4Cert : WhirParamCert where
  params := hop3V7J8ShB4Params
  rounds := [
    ⟨27,  4, 150762, 274877905919, 128, 28, 259, 7, 8⟩,
    ⟨24,  6,  55742, 137438949375,  81, 28, 259, 7, 8⟩,
    ⟨21,  8,  41065,  68719460351,  61, 28, 259, 7, 8⟩,
    ⟨18, 10,  28271,  34359672831,  49, 28, 259, 7, 8⟩,
    ⟨15, 12,  18642,  17179607037,  41, 28, 259, 7, 8⟩,
    ⟨12, 14,  10308,   8588885951,  35, 28, 259, 7, 8⟩
  ]

theorem hop4V7JCert_zk_ok : (hop4V7JCert .zk).checkOK = true := by decide +kernel
theorem hop4V7JCert_transparent_ok : (hop4V7JCert .transparent).checkOK = true := by decide +kernel
theorem hop4Cdhz25Cert_zk_ok : (hop4Cdhz25Cert .zk).checkOK = true := by decide +kernel
theorem hop4Cdhz25Cert_transparent_ok : (hop4Cdhz25Cert .transparent).checkOK = true := by decide +kernel
theorem hop3V7J1ShB8Cert_ok : hop3V7J1ShB8Cert.checkOK = true := by decide +kernel
theorem hop4V7JM24TransCert_ok : hop4V7JM24TransCert.checkOK = true := hop3V7J1ShB8Cert_ok
theorem hop4Cdhz25M24TransCert_ok : hop4Cdhz25M24TransCert.checkOK = true := by decide +kernel
theorem hop4V7JM23ZkCert_ok : hop4V7JM23ZkCert.checkOK = true := by decide +kernel
theorem hop4Cdhz25M23ZkCert_ok : hop4Cdhz25M23ZkCert.checkOK = true := by decide +kernel
theorem hop4V7JM23TransCert_ok : hop4V7JM23TransCert.checkOK = true := by decide +kernel
theorem hop4Cdhz25M23TransCert_ok : hop4Cdhz25M23TransCert.checkOK = true := by decide +kernel
theorem hop3V7J1ShCert_ok : hop3V7J1ShCert.checkOK = true := by decide +kernel
theorem hop3V7J5ShCert_ok : hop3V7J5ShCert.checkOK = true := by decide +kernel
theorem hop3V7J5ShB4Cert_ok : hop3V7J5ShB4Cert.checkOK = true := by decide +kernel
theorem hop3V7J8ShCert_ok : hop3V7J8ShCert.checkOK = true := by decide +kernel
theorem hop3V7J8ShB4Cert_ok : hop3V7J8ShB4Cert.checkOK = true := by decide +kernel

end Cryptix.CertiWHIR
