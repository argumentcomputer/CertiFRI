/-
  Umbrella export for `Cryptix.CertiFNDSA` — pure-Lean, zero-Mathlib,
  constant-time NIST FIPS 206 (`FN-DSA` / `Falcon-512` & `Falcon-1024`)
  built over pure-`UInt64` branchless IEEE-754 binary64 `SoftF64` (zero
  hardware FP!), `Cryptix.Sha3` (`SHAKE256`), mod-`12289` negacyclic NTT,
  split-complex `SoftF64` FFT + `ffLDL`, fast Fourier sampling, and
  canonical Golomb-Rice signature compression.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.CertiFNDSA.Params
public import Cryptix.CertiFNDSA.SoftF64
public import Cryptix.CertiFNDSA.Ntt
public import Cryptix.CertiFNDSA.Fft
public import Cryptix.CertiFNDSA.Codec
public import Cryptix.CertiFNDSA.Core

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiFNDSA

open Cryptix.CertiFNDSA.Core

/-- Validate an NTRU secret basis `(f, g, F, G)` (`f*G - g*F = 12289 mod (X^n + 1)`). -/
@[inline] def validateBasis (sk : SecretBasis) : Bool :=
  checkNtruBasis sk

/-- Derive canonical encoded public key from a valid `SecretBasis`. -/
@[inline] def derivePublicKey (sk : SecretBasis) : Option ByteArray :=
  publicKeyFromBasis sk

/-- Pre-expand an NTRU secret basis into its `SoftF64` FFT basis and `ffLDL` tree. -/
@[inline] def expandKey (sk : SecretBasis) : ExpandedKey :=
  expandSecretKey sk

/-- Sign `msg` with a pre-expanded key, 40-byte `nonce`, and deterministic CSPRNG `seed`. -/
@[inline] def signWithExpandedKey (ek : ExpandedKey) (msg nonce seed : ByteArray) :
    Option ByteArray :=
  signExpanded ek msg nonce seed

/-- Sign `msg` with `SecretBasis`, 40-byte `nonce`, and deterministic CSPRNG `seed`. -/
@[inline] def signBasis (sk : SecretBasis) (msg nonce seed : ByteArray) :
    Option ByteArray :=
  Core.sign sk msg nonce seed

/-- Verify an `fndsa16` (`n = 16`, test parameter set) signature (integer-only mod-`q` NTT). -/
@[inline] def verify16 (pk msg sig : ByteArray) : Bool :=
  Core.verify fndsa16 pk msg sig

/-- Verify a `Falcon-512` (`n = 512`, NIST Category 1) signature (integer-only mod-`q` NTT). -/
@[inline] def verify512 (pk msg sig : ByteArray) : Bool :=
  Core.verify falcon512 pk msg sig

/-- Verify a `Falcon-1024` (`n = 1024`, NIST Category 5) signature (integer-only mod-`q` NTT). -/
@[inline] def verify1024 (pk msg sig : ByteArray) : Bool :=
  Core.verify falcon1024 pk msg sig

end Cryptix.CertiFNDSA
