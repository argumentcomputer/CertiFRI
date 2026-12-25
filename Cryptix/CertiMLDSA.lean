/-
  Umbrella export for `Cryptix.CertiMLDSA` — pure-Lean NIST FIPS 204
  `ML-DSA-65` (Category 3) and `ML-DSA-87` (Category 5).
-/

module

public import Cryptix.CertiMLDSA.Params
public import Cryptix.CertiMLDSA.Ntt
public import Cryptix.CertiMLDSA.Encoding
public import Cryptix.CertiMLDSA.Core

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLDSA

open Cryptix.CertiMLDSA.Core

/-- Deterministic `ML-DSA-65` key generation from 32-byte seed `ξ`. -/
@[inline] def keygen65 (xi : ByteArray) : Option (ByteArray × ByteArray) :=
  keygenInternal mlDsa65 xi

/-- Pure-mode `ML-DSA-65` hedged signing (`ctx.size ≤ 255`, `rnd.size = 32`). -/
@[inline] def sign65 (sk msg ctx rnd : ByteArray) : Option ByteArray :=
  sign mlDsa65 sk msg ctx rnd

/-- Pure-mode `ML-DSA-65` deterministic signing (`rnd = 0^32`, `ctx.size ≤ 255`). -/
@[inline] def signDet65 (sk msg ctx : ByteArray) : Option ByteArray :=
  signDeterministic mlDsa65 sk msg ctx

/-- Pure-mode `ML-DSA-65` verification (`ctx.size ≤ 255`). -/
@[inline] def verify65 (pk msg ctx sig : ByteArray) : Bool :=
  verify mlDsa65 pk msg ctx sig

/-- Deterministic `ML-DSA-87` key generation from 32-byte seed `ξ`. -/
@[inline] def keygen87 (xi : ByteArray) : Option (ByteArray × ByteArray) :=
  keygenInternal mlDsa87 xi

/-- Pure-mode `ML-DSA-87` hedged signing (`ctx.size ≤ 255`, `rnd.size = 32`). -/
@[inline] def sign87 (sk msg ctx rnd : ByteArray) : Option ByteArray :=
  sign mlDsa87 sk msg ctx rnd

/-- Pure-mode `ML-DSA-87` deterministic signing (`rnd = 0^32`, `ctx.size ≤ 255`). -/
@[inline] def signDet87 (sk msg ctx : ByteArray) : Option ByteArray :=
  signDeterministic mlDsa87 sk msg ctx

/-- Pure-mode `ML-DSA-87` verification (`ctx.size ≤ 255`). -/
@[inline] def verify87 (pk msg ctx sig : ByteArray) : Bool :=
  verify mlDsa87 pk msg ctx sig

end Cryptix.CertiMLDSA
