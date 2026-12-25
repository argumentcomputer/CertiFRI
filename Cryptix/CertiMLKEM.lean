/-
  Umbrella export for `Cryptix.CertiMLKEM` — pure-Lean NIST FIPS 203
  `ML-KEM-768` (Category 3) and `ML-KEM-1024` (Category 5).
-/

module

public import Cryptix.CertiMLKEM.Params
public import Cryptix.CertiMLKEM.Ntt
public import Cryptix.CertiMLKEM.Encoding
public import Cryptix.CertiMLKEM.Core

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLKEM

open Cryptix.CertiMLKEM.Core

/-- Deterministic `ML-KEM-768` key generation from 32-byte seeds `(d, z)`. -/
@[inline] def keygen768 (d z : ByteArray) : Option (ByteArray × ByteArray) :=
  keygenInternal mlKem768 d z

/-- Deterministic `ML-KEM-768` encapsulation with full §7.2 `ek` validation. -/
@[inline] def encaps768 (ek m : ByteArray) : Option (ByteArray × ByteArray) :=
  encapsInternal mlKem768 ek m

/-- `ML-KEM-768` decapsulation with branchless constant-time implicit rejection. -/
@[inline] def decaps768 (dk c : ByteArray) : Option ByteArray :=
  decapsInternal mlKem768 dk c

/-- Deterministic `ML-KEM-1024` key generation from 32-byte seeds `(d, z)`. -/
@[inline] def keygen1024 (d z : ByteArray) : Option (ByteArray × ByteArray) :=
  keygenInternal mlKem1024 d z

/-- Deterministic `ML-KEM-1024` encapsulation with full §7.2 `ek` validation. -/
@[inline] def encaps1024 (ek m : ByteArray) : Option (ByteArray × ByteArray) :=
  encapsInternal mlKem1024 ek m

/-- `ML-KEM-1024` decapsulation with branchless constant-time implicit rejection. -/
@[inline] def decaps1024 (dk c : ByteArray) : Option ByteArray :=
  decapsInternal mlKem1024 dk c

end Cryptix.CertiMLKEM
