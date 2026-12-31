import CryptixProofs.CertiAkita.V7System

/-!
# V7 fixed-key audit

Lock the public key checks and the precise message and shard
decoder assumptions consumed by pinned batch soundness.
-/

open Cryptix.CertiAkita.V7 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiAkita.V7.FixedKey

/--
info: def Cryptix.CertiAkita.V7.FixedKey.check : System Goldilocks Digest64 → BatchBounds → Bool :=
fun sys B => sys.admissible && Admissible.mainWidthOk sys && decide (Admissible.boundsMax sys B < Goldilocks.order)
-/
#guard_msgs (whitespace := lax) in
#print FixedKey.check

/--
info: def Cryptix.CertiAkita.V7.FixedKey.variant : System Goldilocks Digest64 →
  BatchBounds → Variant Goldilocks GoldilocksExt5 Digest64 :=
fun sys B => batchVariant sys B.toBounds (Admissible.boundsMax sys B)
-/
#guard_msgs (whitespace := lax) in
#print FixedKey.variant

/--
info: structure Cryptix.CertiAkita.V7.FixedKey.Facts (sys : System Goldilocks Digest64) (B : BatchBounds) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.V7.FixedKey.Facts.dec0 : ∀ {p : BatchPreamble Goldilocks Digest64},
      PreOk sys B.toBounds p → (variant sys B).dec0 (batchFirstMessage sys p) = some p
  Cryptix.CertiAkita.V7.FixedKey.Facts.shard : ∀ (γ : GoldilocksExt5) {i : ℕ},
      i < B.shards →
        ∀ (rest : Cryptix.CertiFRI.Exec.RawMsg Goldilocks GoldilocksExt5 Digest64),
          (variant sys B).shard (Cryptix.CertiFRI.Observation.ext γ :: observeNat i :: rest) = i
  Cryptix.CertiAkita.V7.FixedKey.Facts.plain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain
  Cryptix.CertiAkita.V7.FixedKey.Facts.main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth
  Cryptix.CertiAkita.V7.FixedKey.Facts.fixed : sys.FixedOk
  Cryptix.CertiAkita.V7.FixedKey.Facts.height : sys.HeightOk
constructor:
  Cryptix.CertiAkita.V7.FixedKey.Facts.mk {sys : System Goldilocks Digest64} {B : BatchBounds}
    (dec0 :
      ∀ {p : BatchPreamble Goldilocks Digest64},
        PreOk sys B.toBounds p → (variant sys B).dec0 (batchFirstMessage sys p) = some p)
    (shard :
      ∀ (γ : GoldilocksExt5) {i : ℕ},
        i < B.shards →
          ∀ (rest : Cryptix.CertiFRI.Exec.RawMsg Goldilocks GoldilocksExt5 Digest64),
            (variant sys B).shard (Cryptix.CertiFRI.Observation.ext γ :: observeNat i :: rest) = i)
    (plain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (fixed : sys.FixedOk) (height : sys.HeightOk) : Facts sys B
-/
#guard_msgs (whitespace := lax) in
#print FixedKey.Facts

/--
info: check_iff : ∀ (sys : System Goldilocks Digest64) (B : BatchBounds),
  check sys B = true ↔
    sys.admissible = true ∧ Admissible.mainWidthOk sys = true ∧ Admissible.boundsMax sys B < Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @FixedKey.check_iff

/--
info: reduced_iff : ∀ (sys : System Goldilocks Digest64) (B : BatchBounds) {d : ℕ},
  d ≤ sys.maxLogDegree →
    check sys B = true →
      (check (Cryptix.CertiAkita.V7Degree.reduce sys d) B = true ↔
        Admissible.heightOk (Cryptix.CertiAkita.V7Degree.reduce sys d) = true)
-/
#guard_msgs (whitespace := lax) in
#check @FixedKey.reduced_iff

/--
info: facts : ∀ (sys : System Goldilocks Digest64) (B : BatchBounds), check sys B = true → Facts sys B
-/
#guard_msgs (whitespace := lax) in
#check @FixedKey.facts

/--
info: @Facts.hdecV : ∀ {sys : System Goldilocks Digest64} {B : BatchBounds},
  Facts sys B →
    ∀ (a : PAttemptPruned Goldilocks GoldilocksExt5 Digest64),
      BatchCoveredPinned sys B.toBounds a →
        (fun x => True) a →
          PreOk sys B.toBounds a.batch.preamble →
            (variant sys B).dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Facts.hdecV

/--
info: @Facts.hshardV : ∀ {sys : System Goldilocks Digest64} {B : BatchBounds},
  Facts sys B →
    ∀ (γ : GoldilocksExt5) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64)),
      i < B.toBounds.shards →
        (variant sys B).shard (Cryptix.CertiFRI.Observation.ext γ :: ([observeNat i] ++ secondMessage proof)) = i
-/
#guard_msgs (whitespace := lax) in
#check @Facts.hshardV

/--
info: 'Cryptix.CertiAkita.V7.FixedKey.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FixedKey.check_iff

/--
info: 'Cryptix.CertiAkita.V7.FixedKey.reduced_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FixedKey.reduced_iff

/--
info: 'Cryptix.CertiAkita.V7.FixedKey.facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FixedKey.facts

/--
info: 'Cryptix.CertiAkita.V7.FixedKey.Facts.hdecV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Facts.hdecV

/--
info: 'Cryptix.CertiAkita.V7.FixedKey.Facts.hshardV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Facts.hshardV
