import CryptixProofs.CertiAkita.ReprogramBlock

/-!
# Measured single-coordinate extraction

These terms price two distinct replies, their accepted readout and
the alternative matrix response on the same measured branch.
-/

open Cryptix.CertiAkita.OuterAir.Paired.Public.FS

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.twoStat : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Fin 8 → Statistic W :=
fun {W} [Fintype W] s i x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.two s x.2 i
-/
#guard_msgs (whitespace := lax) in
#print twoStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.pairGap : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Fin 8 → Statistic W :=
fun {W} [Fintype W] s i x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.advantage s x.2 i
-/
#guard_msgs (whitespace := lax) in
#print pairGap

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.blockStat : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Fin 8 → Statistic W :=
fun {W} [Fintype W] s i x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.blocks s x.2 i
-/
#guard_msgs (whitespace := lax) in
#print blockStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.conflictStat : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Fin 8 → Statistic W :=
fun {W} [Fintype W] s i x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.matrix s x.2 i
-/
#guard_msgs (whitespace := lax) in
#print conflictStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.alternatives : {W : Type} →
  [inst : Fintype W] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
        (W → ByteArray) →
          Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64
              W →
            ℕ → Fin 8 → ℝ :=
fun {W} [Fintype W] s context frame A Q i =>
  mean context frame A Q (blockStat s i) + mean context frame A Q (conflictStat s i) +
    mean context frame A Q (pairGap s i)
-/
#guard_msgs (whitespace := lax) in
#print alternatives

/--
info: @pair_tangent : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8) {r : ℝ},
  0 ≤ r →
    3 * r ^ 2 * mean context frame A Q (shotStat s) ≤
      2 * r ^ 3 + mean context frame A Q (pairGap s i) + 1 / 2 ^ 128 * mean context frame A Q (shotStat s) +
        mean context frame A Q (twoStat s i)
-/
#guard_msgs (whitespace := lax) in
#check @pair_tangent

/--
info: @pair_lower : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8),
  have p := mean context frame A Q (shotStat s);
  p ^ 3 ≤ mean context frame A Q (twoStat s i) + mean context frame A Q (pairGap s i) + p / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @pair_lower

/--
info: @pair_transfer : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (success s context frame extra) ^ 3 ≤
    loss Q ^ 3 *
      (mean context frame A Q (twoStat s i) + mean context frame A Q (pairGap s i) +
        mean context frame A Q (shotStat s) / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @pair_transfer

/--
info: @exact_split : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8),
  mean context frame A Q (twoStat s i) =
    mean context frame A Q (blockStat s i) + mean context frame A Q (conflictStat s i)
-/
#guard_msgs (whitespace := lax) in
#check @exact_split

/--
info: @selected_block : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8),
  have p := mean context frame A Q (shotStat s);
  p ^ 3 ≤ alternatives s context frame A Q i + p / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @selected_block

/--
info: @fs_to_block : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (success s context frame extra) ^ 3 ≤
    loss Q ^ 3 * (alternatives s context frame A Q i + mean context frame A Q (shotStat s) / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @fs_to_block

/--
info: @either_bound : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (i : Fin 8),
  have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (success s context frame extra);
  a ≤ loss Q * (1 / 2 ^ 63) ∨ 3 / 4 * a ^ 3 ≤ loss Q ^ 3 * alternatives s context frame A Q i
-/
#guard_msgs (whitespace := lax) in
#check @either_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.pair_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_tangent

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.pair_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_lower

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.pair_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_transfer

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.exact_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_split

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.selected_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selected_block

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.fs_to_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fs_to_block

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.either_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms either_bound
