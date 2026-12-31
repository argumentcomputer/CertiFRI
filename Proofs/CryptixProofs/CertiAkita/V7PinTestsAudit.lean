import CryptixProofs.CertiAkita.V7PinLedger
import CryptixProofs.CertiAkita.V7PinTests

/-!
# Commitment interpretation and shared-round tests

The same interpretation of the Merkle table and preamble supplies the three
physical challenge predicates.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixPrice.Tree : Type :=
Merkle.Query → Cryptix.CertiFRI.P3.Digest64
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.Tree

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixPrice.Interpret : Type :=
PrefixPrice.Tree → PinDraw.Pre → DrawPins.Rows
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.Interpret

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.physical : (sys : System5) →
  (extra : ℕ) → WireHash.Table → PinDraw.World sys extra → WireHash.Label → WireHash.Reply :=
fun sys extra outside T => WireHash.only (Profile.capped sys) extra outside T
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.physical

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.tree : (sys : System5) →
  (extra : ℕ) → WireHash.Table → PinDraw.World sys extra → Merkle.Query → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra outside T => WireHash.merklePart (PrefixPrice.physical sys extra outside T)
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.tree

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.frozen : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table →
      {D : Type} →
        (e : D ↪ WireHash.Right sys extra) →
          (Cryptix.CertiAkita.Qrom.Restriction.Extra e → WireHash.Reply) →
            Merkle.Query → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra outside {D} e G =>
  PrefixPrice.tree sys extra outside
    (Cryptix.CertiAkita.Qrom.Restriction.merge e G fun x => Cryptix.CertiBlake2b.Digest64.zero)
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.frozen

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.pin : System5 →
  PrefixPrice.Interpret → PrefixPrice.Tree → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys policy tree pre =>
  Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (Profile.capped sys)
    (policy tree pre) (Profile.schedule sys).physicalTheta pre
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.pin

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.second : System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    PrefixPrice.Interpret → PrefixPrice.Tree → PrefixChain.Context → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys b policy tree c y =>
  PinDraw.Valid sys b c.1 ∧
    ¬PrefixPrice.pin sys policy tree c.1 c.2.2 ∧
      Cryptix.CertiFRI.Exec.Stark.PinBetaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (Profile.capped sys)
        (policy tree c.1) (Profile.schedule sys).physicalTheta c.1 c.2.2
        (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel c.2.1) y
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.second

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.third : System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    PrefixPrice.Interpret →
      PrefixPrice.Tree → PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys b policy tree v y =>
  have c := v.1;
  PinDraw.Valid sys b c.1 ∧
    ¬PrefixPrice.pin sys policy tree c.1 c.2.2 ∧
      Cryptix.CertiFRI.Exec.Stark.PinGammaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (Profile.capped sys)
        (policy tree c.1) (Profile.schedule sys).physicalTheta c.1 c.2.2
        (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel c.2.1) v.2 y
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.third

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.zMiss : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          PrefixPrice.Interpret → {W : Type} → (W → Option Sponge.Attempt) → W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt =>
  PinDraw.incident sys extra b vk outside
    (fun G => PrefixPrice.pin sys policy (PrefixPrice.frozen sys extra outside (PinDraw.embed sys extra) G)) attempt
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.zMiss

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.betaMiss : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          PrefixPrice.Interpret → {W : Type} → (W → Option Sponge.Attempt) → W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt =>
  PrefixChain.incident₂ sys extra b vk outside attempt fun G =>
    PrefixPrice.second sys b policy (PrefixPrice.frozen sys extra outside (PrefixChain.embed sys extra 2) G)
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.betaMiss

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.gammaMiss : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          PrefixPrice.Interpret → {W : Type} → (W → Option Sponge.Attempt) → W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt =>
  PrefixChain.incident₃ sys extra b vk outside attempt fun G =>
    PrefixPrice.third sys b policy (PrefixPrice.frozen sys extra outside (PrefixChain.embed sys extra 3) G)
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.gammaMiss

/--
info: PrefixPrice.unchanged : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) {D : Type}
  (e : D ↪ WireHash.Right sys extra),
  (∀ (q : Merkle.Query) (fit : (WireHash.label (Sum.inr (Sum.inl q))).2.size ≤ WireHash.span sys extra),
      WireHash.rest (Profile.capped sys) extra (Sum.inl q) fit ∉ Set.range ⇑e) →
    ∀ (T : PinDraw.World sys extra),
      PrefixPrice.frozen sys extra outside e (Cryptix.CertiAkita.Qrom.Restriction.outside e T) =
        PrefixPrice.tree sys extra outside T
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.unchanged

/--
info: PrefixPrice.first_tree : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (T : PinDraw.World sys extra),
  PrefixPrice.frozen sys extra outside (PinDraw.embed sys extra)
      (Cryptix.CertiAkita.Qrom.Restriction.outside (PinDraw.embed sys extra) T) =
    PrefixPrice.tree sys extra outside T
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.first_tree

/--
info: PrefixPrice.other_tree : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (r : UInt64)
  (T : PinDraw.World sys extra),
  PrefixPrice.frozen sys extra outside (PrefixChain.embed sys extra r)
      (Cryptix.CertiAkita.Qrom.Restriction.outside (PrefixChain.embed sys extra r) T) =
    PrefixPrice.tree sys extra outside T
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.other_tree

/--
info: PrefixPrice.z_eq : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Sponge.Attempt) (T : PinDraw.World sys extra),
  PinDraw.z sys extra outside vk a T =
    (DrawPins.first (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T)).toModel
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.z_eq

/--
info: PrefixPrice.b_eq : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Sponge.Attempt) (T : PinDraw.World sys extra),
  PrefixChain.beta sys extra vk outside a T =
    (DrawPins.second (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T)).toModel
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.b_eq

/--
info: PrefixPrice.g_eq : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Sponge.Attempt) (T : PinDraw.World sys extra),
  PrefixChain.gamma sys extra vk outside a T =
    (DrawPins.third (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T)).toModel
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.g_eq

/--
info: PrefixPrice.first_rate : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (policy : PrefixPrice.Interpret),
  Profile.prepared sys b = true →
    ∀ (T : PrefixPrice.Tree) (pre : PinDraw.Pre),
      PinDraw.Valid sys b pre → Cryptix.CertiFRI.Oracle.FractionLE (PrefixPrice.pin sys policy T pre) (PinPrice.zRate b)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.first_rate

/--
info: PrefixPrice.second_rate : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (policy : PrefixPrice.Interpret)
  (T : PrefixPrice.Tree) (c : PrefixChain.Context),
  Cryptix.CertiFRI.Oracle.FractionLE (PrefixPrice.second sys b policy T c) (PinPrice.betaRate b)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.second_rate

/--
info: PrefixPrice.third_rate : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (policy : PrefixPrice.Interpret)
  (T : PrefixPrice.Tree) (v : PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (PrefixPrice.third sys b policy T v) (PinPrice.gammaRate sys b)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.third_rate

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.unchanged

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.first_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.first_tree

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.other_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.other_tree

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.z_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.z_eq

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.b_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.b_eq

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.g_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.g_eq

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.first_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.first_rate

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.second_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.second_rate

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.third_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.third_rate
