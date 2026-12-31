import CryptixProofs.CertiAkita.V7MainPort

/-!
# Dynamic v7 port audit

Lock the exact prefix capacity, the short boundary test and the
processor cost when the physical domain includes the entire prefix.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.cap : System5 → BatchBounds → ℕ :=
fun sys b =>
  max (Physical.firstCap (Profile.capped sys) b)
    (72 + 40 * Cryptix.CertiFRI.Qrom.pinnedMsgMax (Profile.capped sys) b.toBounds 5)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.cap

/--
info: def Cryptix.CertiAkita.V7.WireHash.span : System5 → ℕ → ℕ :=
fun sys extra => WireHash.limit (Profile.capped sys) extra
-/
#guard_msgs (whitespace := lax) in
#print WireHash.span

/--
info: def Cryptix.CertiAkita.V7.WireHash.width : System5 → ℕ → ℕ :=
fun sys extra => 512 + (Nat.clog 2 (WireHash.span sys extra + 1) + WireHash.span sys extra * 8)
-/
#guard_msgs (whitespace := lax) in
#print WireHash.width

/--
info: def Cryptix.CertiAkita.V7.Port.cost : {Z : Type} →
  [inst : Fintype Z] → Meter.Compile.APQ2.Processor → {j : ℕ} → Port.Strategy Z j → Meter.Cost :=
fun {Z} [Fintype Z] B {j} A =>
  { time := (Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 54948974 + 306 * j,
    width := 2 * B.width + 16979928 + 103 * j, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Port.cost

/--
info: MainPort.sizes : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      Physical.firstCap (Profile.capped sys) Index.dynamicBounds = 4944 ∧
        Cryptix.CertiFRI.Qrom.pinnedMsgMax (Profile.capped sys) Index.dynamicBounds.toBounds 5 = 156736
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.sizes

/--
info: MainPort.dynamic_cap : ∀ (sys : System5),
  sys.circuits.size = 62 → maxWidthBound sys 5 = 1264 → PrefixChain.cap sys Index.dynamicBounds = 6269512
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.dynamic_cap

/--
info: MainPort.fits_iff : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        ∀ (extra : ℕ),
          PrefixChain.cap sys Index.dynamicBounds ≤ WireHash.span sys extra ↔
            PrefixChain.cap sys Index.dynamicBounds ≤ extra
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.fits_iff

/--
info: MainPort.dynamic_span : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 → WireHash.span sys (PrefixChain.cap sys Index.dynamicBounds) = 6269512
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.dynamic_span

/--
info: MainPort.one_short : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        WireHash.span sys (PrefixChain.cap sys Index.dynamicBounds - 1) = 6269511 ∧
          ¬PrefixChain.cap sys Index.dynamicBounds ≤ WireHash.span sys (PrefixChain.cap sys Index.dynamicBounds - 1)
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.one_short

/--
info: MainPort.dynamic_width : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 → WireHash.width sys (PrefixChain.cap sys Index.dynamicBounds) = 50156631
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.dynamic_width

/--
info: MainPort.short_width : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        WireHash.width sys (PrefixChain.cap sys Index.dynamicBounds - 1) + 8 =
          WireHash.width sys (PrefixChain.cap sys Index.dynamicBounds)
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.short_width

/--
info: MainPort.dynamic_port : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        WireHash.width sys (PrefixChain.cap sys Index.dynamicBounds) + 1 = 50156632 ∧
          (WireHash.format sys (PrefixChain.cap sys Index.dynamicBounds)).keyWidth = 50318965 ∧
            Meter.logWidth (WireHash.format sys (PrefixChain.cap sys Index.dynamicBounds)).keyWidth
                  Cryptix.CertiBlake2b.Digest64 =
                50319478 ∧
              Meter.ioTicks (WireHash.format sys (PrefixChain.cap sys Index.dynamicBounds)).keyWidth
                    Cryptix.CertiBlake2b.Digest64 =
                  100638955 ∧
                (WireHash.format sys (PrefixChain.cap sys Index.dynamicBounds)).result.width = 532483 ∧
                  Meter.bits (Port.OutputWord (WireHash.width sys (PrefixChain.cap sys Index.dynamicBounds) + 1)) =
                    51056623
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.dynamic_port

/--
info: MainPort.dynamic_cost : ∀ (sys : System5),
  sys.circuits.size = 62 →
    maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        ∀ (B : Meter.Compile.APQ2.Processor) (A : WireHash.Strategy sys (PrefixChain.cap sys Index.dynamicBounds)),
          Port.cost B A =
            { time := (Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 15402878366,
              width := 2 * B.width + 5183113024, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @MainPort.dynamic_cost

/--
info: 'Cryptix.CertiAkita.V7.MainPort.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.sizes

/--
info: 'Cryptix.CertiAkita.V7.MainPort.dynamic_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.dynamic_cap

/--
info: 'Cryptix.CertiAkita.V7.MainPort.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.fits_iff

/--
info: 'Cryptix.CertiAkita.V7.MainPort.dynamic_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.dynamic_span

/--
info: 'Cryptix.CertiAkita.V7.MainPort.one_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.one_short

/--
info: 'Cryptix.CertiAkita.V7.MainPort.dynamic_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.dynamic_width

/--
info: 'Cryptix.CertiAkita.V7.MainPort.short_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.short_width

/--
info: 'Cryptix.CertiAkita.V7.MainPort.dynamic_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.dynamic_port

/--
info: 'Cryptix.CertiAkita.V7.MainPort.dynamic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPort.dynamic_cost
