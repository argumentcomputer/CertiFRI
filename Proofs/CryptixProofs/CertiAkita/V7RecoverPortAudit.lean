import CryptixProofs.CertiAkita.V7RecoverPort

/-! Guards on the dynamic v7 recovery capacity, its boundary and the full port cost. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.countCap : Cryptix.CertiAkita.V7.System5 → ℕ :=
fun s => 9 * s.circuits.size * Cryptix.CertiFRI.Exec.Stark.maxWidthBound s 5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.countCap

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.cap : Cryptix.CertiAkita.V7.System5 → ℕ :=
fun s => 72 + 40 * Cryptix.CertiAkita.V7.RecoverLayout.countCap s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.cap

/--
info: def Cryptix.CertiAkita.V7.Recovery.cap : Cryptix.CertiAkita.V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b =>
  max (Cryptix.CertiAkita.V7.PrefixChain.cap sys b)
    (Cryptix.CertiAkita.V7.RecoverLayout.cap (Cryptix.CertiAkita.V7.Profile.capped sys))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.cap

/--
info: def Cryptix.CertiAkita.V7.WireHash.span : Cryptix.CertiAkita.V7.System5 → ℕ → ℕ :=
fun sys extra => Cryptix.CertiAkita.V7.WireHash.limit (Cryptix.CertiAkita.V7.Profile.capped sys) extra
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.span

/--
info: def Cryptix.CertiAkita.V7.WireHash.width : Cryptix.CertiAkita.V7.System5 → ℕ → ℕ :=
fun sys extra =>
  512 +
    (Nat.clog 2 (Cryptix.CertiAkita.V7.WireHash.span sys extra + 1) + Cryptix.CertiAkita.V7.WireHash.span sys extra * 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.width

/--
info: def Cryptix.CertiAkita.V7.Port.cost : {Z : Type} →
  [inst : Fintype Z] →
    Cryptix.CertiAkita.Meter.Compile.APQ2.Processor →
      {j : ℕ} → Cryptix.CertiAkita.V7.Port.Strategy Z j → Cryptix.CertiAkita.Meter.Cost :=
fun {Z} [Fintype Z] B {j} A =>
  { time := (Cryptix.CertiAkita.Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 54948974 + 306 * j,
    width := 2 * B.width + 16979928 + 103 * j, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Port.cost

/--
info: Cryptix.CertiAkita.V7.RecoverPort.sizes : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      Cryptix.CertiAkita.V7.PrefixChain.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds = 6269512 ∧
        Cryptix.CertiAkita.V7.RecoverLayout.countCap (Cryptix.CertiAkita.V7.Profile.capped sys) = 705312 ∧
          Cryptix.CertiAkita.V7.RecoverLayout.cap (Cryptix.CertiAkita.V7.Profile.capped sys) = 28212552
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.sizes

/--
info: Cryptix.CertiAkita.V7.RecoverPort.dynamic_cap : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds = 28212552
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.dynamic_cap

/--
info: Cryptix.CertiAkita.V7.RecoverPort.fits_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        ∀ (extra : ℕ),
          Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds ≤
              Cryptix.CertiAkita.V7.WireHash.span sys extra ↔
            Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds ≤ extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.fits_iff

/--
info: Cryptix.CertiAkita.V7.RecoverPort.dynamic_span : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        Cryptix.CertiAkita.V7.WireHash.span sys
            (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds) =
          28212552
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.dynamic_span

/--
info: Cryptix.CertiAkita.V7.RecoverPort.one_short : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        Cryptix.CertiAkita.V7.WireHash.span sys
              (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds - 1) =
            28212551 ∧
          ¬Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds ≤
              Cryptix.CertiAkita.V7.WireHash.span sys
                (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds - 1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.one_short

/--
info: Cryptix.CertiAkita.V7.RecoverPort.short_prefix : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        Cryptix.CertiAkita.V7.PrefixChain.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds ≤
          Cryptix.CertiAkita.V7.WireHash.span sys
            (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds - 1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.short_prefix

/--
info: Cryptix.CertiAkita.V7.RecoverPort.short_values_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
          72 + (Cryptix.CertiAkita.V7.RecoverLayout.valueBytes f).size ≤
              Cryptix.CertiAkita.V7.WireHash.span sys
                (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds - 1) ↔
            f.values.size < Cryptix.CertiAkita.V7.RecoverLayout.countCap (Cryptix.CertiAkita.V7.Profile.capped sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.short_values_iff

/--
info: Cryptix.CertiAkita.V7.RecoverPort.dynamic_width : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        Cryptix.CertiAkita.V7.WireHash.width sys
            (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds) =
          225700953
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.dynamic_width

/--
info: Cryptix.CertiAkita.V7.RecoverPort.short_width : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        Cryptix.CertiAkita.V7.WireHash.width sys
              (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds - 1) +
            8 =
          Cryptix.CertiAkita.V7.WireHash.width sys
            (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.short_width

/--
info: Cryptix.CertiAkita.V7.RecoverPort.dynamic_port : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        Cryptix.CertiAkita.V7.WireHash.width sys
                (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds) +
              1 =
            225700954 ∧
          (Cryptix.CertiAkita.V7.WireHash.format sys
                  (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds)).keyWidth =
              225863287 ∧
            Cryptix.CertiAkita.Meter.logWidth
                  (Cryptix.CertiAkita.V7.WireHash.format sys
                      (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds)).keyWidth
                  Cryptix.CertiBlake2b.Digest64 =
                225863800 ∧
              Cryptix.CertiAkita.Meter.ioTicks
                    (Cryptix.CertiAkita.V7.WireHash.format sys
                        (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds)).keyWidth
                    Cryptix.CertiBlake2b.Digest64 =
                  451727599 ∧
                (Cryptix.CertiAkita.V7.WireHash.format sys
                          (Cryptix.CertiAkita.V7.Recovery.cap sys
                            Cryptix.CertiAkita.V7.Index.dynamicBounds)).result.width =
                    532483 ∧
                  Cryptix.CertiAkita.Meter.bits
                      (Cryptix.CertiAkita.V7.Port.OutputWord
                        (Cryptix.CertiAkita.V7.WireHash.width sys
                            (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds) +
                          1)) =
                    226600945
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.dynamic_port

/--
info: Cryptix.CertiAkita.V7.RecoverPort.dynamic_cost : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        ∀ (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
          (A :
            Cryptix.CertiAkita.V7.WireHash.Strategy sys
              (Cryptix.CertiAkita.V7.Recovery.cap sys Cryptix.CertiAkita.V7.Index.dynamicBounds)),
          Cryptix.CertiAkita.V7.Port.cost B A =
            { time := (Cryptix.CertiAkita.Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 69119440898,
              width := 2 * B.width + 23264178190, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverPort.dynamic_cost

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.sizes

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.dynamic_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.dynamic_cap

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.fits_iff

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.dynamic_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.dynamic_span

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.one_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.one_short

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.short_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.short_prefix

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.short_values_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.short_values_iff

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.dynamic_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.dynamic_width

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.short_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.short_width

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.dynamic_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.dynamic_port

/--
info: 'Cryptix.CertiAkita.V7.RecoverPort.dynamic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverPort.dynamic_cost
