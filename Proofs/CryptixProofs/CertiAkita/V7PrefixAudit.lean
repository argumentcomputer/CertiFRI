import CryptixProofs.CertiAkita.V7Prefix

/-!
# V7 bounded preamble audit

Lock the checks on raw lengths and policy, the preamble boundary,
and the decoded header hypotheses used by the Ix adapter.
-/

open Cryptix.CertiAkita.V7 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiAkita.V7.Prefix

/--
info: def Cryptix.CertiAkita.V7.Prefix.stop? : Profile.Key → BatchBounds → ByteArray → Option ℕ :=
fun sys bounds raw =>
  if (Cryptix.CertiAkita.V7Guard.count raw && decide (0 < bounds.shards)) = true then do
    let n ← word? raw 8
    if n = sys.circuits.size then do
        let logs ← word? raw (88 + n)
        if logs ≤ n then do
            let mid ← rowsEnd? raw bounds.claims bounds.len 0 (96 + n + logs)
            rowsEnd? raw bounds.messages bounds.len 8 mid
          else none
      else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Prefix.stop?

/--
info: def Cryptix.CertiAkita.V7.Prefix.read? : Profile.Key → BatchBounds → ByteArray → Option (Fields × ℕ) :=
fun sys bounds raw => do
  let stop ← stop? sys bounds raw
  if stop ≤ raw.size then do
      let v ← fields.run (raw.extract 0 stop)
      pure (v, stop)
    else none
-/
#guard_msgs (whitespace := lax) in
#print Prefix.read?

/--
info: def Cryptix.CertiAkita.V7.Prefix.policy : Profile.Key → BatchBounds → Fields → Bool :=
fun sys bounds v =>
  have pre := { headers := #[v.1], messages := v.2 };
  Admissible.preambleCoveredOk bounds pre && Admissible.rowBudgetOk (Profile.capped sys) bounds pre &&
    decide (Cryptix.CertiAkita.V7Degree.headerDegree sys v.1 ≤ (Profile.schedule sys).maximum)
-/
#guard_msgs (whitespace := lax) in
#print Prefix.policy

/--
info: def Cryptix.CertiAkita.V7.Prefix.check : Profile.Key → BatchBounds → ByteArray → Bool :=
fun sys bounds raw =>
  Cryptix.CertiAkita.V7Guard.eligible sys raw && Profile.prepared sys bounds &&
    Option.any (fun v => policy sys bounds v.1) (read? sys bounds raw)
-/
#guard_msgs (whitespace := lax) in
#print Prefix.check

/--
info: structure Cryptix.CertiAkita.V7.Prefix.Decoded (sys : Profile.Key) (raw : ByteArray) (v : Fields) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.Prefix.Decoded.count : Cryptix.CertiAkita.V7Guard.count raw = true
  Cryptix.CertiAkita.V7.Prefix.Decoded.width : v.1.active.size = sys.circuits.size
  Cryptix.CertiAkita.V7.Prefix.Decoded.logs : v.1.logDegrees.size ≤ v.1.active.size
  Cryptix.CertiAkita.V7.Prefix.Decoded.parsed : ∃ tail, fields raw.data.toList = some (v, tail)
constructor:
  Cryptix.CertiAkita.V7.Prefix.Decoded.mk {sys : Profile.Key} {raw : ByteArray} {v : Fields}
    (count : Cryptix.CertiAkita.V7Guard.count raw = true) (width : v.1.active.size = sys.circuits.size)
    (logs : v.1.logDegrees.size ≤ v.1.active.size) (parsed : ∃ tail, fields raw.data.toList = some (v, tail)) :
    Decoded sys raw v
-/
#guard_msgs (whitespace := lax) in
#print Decoded

/--
info: @read_fields : ∀ {bs tail : List UInt8} {v : Fields}, fields bs = some (v, tail) → WireOk v ∧ pack v ++ tail = bs
-/
#guard_msgs (whitespace := lax) in
#check @read_fields

/--
info: @read_packed : ∀ {v : Fields}, WireOk v → ∀ (tail : List UInt8), fields (pack v ++ tail) = some (v, tail)
-/
#guard_msgs (whitespace := lax) in
#check @read_packed

/--
info: @Decoded.stop_iff : ∀ {sys : Profile.Key} {raw : ByteArray} {v : Fields},
  Decoded sys raw v →
    ∀ (B : BatchBounds) {stop : ℕ},
      stop? sys B raw = some stop ↔
        Admissible.preambleCoveredOk B { headers := #[v.1], messages := v.2 } = true ∧ stop = (pack v).length
-/
#guard_msgs (whitespace := lax) in
#check @Decoded.stop_iff

/--
info: @Decoded.read_iff : ∀ {sys : Profile.Key} {raw : ByteArray} {v : Fields},
  Decoded sys raw v →
    ∀ (B : BatchBounds) {w : Fields} {n : ℕ},
      read? sys B raw = some (w, n) ↔
        Admissible.preambleCoveredOk B { headers := #[v.1], messages := v.2 } = true ∧ w = v ∧ n = (pack v).length
-/
#guard_msgs (whitespace := lax) in
#check @Decoded.read_iff

/--
info: @Decoded.policy_iff : ∀ {sys : Profile.Key} {raw : ByteArray} {v : Fields},
  Decoded sys raw v →
    ∀ (B : BatchBounds),
      check sys B raw = true ↔
        Cryptix.CertiAkita.V7Guard.eligible sys raw = true ∧ Profile.prepared sys B = true ∧ policy sys B v = true
-/
#guard_msgs (whitespace := lax) in
#check @Decoded.policy_iff

/--
info: 'Cryptix.CertiAkita.V7.Prefix.read_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_fields

/--
info: 'Cryptix.CertiAkita.V7.Prefix.read_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_packed

/--
info: 'Cryptix.CertiAkita.V7.Prefix.Decoded.stop_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Decoded.stop_iff

/--
info: 'Cryptix.CertiAkita.V7.Prefix.Decoded.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Decoded.read_iff

/--
info: 'Cryptix.CertiAkita.V7.Prefix.Decoded.policy_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Decoded.policy_iff
