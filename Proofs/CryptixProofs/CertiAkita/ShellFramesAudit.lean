import CryptixProofs.CertiAkita.ShellPathClient

/-!
# Locks for length, level order, canonical scope and framing
-/

open Cryptix.CertiAkita.Shallow.ShellFrames

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.Shallow.ShellFrames.width : ℕ → ℕ :=
fun cap => cap.log2 / 8 + 1
-/
#guard_msgs (whitespace := lax) in
#print width

/--
info: def Cryptix.CertiAkita.Shallow.ShellFrames.lengthBytes : ℕ → ℕ → ByteArray :=
fun cap n => { data := (Cryptix.CertiBlake2b.encodeLittleEndian (width cap) n).toArray }
-/
#guard_msgs (whitespace := lax) in
#print lengthBytes

/--
info: def Cryptix.CertiAkita.Shallow.ShellFrames.frame : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) → Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → ByteArray :=
fun p cap m =>
  lengthBytes cap m.2.2.bytes.size ++
    Cryptix.CertiAkita.Shallow.ShellMessage.parentInput p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) m 0
-/
#guard_msgs (whitespace := lax) in
#print frame

/--
info: def Cryptix.CertiAkita.Shallow.ShellFrames.encode : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) → List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap) → ByteArray :=
fun p cap x => List.brecOn x (encode._f p cap)
-/
#guard_msgs (whitespace := lax) in
#print encode

/--
info: def Cryptix.CertiAkita.Shallow.ShellFrames.bound : Cryptix.CertiAkita.Shallow.Plan → ℕ → ℕ :=
fun p cap => p.levels.length * (width cap + 384 + cap)
-/
#guard_msgs (whitespace := lax) in
#print bound

/--
info: def Cryptix.CertiAkita.Shallow.ShellFrames.read? : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      ByteArray → Option (List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)) :=
fun p cap st bs =>
  if bs.size ≤ bound p cap then
    Cryptix.CertiAkita.Shallow.ShellFrames.readLevels?✝ p cap st (List.finRange p.levels.length) bs
  else none
-/
#guard_msgs (whitespace := lax) in
#print read?

/--
info: fits : ∀ (cap : ℕ), cap < 256 ^ width cap
-/
#guard_msgs (whitespace := lax) in
#check @fits

/--
info: length_size : ∀ (cap n : ℕ), (lengthBytes cap n).size = width cap
-/
#guard_msgs (whitespace := lax) in
#check @length_size

/--
info: parent_size : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap),
  (Cryptix.CertiAkita.Shallow.ShellMessage.parentInput p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) m
        0).size =
    384 + m.2.2.bytes.size
-/
#guard_msgs (whitespace := lax) in
#check @parent_size

/--
info: frame_size : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap), (frame p cap m).size = width cap + 384 + m.2.2.bytes.size
-/
#guard_msgs (whitespace := lax) in
#check @frame_size

/--
info: encode_bound : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)),
  (encode p cap ms).size ≤ ms.length * (width cap + 384 + cap)
-/
#guard_msgs (whitespace := lax) in
#check @encode_bound

/--
info: read_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (bs : ByteArray) (ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)),
  read? p cap st bs = some ms ↔
    List.map Prod.fst ms = List.finRange p.levels.length ∧ (∀ m ∈ ms, m.2.1 = st) ∧ encode p cap ms = bs
-/
#guard_msgs (whitespace := lax) in
#check @read_iff

/--
info: read_encode : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)),
  List.map Prod.fst ms = List.finRange p.levels.length →
    (∀ m ∈ ms, m.2.1 = st) → read? p cap st (encode p cap ms) = some ms
-/
#guard_msgs (whitespace := lax) in
#check @read_encode

/--
info: oversized : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  {bs : ByteArray}, bound p cap < bs.size → read? p cap st bs = none
-/
#guard_msgs (whitespace := lax) in
#check @oversized

/--
info: encode_read : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) {bs : ByteArray}
  {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)},
  read? p cap st bs = some ms → encode p cap ms = bs
-/
#guard_msgs (whitespace := lax) in
#check @encode_read

/--
info: count : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  {bs : ByteArray} {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)},
  read? p cap st bs = some ms → ms.length = p.levels.length
-/
#guard_msgs (whitespace := lax) in
#check @count

/--
info: distinct : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  {bs : ByteArray} {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)},
  read? p cap st bs = some ms → (List.map Prod.fst ms).Nodup
-/
#guard_msgs (whitespace := lax) in
#check @distinct

/--
info: authorized : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) {bs : ByteArray}
  {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)},
  read? p cap st bs = some ms → ∀ m ∈ ms, m.2.1 = st
-/
#guard_msgs (whitespace := lax) in
#check @authorized

/--
info: no_trailing : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) {bs : ByteArray}
  {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)},
  read? p cap st bs = some ms → ∀ (extra : ByteArray), extra ≠ ByteArray.empty → read? p cap st (bs ++ extra) = none
-/
#guard_msgs (whitespace := lax) in
#check @no_trailing

/--
info: no_truncation : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) {bs : ByteArray}
  {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)} {extra : ByteArray},
  extra ≠ ByteArray.empty → read? p cap st (bs ++ extra) = some ms → read? p cap st bs = none
-/
#guard_msgs (whitespace := lax) in
#check @no_truncation

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fits

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.length_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_size

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.parent_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parent_size

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.frame_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frame_size

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.encode_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms encode_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.read_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_encode

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.oversized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oversized

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.encode_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms encode_read

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms count

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distinct

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.authorized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms authorized

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.no_trailing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_trailing

/--
info: 'Cryptix.CertiAkita.Shallow.ShellFrames.no_truncation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_truncation
