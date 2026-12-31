import CryptixProofs.CertiAkita.V7LookupDrawSize

/-!
# Shared v7 lookup draw locks

The checks bind the two successful draws to the physical chained
states, the complete pinned message and the actual β. The no-abort
and nonempty-message premises are explicit.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.LookupDraw.streamAt : Physical.Hash →
  UInt64 → Cryptix.CertiFRI.P3.Digest64 → OpeningDraw.Stream :=
fun H r d i => Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (H (Physical.Key.squeeze r d (↑i).toUInt64))
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.streamAt

/--
info: structure Cryptix.CertiAkita.V7.LookupDraw.Phase (H : Physical.Hash) (s : Physical.State) (round : UInt64)
  (digest : Cryptix.CertiFRI.P3.Digest64) (pending : ByteArray) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.V7.LookupDraw.Phase.reached : Physical.Reachable H s
  Cryptix.CertiAkita.V7.LookupDraw.Phase.current : s.inner.round = round
  Cryptix.CertiAkita.V7.LookupDraw.Phase.state : s.inner.state = digest
  Cryptix.CertiAkita.V7.LookupDraw.Phase.message : s.inner.pending = pending
constructor:
  Cryptix.CertiAkita.V7.LookupDraw.Phase.mk {H : Physical.Hash} {s : Physical.State} {round : UInt64}
    {digest : Cryptix.CertiFRI.P3.Digest64} {pending : ByteArray} (reached : Physical.Reachable H s)
    (current : s.inner.round = round) (state : s.inner.state = digest) (message : s.inner.pending = pending) :
    LookupDraw.Phase H s round digest pending
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.Phase

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LookupDraw.shared : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt →
        Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.GoldilocksExt5 × Physical.State :=
fun H sys vk a => Cryptix.CertiAkita.V7Duplex.shared (Physical.challenger H) (Physical.start H sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.shared

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LookupDraw.betaInput : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.State :=
fun H sys vk a => Cryptix.CertiAkita.V7Duplex.lookupInput (Physical.challenger H) (Physical.start H sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.betaInput

/--
info: def Cryptix.CertiAkita.V7.LookupDraw.betaKey : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.Key :=
fun H sys vk a =>
  Physical.Key.absorb 2 (H (Physical.nextKey H sys vk a))
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned))
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.betaKey

/--
info: def Cryptix.CertiAkita.V7.LookupDraw.gammaKey : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.Key :=
fun H sys vk a =>
  Physical.Key.absorb 3 (H (LookupDraw.betaKey H sys vk a))
    (Physical.bytes [Cryptix.CertiFRI.Observation.ext (LookupDraw.shared H sys vk a).1])
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.gammaKey

/--
info: @[reducible] def Cryptix.CertiAkita.V7.LookupDraw.gammaInput : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.State :=
fun H sys vk a =>
  (Physical.challenger H).observe ((Physical.challenger H).sampleExt (LookupDraw.betaInput H sys vk a)).2
    (Cryptix.CertiFRI.Observation.ext (LookupDraw.shared H sys vk a).1)
-/
#guard_msgs (whitespace := lax) in
#print LookupDraw.gammaInput

/--
info: LookupDraw.stream_one : ∀ (H : Physical.Hash) (d : Cryptix.CertiFRI.P3.Digest64),
  LookupDraw.streamAt H 1 d = OpeningDraw.stream H d
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.stream_one

/--
info: LookupDraw.stream_window : ∀ (H : Physical.Hash) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64),
  Physical.gather 0 (OpeningDraw.short (LookupDraw.streamAt H r d)) = Physical.window H r d 0 0
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.stream_window

/--
info: @LookupDraw.bytes_nonempty : ∀ {os : List Physical.Obs}, os ≠ [] → (Physical.bytes os).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.bytes_nonempty

/--
info: @LookupDraw.live : ∀ {H : Physical.Hash} {s : Physical.State},
  ¬Physical.Aborted H → Physical.Reachable H s → s.ok = true
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.live

/--
info: @LookupDraw.Phase.absorb : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
  {m : ByteArray}, LookupDraw.Phase H s r d m → Physical.absorbKey s.inner = Physical.Key.absorb (r + 1) d m
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.absorb

/--
info: @LookupDraw.Phase.flush : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
  {m : ByteArray},
  LookupDraw.Phase H s r d m →
    m.size ≠ 0 →
      Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush s.inner) =
        have __src := s.inner;
        { absorbDomain := __src.absorbDomain, squeezeDomain := __src.squeezeDomain,
          state := H (Physical.Key.absorb (r + 1) d m), round := r + 1, pending := ByteArray.empty, squeezeCtr := 0,
          outWords := #[], outPos := 8 }
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.flush

/--
info: @LookupDraw.Phase.cursor : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
  {m : ByteArray},
  LookupDraw.Phase H s r d m →
    m.size ≠ 0 →
      Physical.Cursor H (r + 1) (H (Physical.Key.absorb (r + 1) d m)) 0 0
        (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush s.inner))
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.cursor

/--
info: @LookupDraw.Phase.tape : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
  {m : ByteArray},
  LookupDraw.Phase H s r d m →
    m.size ≠ 0 → Physical.input H 320 s.inner = Physical.window H (r + 1) (H (Physical.Key.absorb (r + 1) d m)) 0 0
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.tape

/--
info: @LookupDraw.Phase.after_reads : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64}
  {d : Cryptix.CertiFRI.P3.Digest64} {m : ByteArray},
  LookupDraw.Phase H s r d m →
    m.size ≠ 0 →
      Physical.Cursor H (r + 1) (H (Physical.Key.absorb (r + 1) d m)) 0
        (Physical.consumed H (Cryptix.CertiAkita.V7Sample.extension 64) s.inner)
        (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall s.inner)).1
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.after_reads

/--
info: @LookupDraw.Phase.read : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
  {m : ByteArray},
  LookupDraw.Phase H s r d m →
    m.size ≠ 0 →
      ¬Physical.Aborted H →
        OpeningDraw.read (LookupDraw.streamAt H (r + 1) (H (Physical.Key.absorb (r + 1) d m))) =
          some ((Physical.challenger H).sampleExt s).1.toModel
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.read

/--
info: @LookupDraw.Phase.sample : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
  {m : ByteArray},
  LookupDraw.Phase H s r d m →
    m.size ≠ 0 →
      ¬Physical.Aborted H →
        LookupDraw.Phase H ((Physical.challenger H).sampleExt s).2 (r + 1) (H (Physical.Key.absorb (r + 1) d m))
          ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.sample

/--
info: @LookupDraw.Phase.observeAll : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64}
  {d : Cryptix.CertiFRI.P3.Digest64} {m : ByteArray},
  LookupDraw.Phase H s r d m →
    ¬Physical.Aborted H →
      ∀ (os : List Physical.Obs),
        LookupDraw.Phase H ((Physical.challenger H).observeAll s os) r d (m ++ Physical.bytes os)
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.observeAll

/--
info: @LookupDraw.Phase.observe : ∀ {H : Physical.Hash} {s : Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64},
  LookupDraw.Phase H s r d ByteArray.empty →
    ¬Physical.Aborted H →
      ∀ (os : List Physical.Obs), LookupDraw.Phase H ((Physical.challenger H).observeAll s os) r d (Physical.bytes os)
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.Phase.observe

/--
info: LookupDraw.first_phase : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  LookupDraw.Phase H (Physical.firstInput H sys vk a) 0
    (H (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri))) (Physical.firstPending sys vk a)
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.first_phase

/--
info: LookupDraw.after_z : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    LookupDraw.Phase H (Cryptix.CertiAkita.V7Duplex.zDraw (Physical.challenger H) (Physical.start H sys vk) sys a).2 1
      (H (Physical.nextKey H sys vk a)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.after_z

/--
info: LookupDraw.beta_phase : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    LookupDraw.Phase H (LookupDraw.betaInput H sys vk a) 1 (H (Physical.nextKey H sys vk a))
      (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned))
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.beta_phase

/--
info: LookupDraw.beta_key : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H → Physical.absorbKey (LookupDraw.betaInput H sys vk a).inner = LookupDraw.betaKey H sys vk a
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.beta_key

/--
info: LookupDraw.beta : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      OpeningDraw.read (LookupDraw.streamAt H 2 (H (LookupDraw.betaKey H sys vk a))) =
        some (LookupDraw.shared H sys vk a).1.toModel
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.beta

/--
info: LookupDraw.after_beta : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      LookupDraw.Phase H ((Physical.challenger H).sampleExt (LookupDraw.betaInput H sys vk a)).2 2
        (H (LookupDraw.betaKey H sys vk a)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.after_beta

/--
info: LookupDraw.gamma_phase : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      LookupDraw.Phase H (LookupDraw.gammaInput H sys vk a) 2 (H (LookupDraw.betaKey H sys vk a))
        (Physical.bytes [Cryptix.CertiFRI.Observation.ext (LookupDraw.shared H sys vk a).1])
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.gamma_phase

/--
info: LookupDraw.gamma_key : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      Physical.absorbKey (LookupDraw.gammaInput H sys vk a).inner = LookupDraw.gammaKey H sys vk a
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.gamma_key

/--
info: LookupDraw.gamma : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      OpeningDraw.read (LookupDraw.streamAt H 3 (H (LookupDraw.gammaKey H sys vk a))) =
        some (LookupDraw.shared H sys vk a).2.1.toModel
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.gamma

/--
info: LookupDraw.after_gamma : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      LookupDraw.Phase H ((Physical.challenger H).sampleExt (LookupDraw.gammaInput H sys vk a)).2 3
        (H (LookupDraw.gammaKey H sys vk a)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.after_gamma

/--
info: LookupDraw.shared_phase : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      LookupDraw.Phase H (LookupDraw.shared H sys vk a).2.2 3 (H (LookupDraw.gammaKey H sys vk a))
        (Physical.bytes [Cryptix.CertiFRI.Observation.ext (LookupDraw.shared H sys vk a).2.1])
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.shared_phase

/--
info: LookupDraw.lookup : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    Cryptix.CertiFRI.Stark.pinnedMessage a.pinned ≠ [] →
      OpeningDraw.read (LookupDraw.streamAt H 2 (H (LookupDraw.betaKey H sys vk a))) =
          some (LookupDraw.shared H sys vk a).1.toModel ∧
        OpeningDraw.read (LookupDraw.streamAt H 3 (H (LookupDraw.gammaKey H sys vk a))) =
          some (LookupDraw.shared H sys vk a).2.1.toModel
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.lookup

/--
info: LookupDraw.ext_size : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Physical.bytes [Cryptix.CertiFRI.Observation.ext x]).size = 40
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.ext_size

/--
info: LookupDraw.gamma_size : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt), (Physical.payload (LookupDraw.gammaKey H sys vk a)).size = 112
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.gamma_size

/--
info: LookupDraw.beta_size : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  (Physical.payload (LookupDraw.betaKey H sys vk a)).size =
    72 + (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.beta_size

/--
info: LookupDraw.lookup_size : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Aborted H →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      OpeningDraw.read (LookupDraw.streamAt H 2 (H (LookupDraw.betaKey H sys vk a))) =
          some (LookupDraw.shared H sys vk a).1.toModel ∧
        OpeningDraw.read (LookupDraw.streamAt H 3 (H (LookupDraw.gammaKey H sys vk a))) =
          some (LookupDraw.shared H sys vk a).2.1.toModel
-/
#guard_msgs (whitespace := lax) in
#check @LookupDraw.lookup_size

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.stream_one' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.stream_one

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.stream_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.stream_window

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.bytes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.bytes_nonempty

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.live

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.absorb

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.flush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.flush

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.cursor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.cursor

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.tape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.tape

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.after_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.after_reads

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.read

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.sample

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.observeAll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.observeAll

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.Phase.observe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.Phase.observe

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.first_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.first_phase

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.after_z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.after_z

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.beta_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.beta_phase

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.beta_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.beta_key

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.beta

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.after_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.after_beta

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.gamma_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.gamma_phase

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.gamma_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.gamma_key

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.gamma

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.after_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.after_gamma

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.shared_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.shared_phase

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.lookup

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.ext_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.ext_size

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.gamma_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.gamma_size

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.beta_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.beta_size

/--
info: 'Cryptix.CertiAkita.V7.LookupDraw.lookup_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LookupDraw.lookup_size
