import Cryptix.CertiAkita.ParamCert
import CryptixProofs.CertiAkita.PairedClaim
import CryptixProofs.CertiAkita.ShellProfile

/-!
# Compact AFQ2 certificate links to the tagged verifier

The query count bounds the actual verifier program. The consistency
reduction retains its entire matrix discrepancy term. An independent
single-slot rate applies to the larger shallow profiles only.
-/

noncomputable section
namespace Cryptix.CertiAkita.ParamCert

open Fp128 OuterAir Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle
open scoped Classical

theorem tagged_meter (Q : ℕ) :
    Paired.Pinned.target Q = ((count Q : ℝ) / 2^128)^2 ∧
    Paired.count Q = jointCount Q := ⟨rfl,rfl⟩

theorem replay (b : ByteArray) :
    (Paired.Pinned.program b).QueryBound verifierQueries ∧
    (Paired.Pinned.program b).run Paired.Pinned.concrete = Paired.Pinned.verify b :=
  ⟨Paired.Pinned.program_cost b,Paired.Pinned.executable b⟩

theorem compact_size {c : Certificate} (h : check c = true)
    (o : Paired.Proof) (width : o.pre.size = c.wire.airBytes)
    (compact : FirstFold.compact o.first.partials = true) :
    (Paired.encode o).size = 77759 +
      (QuadraticResponse.active o.first.z + QuadraticResponse.active o.second)
        * QuadraticResponse.columnSize ∧
    ((Paired.encode o).size < c.wire.exclusiveCap ↔
      QuadraticResponse.active o.first.z + QuadraticResponse.active o.second ≤ 18) := by
  obtain rfl := (check_iff c).mp h
  have sz := Paired.size o width
  have cap := Paired.size_iff o width
  rw [compact] at sz
  rw [compact,ite_eq_left rfl] at cap
  exact ⟨sz,cap⟩

/-- A fixed ticket, including the separating-block condition in `hit`.
The exponent adds the two 128-bit samples and the dedicated work field. -/
theorem ticket_rate (g : Grid) (t : Paired.Ticket) :
    FractionLE (Paired.hit g t)
      (1 / (2:ℝ)^(reference.folding.responses*sparse.bits + reference.transcript.foldWork)) :=
  Paired.hit_rate g t

theorem shell_rate (p : UnitShell.Profile) (v : Vector F p.d) :
    FractionLE (fun d : Digest64 => UnitShell.draw p d = v)
      (1 / (2:ℝ)^(shell p).bits) :=
  UnitShell.draw_rate_bits p v

theorem residual {c : Certificate} {Q : ℕ} {s : Setup}
    (pin : pin? c Q = some s) {W : Type} [Fintype W] (packet : W → ByteArray)
    (A : Qrom.Prover Paired.Pinned.Domain Digest64 W) :
    Qrom.probability A Qrom.xor Q (Paired.Pinned.bad packet s) ≤
      Qrom.probability A Qrom.xor Q (Paired.Pinned.binding packet s) + 21/2^136 :=
  Paired.Pinned.standard_at_64 packet A Q ((pin_iff ..).mp pin).2.2
    ((pin_iff ..).mp pin).2.1

end Cryptix.CertiAkita.ParamCert

-- Checked declarations

/--
info: def Cryptix.CertiAkita.ParamCert.geometry : Cryptix.CertiAkita.ParamCert.Shape :=
{ modulus := Cryptix.CertiAkita.Fp128.q, extension := 2, nonresidue := 7, airVariables := 9, pcsVariables := 14,
  commitment :=
    List.map Cryptix.CertiAkita.ParamCert.matrix
      [Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a, Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b,
        Cryptix.CertiAkita.Fp128.CommitBinding.Stage.first, Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last],
  dLimb :=
    [Cryptix.CertiAkita.ParamCert.matrix Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b,
      { columns := 256, dimension := 32, radius := 1 },
      Cryptix.CertiAkita.ParamCert.matrix Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last],
  setupScalars := 65536 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.geometry

/--
info: def Cryptix.CertiAkita.ParamCert.paired : Cryptix.CertiAkita.ParamCert.Folding :=
{ nonterminal := [{ dimension := 64, units := 31, doubles := 10, bits := 128 }], terminal := none, responses := 2,
  blocks := 8, maxAbs := Cryptix.CertiAkita.Fp128.QuadraticResponse.cap }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.paired

/--
info: def Cryptix.CertiAkita.ParamCert.transcript : Cryptix.CertiAkita.ParamCert.Transcript :=
{ airWork := 12, extraWork := 3, foldWork := 18, workLane := 16, airQueries := Cryptix.CertiAkita.OuterAir.queries 9,
  foldQueries := 17, ceiling := 2 ^ 64,
  domains :=
    [Cryptix.CertiAkita.OuterGkr.V2.personal, Cryptix.CertiAkita.OuterAir.personal,
      Cryptix.CertiAkita.OuterAir.Work.freshPersonal, Cryptix.CertiAkita.OuterAir.commitDomain,
      Cryptix.CertiAkita.OuterAir.Paired.personal] }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.transcript

/--
info: def Cryptix.CertiAkita.ParamCert.wire : Cryptix.CertiAkita.ParamCert.Wire :=
{ magic := Cryptix.CertiAkita.OuterAir.Paired.header, nonceBytes := 4,
  airBytes := Cryptix.CertiAkita.OuterAir.byteSize 9, lengthBytes := 2, compact := true, exclusiveCap := 100000 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.wire

/--
info: def Cryptix.CertiAkita.ParamCert.publicInput : Cryptix.CertiAkita.ParamCert.Public :=
{ seed := Cryptix.CertiAkita.Fp128.seed, commitment := Cryptix.CertiAkita.OuterAir.Example.commitment,
  anchor := Cryptix.CertiAkita.OuterAir.Example.context.anchor,
  alpha := Cryptix.CertiAkita.OuterAir.Example.context.alpha, beta := Cryptix.CertiAkita.OuterAir.Example.context.beta,
  bus := Cryptix.CertiAkita.OuterAir.Example.context.publicEntries }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.publicInput

/--
info: def Cryptix.CertiAkita.ParamCert.reference : Cryptix.CertiAkita.ParamCert.Certificate :=
{ shape := Cryptix.CertiAkita.ParamCert.geometry, folding := Cryptix.CertiAkita.ParamCert.paired,
  transcript := Cryptix.CertiAkita.ParamCert.transcript, wire := Cryptix.CertiAkita.ParamCert.wire,
  publicInput := Cryptix.CertiAkita.ParamCert.publicInput }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.reference

/--
info: def Cryptix.CertiAkita.ParamCert.coherent : Cryptix.CertiAkita.ParamCert.Certificate → Bool :=
fun c =>
  c.shape.fits &&
    decide
      (c.shape.pcsVariables = c.shape.airVariables + 5 ∧
        c.transcript.airQueries = Cryptix.CertiAkita.OuterAir.queries c.shape.airVariables ∧
          c.wire.airBytes = Cryptix.CertiAkita.OuterAir.byteSize c.shape.airVariables ∧
            c.transcript.workLane = c.folding.blocks * c.folding.responses ∧
              c.transcript.foldQueries = c.transcript.workLane + 1 ∧
                c.publicInput.seed.size = 32 ∧ c.transcript.domains.Nodup)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.coherent

/--
info: def Cryptix.CertiAkita.ParamCert.check : Cryptix.CertiAkita.ParamCert.Certificate → Bool :=
fun c => decide (c = Cryptix.CertiAkita.ParamCert.reference) && Cryptix.CertiAkita.ParamCert.coherent c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.check

/--
info: def Cryptix.CertiAkita.ParamCert.verifierQueries : ℕ :=
Cryptix.CertiAkita.ParamCert.reference.transcript.airQueries +
  Cryptix.CertiAkita.ParamCert.reference.transcript.foldQueries
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.verifierQueries

/--
info: def Cryptix.CertiAkita.ParamCert.count : ℕ → ℕ :=
fun Q => Q + (Cryptix.CertiAkita.ParamCert.verifierQueries + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.count

/--
info: def Cryptix.CertiAkita.ParamCert.jointCount : ℕ → ℕ :=
fun Q => 2 * Q + (Cryptix.CertiAkita.ParamCert.verifierQueries + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.jointCount

/--
info: def Cryptix.CertiAkita.ParamCert.limit : ℕ :=
Cryptix.CertiAkita.ParamCert.reference.transcript.ceiling - (Cryptix.CertiAkita.ParamCert.verifierQueries + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.limit

/--
info: def Cryptix.CertiAkita.ParamCert.metered : Cryptix.CertiAkita.ParamCert.Certificate → ℕ → Bool :=
fun c Q =>
  Cryptix.CertiAkita.ParamCert.check c &&
    decide (Cryptix.CertiAkita.ParamCert.count Q ≤ Cryptix.CertiAkita.ParamCert.reference.transcript.ceiling)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.metered

/--
info: def Cryptix.CertiAkita.ParamCert.pin? : Cryptix.CertiAkita.ParamCert.Certificate →
  ℕ → Option Cryptix.CertiAkita.ParamCert.Setup :=
fun c Q => if Cryptix.CertiAkita.ParamCert.metered c Q = true then Cryptix.CertiAkita.OuterAir.Example.pin? else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.pin?

/--
info: def Cryptix.CertiAkita.ParamCert.pinned : Cryptix.CertiAkita.ParamCert.Certificate → ℕ → Bool :=
fun c Q => (Cryptix.CertiAkita.ParamCert.pin? c Q).isSome
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.pinned

/--
info: def Cryptix.CertiAkita.ParamCert.Draw.capacity : Cryptix.CertiAkita.ParamCert.Draw → ℕ :=
fun d =>
  2 ^ (d.units + d.doubles) *
    (Cryptix.CertiAkita.Fp128.Sparse.choose d.dimension d.units *
      Cryptix.CertiAkita.Fp128.Sparse.choose (d.dimension - d.units) d.doubles)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.Draw.capacity

/--
info: def Cryptix.CertiAkita.ParamCert.slots : Cryptix.CertiAkita.ParamCert.Certificate →
  List Cryptix.CertiAkita.ParamCert.Draw :=
fun c => c.folding.nonterminal ++ c.folding.terminal.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.slots

/--
info: def Cryptix.CertiAkita.ParamCert.matchesPlan : Cryptix.CertiAkita.ParamCert.Certificate →
  Cryptix.CertiAkita.Shallow.Plan → Bool :=
fun c p =>
  decide
    (c.shape.modulus = Cryptix.CertiAkita.Fp128.q ∧
      c.shape.extension = 2 ∧
        c.shape.nonresidue = 7 ∧
          c.folding.nonterminal.length = p.depth ∧
            c.folding.terminal.isSome = true ∧
              Cryptix.CertiAkita.ParamCert.slots c = List.map Cryptix.CertiAkita.ParamCert.shell p.levels ∧
                Cryptix.CertiAkita.Shallow.personal ∈ c.transcript.domains ∧ c.wire.exclusiveCap ≤ 100000)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.matchesPlan

/--
info: def Cryptix.CertiAkita.ParamCert.Accepted : Cryptix.CertiAkita.ParamCert.Certificate →
  Cryptix.CertiAkita.ParamCert.Setup → ByteArray → Prop :=
fun c s b =>
  b.size < c.wire.exclusiveCap ∧
    b.extract 0 4 = c.wire.magic ∧
      ∃ o r p,
        Cryptix.CertiAkita.OuterAir.Paired.Fits o ∧
          Cryptix.CertiAkita.OuterAir.Paired.encode o = b ∧
            Cryptix.CertiAkita.OuterAir.FirstFold.compact o.first.partials = c.wire.compact ∧
              o.pre.size = c.wire.airBytes ∧
                (↑o.nonce).size = c.wire.nonceBytes ∧
                  (Cryptix.CertiAkita.OuterAir.Paired.lengthCode
                          (Cryptix.CertiAkita.Fp128.QuadraticResponse.sparseEncode o.second).size).size =
                      c.wire.lengthBytes ∧
                    Cryptix.CertiAkita.OuterAir.Work.request? c.shape.airVariables c.publicInput.context
                          c.publicInput.commitment o.pre =
                        some r ∧
                      r.point = p.coords ∧
                        Cryptix.CertiAkita.OuterAir.Paired.checkAt Cryptix.CertiAkita.OuterAir.Paired.blake s
                            c.publicInput.commitment r p o =
                          true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ParamCert.Accepted

/--
info: Cryptix.CertiAkita.ParamCert.check_iff : ∀ (c : Cryptix.CertiAkita.ParamCert.Certificate),
  Cryptix.CertiAkita.ParamCert.check c = true ↔ c = Cryptix.CertiAkita.ParamCert.reference
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.check_iff

/--
info: Cryptix.CertiAkita.ParamCert.ceiling_iff : ∀ (Q : ℕ),
  Cryptix.CertiAkita.ParamCert.count Q ≤ 2 ^ 64 ↔ Q ≤ Cryptix.CertiAkita.ParamCert.limit
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.ceiling_iff

/--
info: Cryptix.CertiAkita.ParamCert.boundary : Cryptix.CertiAkita.ParamCert.metered Cryptix.CertiAkita.ParamCert.reference
      Cryptix.CertiAkita.ParamCert.limit =
    true ∧
  Cryptix.CertiAkita.ParamCert.metered Cryptix.CertiAkita.ParamCert.reference (Cryptix.CertiAkita.ParamCert.limit + 1) =
    false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.boundary

/--
info: Cryptix.CertiAkita.ParamCert.metered_iff : ∀ (c : Cryptix.CertiAkita.ParamCert.Certificate) (Q : ℕ),
  Cryptix.CertiAkita.ParamCert.metered c Q = true ↔
    c = Cryptix.CertiAkita.ParamCert.reference ∧ Cryptix.CertiAkita.ParamCert.count Q ≤ 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.metered_iff

/--
info: Cryptix.CertiAkita.ParamCert.pin_iff : ∀ (c : Cryptix.CertiAkita.ParamCert.Certificate) (Q : ℕ)
  (s : Cryptix.CertiAkita.ParamCert.Setup),
  Cryptix.CertiAkita.ParamCert.pin? c Q = some s ↔
    c = Cryptix.CertiAkita.ParamCert.reference ∧
      Cryptix.CertiAkita.ParamCert.count Q ≤ 2 ^ 64 ∧ Cryptix.CertiAkita.OuterAir.Example.pin? = some s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.pin_iff

/--
info: Cryptix.CertiAkita.ParamCert.pinned_iff : ∀ (c : Cryptix.CertiAkita.ParamCert.Certificate) (Q : ℕ),
  Cryptix.CertiAkita.ParamCert.pinned c Q = true ↔
    c = Cryptix.CertiAkita.ParamCert.reference ∧
      Cryptix.CertiAkita.ParamCert.count Q ≤ 2 ^ 64 ∧
        ∃ s,
          Cryptix.CertiAkita.Fp128.setup? c.publicInput.seed = some s ∧
            Cryptix.CertiAkita.Fp128.commit s
                (Cryptix.CertiAkita.OuterAir.grid Cryptix.CertiAkita.OuterAir.Example.rows) =
              c.publicInput.commitment
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.pinned_iff

/--
info: @Cryptix.CertiAkita.ParamCert.setup_unique : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate} {Q : ℕ}
  {s s' : Cryptix.CertiAkita.ParamCert.Setup},
  Cryptix.CertiAkita.ParamCert.pin? c Q = some s →
    Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s' → s = s'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.setup_unique

/--
info: Cryptix.CertiAkita.ParamCert.reference_draw : Cryptix.CertiAkita.ParamCert.reference.folding.nonterminal =
    [Cryptix.CertiAkita.ParamCert.sparse] ∧
  Cryptix.CertiAkita.ParamCert.reference.folding.terminal = none ∧ Cryptix.CertiAkita.ParamCert.sparse.Tight
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.reference_draw

/--
info: Cryptix.CertiAkita.ParamCert.profile_table : List.map Cryptix.CertiAkita.ParamCert.shell
    [Cryptix.CertiAkita.Fp128.UnitShell.Profile.d256, Cryptix.CertiAkita.Fp128.UnitShell.Profile.d512,
      Cryptix.CertiAkita.Fp128.UnitShell.Profile.d1024, Cryptix.CertiAkita.Fp128.UnitShell.Profile.d2048] =
  [{ dimension := 256, units := 64, doubles := 0, bits := 267 },
    { dimension := 512, units := 46, doubles := 0, bits := 265 },
    { dimension := 1024, units := 38, doubles := 0, bits := 268 },
    { dimension := 2048, units := 32, doubles := 0, bits := 265 }]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.profile_table

/--
info: Cryptix.CertiAkita.ParamCert.sparse_short : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile),
  Cryptix.CertiAkita.ParamCert.sparse.dimension < (Cryptix.CertiAkita.ParamCert.shell p).dimension ∧
    Cryptix.CertiAkita.ParamCert.sparse.capacity < 2 ^ (Cryptix.CertiAkita.ParamCert.shell p).bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.sparse_short

/--
info: Cryptix.CertiAkita.ParamCert.matches_iff : ∀ (c : Cryptix.CertiAkita.ParamCert.Certificate)
  (p : Cryptix.CertiAkita.Shallow.Plan),
  Cryptix.CertiAkita.ParamCert.matchesPlan c p = true ↔
    c.shape.modulus = Cryptix.CertiAkita.Fp128.q ∧
      c.shape.extension = 2 ∧
        c.shape.nonresidue = 7 ∧
          c.folding.nonterminal.length = p.depth ∧
            c.folding.terminal.isSome = true ∧
              Cryptix.CertiAkita.ParamCert.slots c = List.map Cryptix.CertiAkita.ParamCert.shell p.levels ∧
                Cryptix.CertiAkita.Shallow.personal ∈ c.transcript.domains ∧ c.wire.exclusiveCap ≤ 100000
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.matches_iff

/--
info: @Cryptix.CertiAkita.ParamCert.matched_slots : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate}
  {p : Cryptix.CertiAkita.Shallow.Plan},
  Cryptix.CertiAkita.ParamCert.matchesPlan c p = true →
    (c.folding.nonterminal.length = 1 ∨ c.folding.nonterminal.length = 2) ∧
      ∀ d ∈ Cryptix.CertiAkita.ParamCert.slots c,
        d.Tight ∧ 256 ≤ d.dimension ∧ 265 ≤ d.bits ∧ d.bits ≤ 512 ∧ d.doubles = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.matched_slots

/--
info: Cryptix.CertiAkita.ParamCert.reference_not_plan : ∀ (p : Cryptix.CertiAkita.Shallow.Plan),
  Cryptix.CertiAkita.ParamCert.matchesPlan Cryptix.CertiAkita.ParamCert.reference p = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.reference_not_plan

/--
info: Cryptix.CertiAkita.ParamCert.framed_draw : ∀ (p : Cryptix.CertiAkita.Shallow.Plan)
  (k : Cryptix.CertiAkita.Shallow.Key p),
  have d := Cryptix.CertiAkita.ParamCert.shell (Cryptix.CertiAkita.Shallow.profile p k);
  d.Tight ∧
    Cryptix.CertiAkita.Fp128.UnitShell.Valid d.units (Cryptix.CertiAkita.Shallow.challenge p k) ∧
      Cryptix.CertiAkita.Fp128.UnitShell.encode d.units (Cryptix.CertiAkita.Shallow.challenge p k) =
        ↑(Cryptix.CertiAkita.Fp128.UnitShell.slot (Cryptix.CertiAkita.Shallow.profile p k)
            (Cryptix.CertiAkita.Shallow.blake p k))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.framed_draw

/--
info: Cryptix.CertiAkita.ParamCert.dimensions : Cryptix.CertiAkita.ParamCert.reference.shape.commitment =
    [{ columns := 52, dimension := 512, radius := 512 }, { columns := 344, dimension := 64, radius := 4 },
      { columns := 2048, dimension := 32, radius := 1 }, { columns := 256, dimension := 16, radius := 1 }] ∧
  Cryptix.CertiAkita.ParamCert.reference.shape.dLimb =
      [{ columns := 344, dimension := 64, radius := 4 }, { columns := 256, dimension := 32, radius := 1 },
        { columns := 256, dimension := 16, radius := 1 }] ∧
    Cryptix.CertiAkita.ParamCert.reference.shape.setupScalars = 65536 ∧
      Cryptix.CertiAkita.ParamCert.reference.shape.fits = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.dimensions

/--
info: Cryptix.CertiAkita.ParamCert.setup_seed : Cryptix.CertiAkita.ParamCert.reference.publicInput.seed =
    Cryptix.CertiAkita.Fp128.le 32 16045690984503098046 ∧
  Cryptix.CertiAkita.ParamCert.reference.publicInput.seed.size = 32 ∧
    Cryptix.CertiAkita.ParamCert.reference.publicInput.commitment = Cryptix.CertiAkita.OuterAir.Example.commitment ∧
      Cryptix.CertiAkita.ParamCert.reference.publicInput.context = Cryptix.CertiAkita.OuterAir.Example.context
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.setup_seed

/--
info: Cryptix.CertiAkita.ParamCert.commitment : ∀
  (s : Vector Cryptix.CertiAkita.Fp128.F Cryptix.CertiAkita.ParamCert.reference.shape.setupScalars)
  (g : Cryptix.CertiAkita.Fp128.CommitBinding.Grid),
  Cryptix.CertiAkita.Fp128.commit s g =
    Cryptix.CertiAkita.Fp128.CommitBinding.last s
      (Cryptix.CertiAkita.Fp128.CommitBinding.first s
        (Cryptix.CertiAkita.Fp128.CommitBinding.stack s (Cryptix.CertiAkita.Fp128.CommitBinding.blocks s g)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.commitment

/--
info: Cryptix.CertiAkita.ParamCert.limb : ∀
  (s : Vector Cryptix.CertiAkita.Fp128.F Cryptix.CertiAkita.ParamCert.reference.shape.setupScalars)
  (x : Cryptix.CertiAkita.Fp128.QuadraticRoot.LimbDigits),
  Cryptix.CertiAkita.Fp128.QuadraticRoot.limb s x =
    have raw := Cryptix.CertiAkita.Fp128.image s x ⋯;
    have first := Cryptix.CertiAkita.Fp128.compress s raw ⋯ ⋯ ⋯;
    Cryptix.CertiAkita.Fp128.compress s first ⋯ ⋯ ⋯
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.limb

/--
info: Cryptix.CertiAkita.ParamCert.quadratic : Cryptix.CertiAkita.ParamCert.reference.shape.modulus =
    340282366920938463463374607429987500001 ∧
  Cryptix.CertiAkita.ParamCert.reference.shape.extension = 2 ∧
    Cryptix.CertiAkita.Fp128.Ext.u * Cryptix.CertiAkita.Fp128.Ext.u =
      Cryptix.CertiAkita.Fp128.Ext.embed
        (Fin.ofNat Cryptix.CertiAkita.Fp128.q Cryptix.CertiAkita.ParamCert.reference.shape.nonresidue)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.quadratic

/--
info: Cryptix.CertiAkita.ParamCert.exact_work : Cryptix.CertiAkita.ParamCert.reference.transcript.airWork = 12 ∧
  Cryptix.CertiAkita.ParamCert.reference.transcript.extraWork = 3 ∧
    Cryptix.CertiAkita.ParamCert.reference.transcript.foldWork = 18 ∧
      Cryptix.CertiAkita.ParamCert.reference.transcript.workLane = 16 ∧
        Cryptix.CertiAkita.ParamCert.reference.folding.responses = 2 ∧
          Cryptix.CertiAkita.ParamCert.reference.folding.blocks = 8 ∧
            Cryptix.CertiAkita.ParamCert.reference.folding.maxAbs =
              8 * (Cryptix.CertiAkita.ParamCert.sparse.units + 2 * Cryptix.CertiAkita.ParamCert.sparse.doubles) *
                Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a.radius
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.exact_work

/--
info: Cryptix.CertiAkita.ParamCert.fold_work : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.OuterAir.Paired.work d = true ↔
    ↑(Cryptix.CertiAkita.Qrom.unpack d).2.2.2 < 2 ^ (128 - Cryptix.CertiAkita.ParamCert.reference.transcript.foldWork)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.fold_work

/--
info: Cryptix.CertiAkita.ParamCert.strict_work : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.OuterAir.Work.passes d = true ↔
    ↑(Cryptix.CertiAkita.Qrom.unpack d).2.2.2 < 2 ^ (128 - Cryptix.CertiAkita.ParamCert.reference.transcript.extraWork)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.strict_work

/--
info: Cryptix.CertiAkita.ParamCert.air_work : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  (Cryptix.CertiAkita.OuterRound.draw? d).isSome = true ↔
    ↑(Cryptix.CertiAkita.Qrom.unpack d).2.2.1 < 2 ^ (128 - Cryptix.CertiAkita.ParamCert.reference.transcript.airWork) ∧
      ↑(Cryptix.CertiAkita.Qrom.unpack d).1 < Cryptix.CertiAkita.ParamCert.reference.shape.modulus ∧
        ↑(Cryptix.CertiAkita.Qrom.unpack d).2.1 < Cryptix.CertiAkita.ParamCert.reference.shape.modulus
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.air_work

/--
info: Cryptix.CertiAkita.ParamCert.domain : ∀ (k : Cryptix.CertiAkita.OuterAir.Key 9),
  Cryptix.CertiAkita.OuterAir.Work.domain k ∈ Cryptix.CertiAkita.ParamCert.reference.transcript.domains ∧
    Cryptix.CertiAkita.OuterAir.Work.domain k ≠ Cryptix.CertiAkita.OuterAir.Paired.personal
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.domain

/--
info: Cryptix.CertiAkita.ParamCert.lanes : ∀ (h : Cryptix.CertiAkita.OuterAir.Paired.Answers) (i : Fin 8),
  Cryptix.CertiAkita.ParamCert.FromLane (Vector.get (Cryptix.CertiAkita.OuterAir.Paired.left h) i) (h ⟨↑i, ⋯⟩) ∧
    Cryptix.CertiAkita.ParamCert.FromLane (Vector.get (Cryptix.CertiAkita.OuterAir.Paired.right h) i) (h ⟨8 + ↑i, ⋯⟩)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.lanes

/--
info: Cryptix.CertiAkita.ParamCert.lane_keys : ∀ (x : Cryptix.CertiAkita.OuterAir.Paired.Ticket) {i j : Fin 17},
  i ≠ j → Cryptix.CertiAkita.OuterAir.Paired.input (x, i) ≠ Cryptix.CertiAkita.OuterAir.Paired.input (x, j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.lane_keys

/--
info: Cryptix.CertiAkita.ParamCert.framing : Cryptix.CertiAkita.ParamCert.reference.wire.magic = "AFQ2".toUTF8 ∧
  Cryptix.CertiAkita.ParamCert.reference.wire.magic.size = 4 ∧
    Cryptix.CertiAkita.ParamCert.reference.wire.nonceBytes = 4 ∧
      Cryptix.CertiAkita.ParamCert.reference.wire.airBytes = 11340 ∧
        Cryptix.CertiAkita.ParamCert.reference.wire.lengthBytes = 2 ∧
          Cryptix.CertiAkita.ParamCert.reference.wire.compact = true ∧
            Cryptix.CertiAkita.ParamCert.reference.wire.exclusiveCap = 100000
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.framing

/--
info: @Cryptix.CertiAkita.ParamCert.accepted_iff : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate} {Q : ℕ}
  {s : Cryptix.CertiAkita.ParamCert.Setup} {b : ByteArray},
  Cryptix.CertiAkita.ParamCert.pin? c Q = some s →
    (Cryptix.CertiAkita.OuterAir.Paired.Pinned.verify b = true ↔ Cryptix.CertiAkita.ParamCert.Accepted c s b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.accepted_iff

/--
info: @Cryptix.CertiAkita.ParamCert.no_oversize : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate} {Q : ℕ}
  {s : Cryptix.CertiAkita.ParamCert.Setup} {b : ByteArray},
  Cryptix.CertiAkita.ParamCert.pin? c Q = some s →
    c.wire.exclusiveCap ≤ b.size → Cryptix.CertiAkita.OuterAir.Paired.Pinned.verify b = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.no_oversize

/--
info: @Cryptix.CertiAkita.ParamCert.pinned_not_plan : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate} {Q : ℕ},
  Cryptix.CertiAkita.ParamCert.pinned c Q = true →
    ∀ (plan : Cryptix.CertiAkita.Shallow.Plan), Cryptix.CertiAkita.ParamCert.matchesPlan c plan = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.pinned_not_plan

/--
info: Cryptix.CertiAkita.ParamCert.tagged_meter : ∀ (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q = (↑(Cryptix.CertiAkita.ParamCert.count Q) / 2 ^ 128) ^ 2 ∧
    Cryptix.CertiAkita.OuterAir.Paired.count Q = Cryptix.CertiAkita.ParamCert.jointCount Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.tagged_meter

/--
info: Cryptix.CertiAkita.ParamCert.replay : ∀ (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Cryptix.CertiAkita.OuterAir.Paired.Pinned.program b)
      Cryptix.CertiAkita.ParamCert.verifierQueries ∧
    Cryptix.CertiFRI.Oracle.OracleComp.run Cryptix.CertiAkita.OuterAir.Paired.Pinned.concrete
        (Cryptix.CertiAkita.OuterAir.Paired.Pinned.program b) =
      Cryptix.CertiAkita.OuterAir.Paired.Pinned.verify b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.replay

/--
info: @Cryptix.CertiAkita.ParamCert.compact_size : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate},
  Cryptix.CertiAkita.ParamCert.check c = true →
    ∀ (o : Cryptix.CertiAkita.OuterAir.Paired.Proof),
      o.pre.size = c.wire.airBytes →
        Cryptix.CertiAkita.OuterAir.FirstFold.compact o.first.partials = true →
          (Cryptix.CertiAkita.OuterAir.Paired.encode o).size =
              77759 +
                (Cryptix.CertiAkita.Fp128.QuadraticResponse.active o.first.z +
                    Cryptix.CertiAkita.Fp128.QuadraticResponse.active o.second) *
                  Cryptix.CertiAkita.Fp128.QuadraticResponse.columnSize ∧
            ((Cryptix.CertiAkita.OuterAir.Paired.encode o).size < c.wire.exclusiveCap ↔
              Cryptix.CertiAkita.Fp128.QuadraticResponse.active o.first.z +
                  Cryptix.CertiAkita.Fp128.QuadraticResponse.active o.second ≤
                18)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.compact_size

/--
info: Cryptix.CertiAkita.ParamCert.ticket_rate : ∀ (g : Cryptix.CertiAkita.OuterAir.Grid)
  (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.OuterAir.Paired.hit g t)
    (1 /
      2 ^
        (Cryptix.CertiAkita.ParamCert.reference.folding.responses * Cryptix.CertiAkita.ParamCert.sparse.bits +
          Cryptix.CertiAkita.ParamCert.reference.transcript.foldWork))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.ticket_rate

/--
info: Cryptix.CertiAkita.ParamCert.shell_rate : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (v : Vector Cryptix.CertiAkita.Fp128.F p.d),
  Cryptix.CertiFRI.Oracle.FractionLE (fun d => Cryptix.CertiAkita.Fp128.UnitShell.draw p d = v)
    (1 / 2 ^ (Cryptix.CertiAkita.ParamCert.shell p).bits)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.shell_rate

/--
info: @Cryptix.CertiAkita.ParamCert.residual : ∀ {c : Cryptix.CertiAkita.ParamCert.Certificate} {Q : ℕ}
  {s : Cryptix.CertiAkita.ParamCert.Setup},
  Cryptix.CertiAkita.ParamCert.pin? c Q = some s →
    ∀ {W : Type} [inst : Fintype W] (packet : W → ByteArray)
      (A :
        Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64
          W),
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
          (Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad packet s) ≤
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.OuterAir.Paired.Pinned.binding packet s) +
          21 / 2 ^ 136
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ParamCert.residual

/--
info: 'Cryptix.CertiAkita.ParamCert.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.check_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.ceiling_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.ceiling_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.boundary

/--
info: 'Cryptix.CertiAkita.ParamCert.metered_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.metered_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.pin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.pin_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.pinned_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.pinned_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.setup_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.setup_unique

/--
info: 'Cryptix.CertiAkita.ParamCert.reference_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.reference_draw

/--
info: 'Cryptix.CertiAkita.ParamCert.profile_table' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.profile_table

/--
info: 'Cryptix.CertiAkita.ParamCert.sparse_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.sparse_short

/--
info: 'Cryptix.CertiAkita.ParamCert.matches_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.matches_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.matched_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.matched_slots

/--
info: 'Cryptix.CertiAkita.ParamCert.reference_not_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.reference_not_plan

/--
info: 'Cryptix.CertiAkita.ParamCert.framed_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.framed_draw

/--
info: 'Cryptix.CertiAkita.ParamCert.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.dimensions

/--
info: 'Cryptix.CertiAkita.ParamCert.setup_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.setup_seed

/--
info: 'Cryptix.CertiAkita.ParamCert.commitment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.commitment

/--
info: 'Cryptix.CertiAkita.ParamCert.limb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.limb

/--
info: 'Cryptix.CertiAkita.ParamCert.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.quadratic

/--
info: 'Cryptix.CertiAkita.ParamCert.exact_work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.exact_work

/--
info: 'Cryptix.CertiAkita.ParamCert.fold_work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.fold_work

/--
info: 'Cryptix.CertiAkita.ParamCert.strict_work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.strict_work

/--
info: 'Cryptix.CertiAkita.ParamCert.air_work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.air_work

/--
info: 'Cryptix.CertiAkita.ParamCert.domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.domain

/--
info: 'Cryptix.CertiAkita.ParamCert.lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.lanes

/--
info: 'Cryptix.CertiAkita.ParamCert.lane_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.lane_keys

/--
info: 'Cryptix.CertiAkita.ParamCert.framing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.framing

/--
info: 'Cryptix.CertiAkita.ParamCert.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.accepted_iff

/--
info: 'Cryptix.CertiAkita.ParamCert.no_oversize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.no_oversize

/--
info: 'Cryptix.CertiAkita.ParamCert.pinned_not_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.pinned_not_plan

/--
info: 'Cryptix.CertiAkita.ParamCert.tagged_meter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.tagged_meter

/--
info: 'Cryptix.CertiAkita.ParamCert.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.replay

/--
info: 'Cryptix.CertiAkita.ParamCert.compact_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.compact_size

/--
info: 'Cryptix.CertiAkita.ParamCert.ticket_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.ticket_rate

/--
info: 'Cryptix.CertiAkita.ParamCert.shell_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.shell_rate

/--
info: 'Cryptix.CertiAkita.ParamCert.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ParamCert.residual
