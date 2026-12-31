import Cryptix.CertiAkita.TerminalRequest
import Cryptix.CertiAkita.TerminalPacket
import Cryptix.CertiAkita.TerminalInverse

/-!
# Verifying and extracting the reference terminal

Both paths replay the original opening once. The direct extractor uses
the disclosed equations. The separate repeated profile consumes one
additional canonical response pair per slot of the trusted schedule.
-/

namespace Cryptix.CertiAkita.TerminalBatch

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)
  (cm : R q) (r : Point q) (v : Fin q)

/-- Retain the final point of the original check for the terminal key. -/
def checkedPoint? (a : Opening q) : Option (Point q) :=
  let π := a.proof
  if a.nonce < o.tries ∧ p.sized r π = true then
    let t := Params.replay o cm r v π
    let tc := o.finish t.2 π.wClaim π.terminal.partials a.nonce
    if o.valid t.2 && p.verify cm r v { t.1 with terminal := tc } π then
      some t.1.finalPoint
    else none
  else none

theorem checkedPoint_iff (a : Opening q) (t : Point q) :
    checkedPoint? p o cm r v a = some t ↔
      p.verifyOpening o cm r v a = true ∧ (Params.replay o cm r v a.proof).1.finalPoint = t := by
  unfold checkedPoint? Params.verifyOpening
  dsimp only
  split
  · split <;> simp_all
  · simp

abbrev Result (q : Nat) := Σ st : TerminalExtract.Statement q, TerminalExtract.Opening st

/-- Direct, checked extraction from ordinary proof bytes. No appended
witness, extra nonce, or repeated challenge is used on this path. -/
def extractBytes? (bytes : ByteArray) : Option (Result q) := do
  let a ← Wire.decodeOpening p o bytes
  let t ← checkedPoint? p o cm r v a
  let st := terminal p a t
  let w ← TerminalExtract.autoSolve? st
  return ⟨st,w⟩

/-- Extra checks require the exact public prefix and same terminal
statement. The trusted parameters determine the count, not the packet. -/
def verifyPacket (k : Nat) (G : Key p o.tries × Fin k → Word) (bytes : ByteArray) : Bool :=
  decide (2^p.tail ≤ 256) && TerminalPacket.verifyBytes p o.tries k (fun packet =>
    (checkedPoint? p o cm r v packet.1).any (fun t =>
      checkAll p o.tries k G (key p o.tries cm r v packet.1 t) packet.2)) bytes

/-- The point used at every slot is the result of replay on the actual
statement and proof. The supplied answers are outside the query key. -/
theorem verifyPacket_iff (k : Nat) (G : Key p o.tries × Fin k → Word) (bytes : ByteArray) :
    verifyPacket p o cm r v k G bytes = true ↔
      2^p.tail ≤ 256 ∧ ∃ packet, TerminalPacket.decode? p o.tries k bytes = some packet ∧
        p.verifyOpening o cm r v packet.1 = true ∧
        checkAll p o.tries k G (key p o.tries cm r v packet.1
          (Params.replay o cm r v packet.1.proof).1.finalPoint) packet.2 = true := by
  rw [verifyPacket,Bool.and_eq_true,decide_eq_true_eq,TerminalPacket.verifyBytes]
  apply and_congr_right
  intro _
  simp only [Option.any_eq_true,checkedPoint_iff]
  constructor
  · rintro ⟨a,ha,t,⟨h,rfl⟩,z⟩
    exact ⟨a,ha,h,z⟩
  · rintro ⟨a,ha,h,z⟩
    exact ⟨a,ha,_,⟨h,rfl⟩,z⟩

theorem verified_prefix (k : Nat) (G : Key p o.tries × Fin k → Word)
    (bytes : ByteArray) (h : verifyPacket p o cm r v k G bytes = true) :
    bytes.size = TerminalPacket.byteSize p o.tries k ∧
    Wire.verifyOpeningBytes p o cm r v (TerminalPacket.prefix p o.tries bytes) = true := by
  obtain ⟨_,a,ha,ok,_⟩ := (verifyPacket_iff ..).mp h
  refine ⟨TerminalPacket.decode_size _ _ _ _ _ ha,?_⟩
  rw [Wire.verifyOpeningBytes,TerminalPacket.decode_prefix p o k bytes a ha]
  exact ok

/-- This fail-closed profile accepts only if the public system actually
yields a checked weak opening. It consumes the ordinary opening bytes. -/
def verifySolved (bytes : ByteArray) := (extractBytes? p o cm r v bytes).isSome

theorem extract_sound {bytes : ByteArray} {result : Result q}
    (h : extractBytes? p o cm r v bytes = some result) :
    Wire.verifyOpeningBytes p o cm r v bytes = true ∧
    TerminalExtract.WeakOpening result.1 result.2 ∧
    ∃ a, Wire.encodeOpening p o a = some bytes ∧
      terminal p a (Params.replay o cm r v a.proof).1.finalPoint = result.1 := by
  unfold extractBytes? at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  obtain ⟨ok,rfl⟩ := (checkedPoint_iff ..).mp ht
  rw [Wire.verifyOpeningBytes,ha]
  exact ⟨ok,TerminalExtract.solve_sound _ _ _ hw, a, Wire.encode_decode_opening _ _ _ _ ha,rfl⟩

omit [NeZero q] in
private theorem pack_isSome (st : TerminalExtract.Statement q)
    (u : Option (TerminalExtract.Opening st)) :
    (u.bind (fun w => pure (⟨st,w⟩ : Result q))).isSome = u.isSome := by
  cases u <;> rfl

theorem solved_iff (bytes : ByteArray) :
    verifySolved p o cm r v bytes = true ↔
      ∃ a, Wire.encodeOpening p o a = some bytes ∧ p.verifyOpening o cm r v a = true ∧
        (TerminalExtract.autoSolve? (terminal p a
          (Params.replay o cm r v a.proof).1.finalPoint)).isSome = true := by
  unfold verifySolved extractBytes?
  cases h : Wire.decodeOpening p o bytes with
  | none =>
    refine iff_of_false (by simp) ?_
    rintro ⟨a,ha,_⟩
    rw [Wire.decode_encode_opening _ _ _ _ ha] at h
    contradiction
  | some a =>
    have unique (b : Opening q) (hb : Wire.encodeOpening p o b = some bytes) :
        b = a := Option.some.inj ((Wire.decode_encode_opening _ _ _ _ hb).symm.trans h)
    cases t : checkedPoint? p o cm r v a with
    | none =>
      refine iff_of_false (by simp [t]) ?_
      rintro ⟨b,hb,hv,_⟩
      rw [unique b hb] at hv
      rw [(checkedPoint_iff _ _ _ _ _ a _).mpr ⟨hv,rfl⟩] at t
      contradiction
    | some point =>
      have ⟨ok,hp⟩ := (checkedPoint_iff ..).mp t
      subst point
      simp only [Option.bind_some, t, Option.bind_eq_bind, pack_isSome]
      constructor
      · exact fun w => ⟨a,Wire.encode_decode_opening _ _ _ _ h,ok,w⟩
      · rintro ⟨b,hb,_,w⟩
        rwa [unique b hb] at w

end Cryptix.CertiAkita.TerminalBatch
