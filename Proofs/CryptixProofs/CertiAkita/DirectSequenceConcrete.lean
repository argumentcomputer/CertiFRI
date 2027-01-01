import CryptixProofs.CertiAkita.DirectSequenceProgram

/-!
# Specializing the sequential experiment to the native byte reader

Only the two range checks and the trace switch are priced in this
experiment. At the concrete specialization the other computations
are the existing full public projection checks and arithmetic callback.
Both successful and rejected inputs agree.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Sequential

open DigitCheck (Edge Shape Ready Ticket Register localTo)
open TraceLine (Hash Claim)
open Reduction (Claims Pending)
open Qrom (Prover xor probability)
open LinkDigest (Space blake)
open OracleSplit (hide join)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

def enter (front : Front) (p : Packet) : Option Reduction.Header := do
  let q ← Direct.derive? front p.x p.cm p.arithmetic
  let row ← readImage? p.cm
  guard (Reduction.fits p.x p.first)
  Reduction.header? p.x row q (p.first.extract 0 256) (p.first.extract 256 p.i)

def product₁ (p : Packet) (h : Reduction.Header) (c : Claims) : Option Evaluation := do
  let setup ← QuadSetup.derive? p.x.profile.capacity
  let (xs,y) ← Reduction.endpoint? setup h c (p.first.extract p.i p.j)
    (p.first.extract p.j p.first.size)
  return ⟨xs,y,Reduction.nextSession h p.first xs y⟩

def product₂ (p : Packet) (h : Second.Header) (c : Claims) : Option Evaluation := do
  let setup ← QuadSetup.derive? p.x.profile.capacity
  let (xs,y) ← Second.endpoint? setup h c (p.second.extract p.k p.l)
    (p.second.extract p.l p.second.size)
  return ⟨xs,y,Second.nextSession h p.second xs y⟩

def concrete (front : Front) : Surround :=
  ⟨fun _ => enter front,fun _ => product₁,fun _ => product₂⟩

theorem enter_ready {front : Front} {p : Packet} {h : Reduction.Header}
    (hit : enter front p = some h) : Ready (firstTicket p h).schema h.rangeContext := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp hit
  exact DigitCheck.first_ready read

theorem header_ready {p : Packet} {prev : Pending} {h : Second.Header}
    (hit : nextHeader p prev = some h) : Ready (secondTicket p h).schema h.rangeContext := by
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp hit
  exact DigitCheck.second_ready read

theorem first_blake (front : Front) (p : Packet) (ok : p.fits) :
    first (concrete front) p blake =
      Reduction.derivePending? front p.x p.cm p.arithmetic p.first := by
  have beginEq : start (concrete front) p blake = enter front p := by
    rw [start,guard,ite_eq_left ok]
    rfl
  let post := fun h : Reduction.Header => do
    let c ← Reduction.reduce? h.rangeContext (p.first.extract p.i p.j)
    let e ← product₁ p h c
    return e.pending h.next
  have pair : (enter front p).bind (afterFirst (concrete front) p blake) =
      (enter front p).bind post := by
    cases eq : enter front p with
    | none => simp only [Option.bind_none]
    | some h =>
      have run : (firstTicket p h).verify.run blake =
          Reduction.reduce? h.rangeContext (p.first.extract p.i p.j) :=
        DigitCheck.reduce_blake (enter_ready eq) _
      simp only [Option.bind_some,afterFirst,run,post,concrete]
  rw [first,beginEq,pair]
  simp only [post,enter,product₁,Reduction.derivePending?,Reduction.replay?,Evaluation.pending,
    Packet.i,Packet.j,Option.bind_eq_bind,Option.bind_assoc,Option.pure_def,Option.bind_some]

theorem second_blake (front : Front) (p : Packet) (ok : p.fits) :
    second (concrete front) p blake =
      Second.derivePending? front p.x p.cm p.arithmetic p.first p.second := by
  rw [second,middle,first_blake front p ok,Second.derivePending?,guard,ite_eq_left ok.2]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.bind_assoc]
  congr 1
  funext prev
  let post := fun h : Second.Header => do
    let c ← Reduction.reduce? h.rangeContext (p.second.extract p.k p.l)
    let e ← product₂ p h c
    return e.pending h.next
  have pair : (nextHeader p prev).bind (afterSecond (concrete front) p blake) =
      (nextHeader p prev).bind post := by
    cases eq : nextHeader p prev with
    | none => simp only [Option.bind_none]
    | some h =>
      have run : (secondTicket p h).verify.run blake =
          Reduction.reduce? h.rangeContext (p.second.extract p.k p.l) :=
        DigitCheck.reduce_blake (header_ready eq) _
      simp only [Option.bind_some,afterSecond,run,post,concrete]
  rw [pair]
  simp only [post,nextHeader,product₂,Second.replay?,Evaluation.pending,Packet.k,Packet.l,
    Option.bind_eq_bind,Option.bind_assoc,Option.pure_def,Option.bind_some]

theorem last_blake (a : Profile) (prev : Pending) (raw : ByteArray) :
    (lineTicket a prev raw).bind (fun z => z.replay blake) =
      TraceLine.replay? a prev raw := by
  unfold lineTicket
  split
  · next no => rw [TraceLine.replay?,no];rfl
  · next r cut =>
    split
    · next no => rw [TraceLine.replay?,cut];simp only [Option.bind_eq_bind,
        Option.bind_some,no,Option.bind_none]
    · next m read =>
      exact (show TraceLine.Ticket from ⟨a,prev,raw,r,m,cut,read⟩).concrete

theorem execute_blake (front : Front) (p : Packet) :
    execute (concrete front) p blake =
      TraceLine.derive? front p.x p.cm p.arithmetic p.first p.second p.line := by
  by_cases ok : p.fits
  · rw [execute,last,second_blake front p ok,Option.bind_assoc,TraceLine.derive?,guard,
      ite_eq_left ok.1]
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some,last_blake]
  · have tooBig :
        ¬256+p.x.profile.heights+p.x.arithmeticSize+p.first.size+p.second.size+p.line.size < 100000 := by
      unfold Packet.fits at ok
      omega
    simp only [execute,last,second,middle,first,start,TraceLine.derive?,guard,
      ite_eq_right ok,ite_eq_right tooBig,Option.bind_eq_bind]
    rfl

end Cryptix.CertiAkita.Direct.Sequential
