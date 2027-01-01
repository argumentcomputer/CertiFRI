import CryptixProofs.CertiAkita.DirectProductQrom

/-!
# Public byte adapters for both direct product stages

The range and product arguments are replayed in order. The
continuations receive the product oracle in the very same physical
space. Their concrete specialization compares the real optimized
weights and consumes precisely the product bytes selected earlier.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Evaluation Book Record Ran select start middle last firstTicket
  secondTicket nextHeader lineTicket afterFirst afterSecond outside lookup enter)

def left (b : Packet) (h : Reduction.Header) (c : Claims) : Option Request := do
  let s ← QuadSetup.derive? b.x.profile.capacity
  let raw := b.first.extract b.j b.first.size
  let a := h.x.profile
  guard (s.size = a.capacity ∧ Valid h.x h.cm h.q ∧
    c.point.length = Reduction.dimension a ∧ raw.size = Reduction.productBytes a)
  return ⟨.source h c s,b.first.extract b.i b.j,raw⟩

def right (b : Packet) (h : Second.Header) (c : Claims) : Option Request := do
  let s ← QuadSetup.derive? b.x.profile.capacity
  let raw := b.second.extract b.l b.second.size
  guard (s.size = h.a.capacity ∧ h.previous.point.length = Reduction.axes h.a ∧
    c.point.length = Second.variables h.a ∧ raw.size = Second.productBytes h.a)
  return ⟨.carried h c s,b.second.extract b.k b.l,raw⟩

section
variable {κ : Type} [ShellTape κ]

def process₁ (H : Hash) (b : Packet) (h : Reduction.Header) (c : Claims) :
    Option Evaluation := do
  let r ← left b h c
  let (xs,y) ← r.run.run H
  return ⟨xs,y,Reduction.nextSession h b.first xs y⟩

def process₂ (H : Hash) (b : Packet) (h : Second.Header) (c : Claims) :
    Option Evaluation := do
  let r ← right b h c
  let (xs,y) ← r.run.run H
  return ⟨xs,y,Second.nextSession h b.second xs y⟩

def pipeline (front : Front) : Surround := ⟨fun _ => enter front,process₁,process₂⟩

theorem unmasked (p : Instance) (sc raw : ByteArray) (H : Hash) :
    (p.verify sc raw).run (outside H) = (p.verify sc raw).run H := by
  apply run_local
  intro z active
  exact OracleSplit.outside _ (separate active) H

end

open scoped NativeTape

theorem replay_first (h : Reduction.Header) (c : Claims) (s : Array F) (sc raw : ByteArray)
    (good : Ready (shape .first h.x.profile) h.rangeContext)
    (size : sc.size = Reduction.sumSize (shape .first h.x.profile).n) :
    let p := Instance.source h c s
    (p.verify sc raw).run (outside blake) = (do
      let pre := framed (h.prior ++ [h.bytes,sc,le 8 h.x.profile.nv])
      let a ← Reduction.productDraw pre 0 ⟨[],0⟩ 0 0 true (raw.extract 0 4)
      let pub := Reduction.Projection.publicData h c s a
      let cur ← Reduction.productRounds pre raw a (Reduction.axes h.x.profile) 4
        ⟨[],Reduction.Projection.target pub⟩
      endAt (Reduction.axes h.x.profile) (Reduction.Projection.evaluate pub) raw cur) := by
  intro p
  obtain ⟨localKey,cap⟩ := prefix_live good size
  have eq := (DigitCheck.first_shape h.x.profile).2.2.2.2
  have small : Reduction.axes h.x.profile ≤ 28 := by cases h.x.profile <;> decide +kernel
  rw [unmasked,Instance.verify,show p.layout.n+2 = Reduction.axes h.x.profile from eq]
  exact play_blake raw p.initial p.publicWeight localKey cap small

theorem replay_second (h : Second.Header) (c : Claims) (s : Array F) (sc raw : ByteArray)
    (good : Ready (shape .second h.a) h.rangeContext)
    (size : sc.size = Reduction.sumSize (shape .second h.a).n) :
    let p := Instance.carried h c s
    (p.verify sc raw).run (outside blake) = (do
      let pre := framed (h.prior ++ [h.rangeContext.bytes,sc,le 8 (Reduction.axes h.a)])
      let a ← Reduction.productDraw pre 0 ⟨[],0⟩ 0 0 true (raw.extract 0 4)
      let pub := Second.publicData h c s a
      let cur ← Reduction.productRounds pre raw a (Second.variables h.a+2) 4
        ⟨[],Second.target pub⟩
      endAt (Second.variables h.a+2) (Second.evaluate pub) raw cur) := by
  intro p
  obtain ⟨localKey,cap⟩ := prefix_live good size
  have eq := (DigitCheck.second_shape h.a).1
  have small : Second.variables h.a+2 ≤ 28 := by cases h.a <;> decide +kernel
  rw [unmasked,Instance.verify,show p.layout.n = Second.variables h.a from eq]
  exact play_blake raw p.initial p.publicWeight localKey cap small

theorem process₁_blake (b : Packet) (h : Reduction.Header) (c : Claims)
    (good : Ready (shape .first h.x.profile) h.rangeContext)
    (size : (b.first.extract b.i b.j).size = Reduction.sumSize (shape .first h.x.profile).n) :
    process₁ (outside blake) b h c = Sequential.product₁ b h c := by
  simp only [process₁,left,Sequential.product₁,Reduction.endpoint?,Request.run,Option.bind_eq_bind,
    Option.bind_assoc,Option.pure_def,Option.bind_some,replay_first h c _ _ _ good size,endAt]

theorem process₂_blake (b : Packet) (h : Second.Header) (c : Claims)
    (good : Ready (shape .second h.a) h.rangeContext)
    (size : (b.second.extract b.k b.l).size = Reduction.sumSize (shape .second h.a).n) :
    process₂ (outside blake) b h c = Sequential.product₂ b h c := by
  simp only [process₂,right,Sequential.product₂,Second.endpoint?,Request.run,Option.bind_eq_bind,
    Option.bind_assoc,Option.pure_def,Option.bind_some,replay_second h c _ _ _ good size,endAt]

end Cryptix.CertiAkita.Direct.Product
