import CryptixProofs.CertiAkita.DirectTailCheckLoss

/-!
# Executable specialization of the private failure predicate

An invalid packet returns none. A successful public replay returns
its pending evaluation and a separate diagnostic result. A false
diagnostic is the extractor failure under study. This function is
for local validation of measured labels, never child acceptance.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F)
open DigitCheck (Edge shape)
open Cryptix.CertiAkita.Direct.Sequential (Packet Record Ran)
open Product.Physical (reader)
open TraceLine (Hash Claim)
open ExtractRegistry (World Trial Basis)
open Reduction (Pending)
open Replay (Before Done Route)
open Replay.Route (fromWork)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Public)
open LinkDigest (blake)

def audit? (pin : Public) (front : Front) (b : Packet) (proof : ByteArray)
    (radius : ℕ) (cells u v t : Array F) : Option (Pending × Bool) := do
  let x ← Native.input? pin.pins pin.dimensions pin.heights pin.expected pin.statement pin.row
  let q ← Tail.derive? front x b.cm b.arithmetic b.first b.second b.line proof
  let s ← QuadSetup.derive? x.profile.capacity
  return (q,verify {b with x := x} s radius cells u v t q)

theorem audit_eq {pin : Public} {b : Packet} {s : Array F} (valid : pin.input = some b.x)
    (setup : QuadSetup.derive? b.x.profile.capacity = some s) (front : Front) (proof : ByteArray)
    (radius : ℕ) (cells u v t : Array F) :
    audit? pin front b proof radius cells u v t =
      (Replay.native pin front b proof).map (fun q => (q,verify b s radius cells u v t q)) := by
  unfold Public.input at valid
  simp only [audit?,Replay.native,native?,valid,setup,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  cases Tail.derive? front b.x b.cm b.arithmetic b.first b.second b.line proof <;> rfl

noncomputable section

variable {W : Type} [Fintype W] (T : Trial W) (r : Route W) (x : Input)
    (cells u : W → Array F)

theorem failed_blake {pin : Public} (valid : pin.input = some x)
    (setup : QuadSetup.derive? x.profile.capacity = some T.setup) (i : Basis W) :
    let w := i.2.2
    failed T r x cells u (blake,i) ↔
      (r.input w).x = x ∧ ∃ q, r.later w blake q ∧
        audit? pin r.front (r.input w) (r.proof w) T.radius (cells w)
          (T.decode .first i) (T.decode .second i) (u w) = some (q,false) := by
  intro w
  constructor
  · rintro ⟨q,⟨fixed,c,h,prev,done,k⟩,bad⟩
    have publicOk : pin.input = some (r.input w).x := valid.trans (congrArg some fixed.symm)
    have derived : Replay.native pin r.front (r.input w) (r.proof w) = some q :=
      (Replay.native_iff publicOk ..).mpr ⟨c,h,T.setup,prev,done⟩
    refine ⟨fixed,q,k,?_⟩
    have get : QuadSetup.derive? (r.input w).x.profile.capacity = some T.setup := by
      rw [show (r.input w).x = x from fixed];exact setup
    rw [audit_eq publicOk get,derived,Option.map_some]
    exact congrArg (fun flag => some (q,flag)) bad
  · rintro ⟨fixed,q,k,test⟩
    have publicOk : pin.input = some (r.input w).x := by rw [fixed,valid]
    have get : QuadSetup.derive? (r.input w).x.profile.capacity = some T.setup := by rw [fixed,setup]
    rw [audit_eq publicOk get] at test
    obtain ⟨p,native,matchResult⟩ := Option.map_eq_some_iff.mp test
    obtain ⟨rfl,wrong⟩ := Prod.mk.inj matchResult
    obtain ⟨c,h,s,prev,done⟩ := (Replay.native_iff publicOk ..).mp native
    have unique := Option.some.inj (done.2.2.1.symm.trans get)
    subst s
    exact ⟨p,⟨fixed,c,h,prev,done,k⟩,wrong⟩

end

end Cryptix.CertiAkita.Direct.Tail.Check
