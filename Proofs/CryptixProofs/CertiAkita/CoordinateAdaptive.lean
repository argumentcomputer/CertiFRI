import CryptixProofs.CertiAkita.CoordinateTapeAverage

/-!
# Opening responses after a fixed paired ticket

The ticket supplies the commitment, request coordinates, scalar, link,
message, partials and nonce. It does not fix the eight inputs to B.
Those blocks are part of the response read at each probe. Every check
below uses the deployed first-fold row verifier.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive

open Fp128 OuterAir
open FirstFold (Setup Blocks)
open QuadraticResponse (Response)
open Cryptix.CertiFRI.Oracle.Program

abbrev Reply := Blocks × Response
abbrev History := Fin 9 → Reply

def columns (a : Blocks) (i : Fin 8) := (a.get i).get

theorem columns_injective : Function.Injective columns := by
  intro x y h
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro k hk
  exact congrFun (congrFun h ⟨j,hj⟩) ⟨k,hk⟩

scoped instance blocksFinite : Fintype Blocks := Fintype.ofInjective columns columns_injective

def request (t : Paired.Ticket) : Request := ⟨t.1.link,t.1.point.coords,t.1.value⟩

def opening (t : Paired.Ticket) (z : Reply) : FirstFold.Opening :=
  ⟨t.1.msg,z.1,t.1.es,z.2⟩

def check (s : Setup) (t : Paired.Ticket) (c : Seed) (z : Reply) : Prop :=
  FirstFold.checkRows s t.1.cm (request t) t.1.point (opening t z) (sample c) = true

def oneShot {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
    (U : Strategy S Seed Reply) (x : State S) :=
  avg fun c => ‖U.accept (check s t) c x‖^2

theorem statement (t : Paired.Ticket) (z : Reply) :
    (Paired.statement t.1.cm (request t) t.1.point (opening t z),t.2) = t := rfl

variable {cm : Commitment} {r : Request} {p : QuadraticRoot.Point} {o : Paired.Proof}

theorem request_ticket (cm : Commitment) (o : Paired.Proof) (pt : r.point = p.coords) :
    request (Paired.ticket cm r p o) = r := by
  change Request.mk r.link p.coords r.value = r
  rw [←pt]

theorem check_ticket (s : Setup) (cm : Commitment) (o : Paired.Proof)
    (c : Seed) (pt : r.point = p.coords) :
    check s (Paired.ticket cm r p o) c (o.first.inputs,o.first.z) ↔
      FirstFold.checkRows s cm r p o.first (sample c) = true := by
  rw [check,request_ticket cm o pt]
  rfl

theorem check_again (s : Setup) (cm : Commitment) (o : Paired.Proof)
    (c : Seed) (pt : r.point = p.coords) :
    check s (Paired.ticket cm r p o) c (o.first.inputs,o.second) ↔
      FirstFold.checkRows s cm r p (Paired.again o.first o.second) (sample c) = true := by
  rw [check,request_ticket cm o pt]
  rfl

theorem payload {s : Setup} {t : Paired.Ticket} {c : Seed} {z : Reply}
    (h : check s t c z) : FirstFold.inputPayload s z.1 = t.1.cm := by
  unfold check FirstFold.checkRows at h
  exact (FirstFold.same_iff ..).mp (Bool.and_eq_true_iff.mp h).2

end Cryptix.CertiAkita.Quantum.Track.Adaptive
