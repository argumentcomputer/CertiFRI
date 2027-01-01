import CryptixProofs.CertiAkita.DirectTraceWire
import CryptixProofs.CertiAkita.QuadDraw

/-!
# One marked transition in the quadratic trace switch

A false claim on the original array can become a true packed claim
only at a root of a nonzero polynomial of degree at most 24. All
four bytes of the work nonce enter the physical query.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

open Cryptix.CertiFRI.Oracle (FractionLE)
open LinkDigest (Space)
open scoped Classical

abbrev Hash := Space → Digest64
abbrev Register := Image → Array F

def Correct (v : Array F) (out : Claim) :=
  model out.value = packed v out.point out.sel

def Original (v : Array F) (prev : Pending) :=
  model prev.value = flat v prev.point

namespace Ticket

def replay (z : Ticket) (H : Hash) :=
  finish? z.prev z.r z.m (H z.addr)

theorem concrete (z : Ticket) : z.replay LinkDigest.blake = replay? z.a z.prev z.bs := by
  simp only [replay?,z.split,z.read,Option.bind_eq_bind,Option.bind_some]
  rfl

def Hit (z : Ticket) (v : Array F) (d : Digest64) :=
  ¬Original v z.prev ∧
    ∃ out, finish? z.prev z.r z.m d = some out ∧ Correct v out

theorem collision {z : Ticket} {v : Array F} {d : Digest64} (h : z.Hit v d) :
    ∃ t, QuadDraw.draw? d = some t ∧
      (sent z.m z.prev.value).eval (model t) = (honest z.r v).eval (model t) := by
  obtain ⟨_,out,yes,valid⟩ := h
  obtain ⟨t,draw,yes⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp yes
  obtain rfl := Option.some.inj last
  exact ⟨t,draw,(sent_eval ..).trans (valid.trans (honest_eval ..).symm)⟩

theorem distinct {z : Ticket} {v : Array F} (wrong : ¬Original v z.prev) :
    sent z.m z.prev.value ≠ honest z.r v := by
  obtain ⟨low,whole,_⟩ := split_exact z.split
  intro same
  apply wrong
  unfold Original
  rw [← sent_endpoints z.m,same,endpoints _ low,whole]

set_option exponentiation.threshold 512

theorem rate (z : Ticket) (v : Array F) : FractionLE (z.Hit v) (24/2^280) := by
  by_cases yes : Original v z.prev
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 24/2^280)).mono_left
    exact fun _ h => h.1 yes
  have len := (split_exact z.split).2.2
  have hi := (exact_read z.read).2.1
  have width : Second.variables z.a + 1 ≤ 24 := by cases z.a <;> decide +kernel
  have dd := (sent_degree z.m z.prev.value).trans (by omega : z.m.high.length + 1 ≤ 24)
  have dh := (honest_degree z.r v).trans (by omega : z.r.rest.length + 1 ≤ 24)
  have bound := QuadDraw.collision_rate _ _ 24 dd dh (distinct yes)
  rw [Nat.cast_ofNat] at bound
  exact bound.mono_left fun _ h => collision h

end Ticket

def mark (V : Register) (key : Space) (d : Digest64) :=
  ∃ z : Ticket, z.addr = key ∧ z.Hit (V z.prev.cm) d

set_option exponentiation.threshold 512

theorem mark_rate (V : Register) (key : Space) :
    FractionLE (mark V key) (24/2^280) := by
  by_cases has : ∃ z : Ticket, z.addr = key
  · obtain ⟨z,rfl⟩ := has
    apply (z.rate (V z.prev.cm)).mono_left
    rintro d ⟨t,eq,hit⟩
    obtain ⟨prev,split,msg⟩ := Ticket.recover eq
    unfold Ticket.Hit at hit
    rwa [prev,split,msg] at hit
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 24/2^280)).mono_left
    rintro _ ⟨z,e,_⟩
    exact has ⟨z,e⟩

end Cryptix.CertiAkita.Direct.TraceLine
