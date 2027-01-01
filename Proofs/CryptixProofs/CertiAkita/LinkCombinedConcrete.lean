import CryptixProofs.CertiAkita.LinkCombinedBridge

/-!
# Unique sample of the parsed packet

The transcript selects a single sample for the deterministic bridge.
The strategy matching condition is left explicit. In particular,
naming this sample does not show that the concrete digest outputs
are independent, or that a strategy may observe a later challenge.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)

open Fp128 (F)
open Fp128.Ext (scalar)
open LinkWire (Transcript Receipt)
open LinkAxis (Axes Index view)


def sampleSigns (t : Transcript) : Draws t :=
  fun k =>
    (fun i => (LinkWire.sign? t.seed 0 i.val k.val).getD false,
     fun j => (LinkWire.sign? t.seed 1 j.val k.val).getD false)

def sample (t : Transcript) : Sample (Index t) (Index t) K :=
  ((sampleSigns t,scalar t.r,scalar t.s),scalar t.w)

def Matches (t : Transcript) (axes : Axes) (c : Claims (Index t) (Index t) K) : Prop :=
  c.a (sampleSigns t) = view t axes.a ∧
  c.b (sampleSigns t) = view t axes.b ∧
  c.moments (sampleSigns t) = LinkLift.unflatten t.moments ∧
  c.reports (sample t).1 = LinkKernel.reports t

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript} {axes : Axes}
    {c : Claims (Index t) (Index t) K} {x y : Sample (Index t) (Index t) K}

theorem coordinate_bound (h : Receipt nv ctx root air wire t) (i : Index t) :
    i.val < 2^32 := by
  have bound : 2^(t.nv / 2) ≤ (2 : ℕ)^32 := by
    rw [h.nv_eq]
    rcases h.selected with rfl | rfl <;> decide
  exact i.isLt.trans_le bound

theorem sample_signs (h : Receipt nv ctx root air wire t) : SignBits t (sampleSigns t) := by
  constructor
  · intro k i
    have hit := LinkWire.sign_at t.seed (side := 0)
      ⟨by decide,coordinate_bound h i⟩ k.isLt
    simp only [sampleSigns,hit,Option.getD_some]
  · intro k i
    have hit := LinkWire.sign_at t.seed (side := 1)
      ⟨by decide,coordinate_bound h i⟩ k.isLt
    simp only [sampleSigns,hit,Option.getD_some]

theorem SignBits.eq_sample {draws : Draws t} (h : SignBits t draws) :
    draws = sampleSigns t := by
  funext k
  apply Prod.ext
  · funext i
    simp only [sampleSigns,h.low,Option.getD_some]
  · funext j
    simp only [sampleSigns,h.high,Option.getD_some]

theorem Fixed.sample_eq (m : Fixed t axes c x) : x = sample t :=
  Prod.ext (Prod.ext m.signs.eq_sample (Prod.ext m.r m.s)) m.w

theorem Fixed.unique (a : Fixed t axes c x) (b : Fixed t axes c y) : x = y :=
  a.sample_eq.trans b.sample_eq.symm

theorem Matches.fixed (h : Receipt nv ctx root air wire t) (m : Matches t axes c) :
    Fixed t axes c (sample t) :=
  ⟨sample_signs h,m.1,m.2.1,m.2.2.1,m.2.2.2,rfl,rfl,rfl⟩

theorem fixed_iff (h : Receipt nv ctx root air wire t) :
    Fixed t axes c x ↔ x = sample t ∧ Matches t axes c := by
  constructor
  · intro m
    obtain rfl := m.sample_eq
    exact ⟨rfl,m.a,m.b,m.moments,m.reports⟩
  · rintro ⟨rfl,m⟩
    exact m.fixed h

end Cryptix.CertiAkita.LinkCombined
