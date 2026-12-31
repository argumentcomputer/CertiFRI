import CryptixProofs.CertiAkita.WideLimbWords
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model

/-!
# The quintic extension cannot hide a non-base high limb

A supplied byte is the embedding of a checked Goldilocks word. If
the low limb is a base-field value, matching this lookup forces all
four nonconstant coordinates of the full word to vanish. No
condition is placed on a random sumcheck point.
-/

namespace Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (tagXor)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective)

open Cryptix.CertiWHIR.Exec.Ext5AirSound (toModel_embed toModel_injective)
open Fp5Model (embedHom)

variable (s : Scale)

noncomputable def extHigh (x : Fp5Model) (lo : ℕ) := (x - lo) * (s.inverse : Fp5Model)

def extLookup (x : Fp5Model) (lo : ℕ) :=
  ∃ z : GoldilocksField, xorEntry tagXor z 0 z ∧ extHigh s x lo = embedHom z

theorem ext_inverse_mul : (s.inverse : Fp5Model) * (s.radix : Fp5Model) = 1 := by
  have eq := congrArg embedHom (inverse_mul s)
  rwa [map_mul,map_natCast,map_natCast,map_one] at eq

theorem ext_project (z : GoldilocksField) (lo : ℕ) :
    extHigh s (embedHom z) lo = embedHom (high s z lo) := by
  rw [extHigh,high,map_mul,map_sub,map_natCast,map_natCast]

theorem ext_base_iff (z : GoldilocksField) (lo : ℕ) :
    extLookup s (embedHom z) lo ↔ lookup s z lo := by
  constructor
  · rintro ⟨b,hit,eq⟩
    rw [ext_project] at eq
    unfold lookup
    rwa [Fp5Model.embedHom_injective eq]
  · intro hit
    exact ⟨high s z lo,hit,ext_project s z lo⟩

theorem ext_base {x : Fp5Model} {lo : ℕ} (hit : extLookup s x lo) :
    x = embedHom x.c0 := by
  obtain ⟨z,_,eq⟩ := hit
  have back : x = embedHom (z * s.radix + lo) := by
    have same := congrArg (fun y : Fp5Model => y * (s.radix : Fp5Model)) eq
    change (x - lo) * (s.inverse : Fp5Model) * s.radix = embedHom z * s.radix at same
    rw [mul_assoc,ext_inverse_mul,mul_one] at same
    rw [map_add,map_mul,map_natCast,map_natCast]
    exact sub_eq_iff_eq_add.mp same
  rw [back]
  rfl

theorem ext_iff (x : Fp5Model) {lo : ℕ} (low : lo < s.radix) :
    extLookup s x lo ↔ x = embedHom x.c0 ∧
      x.c0.val < 2^(s.bits+8) ∧ x.c0.val % s.radix = lo := by
  constructor
  · intro hit
    have eq := ext_base s hit
    exact ⟨eq,(lookup_iff s _ low).mp ((ext_base_iff s _ _).mp
      (show extLookup s (embedHom x.c0) lo from eq ▸ hit))⟩
  · rintro ⟨eq,range⟩
    have h := (ext_base_iff s x.c0 lo).mpr ((lookup_iff s _ low).mpr range)
    exact eq.symm ▸ h

def extWordHigh (full low : GoldilocksExt5) :=
  (full - low) * GoldilocksExt5.embed (Goldilocks.ofNat s.inverse)

def extSupplied (x : GoldilocksExt5) :=
  ∃ b : Goldilocks, supplied b ∧ x = GoldilocksExt5.embed b

theorem ext_supplied (x : GoldilocksExt5) :
    extSupplied x ↔ ∃ z : GoldilocksField, xorEntry tagXor z 0 z ∧ x.toModel = embedHom z := by
  constructor
  · rintro ⟨b,byte,rfl⟩
    exact ⟨b.toZMod,(xor_zero_iff _).mpr ((supplied_iff b).mp byte),toModel_embed b⟩
  · rintro ⟨z,entry,eq⟩
    obtain ⟨b,hb,rfl⟩ := (xor_zero_iff _).mp entry
    refine ⟨Goldilocks.ofNat b,(supplied_iff _).mpr ⟨b,hb,toZMod_ofNat b⟩,?_⟩
    apply toModel_injective
    rw [eq,toModel_embed,toZMod_ofNat]
    rfl

theorem ext_word_model (full : GoldilocksExt5) (low : Goldilocks) :
    (extWordHigh s full (GoldilocksExt5.embed low)).toModel =
      extHigh s full.toModel low.toNat := by
  rw [extWordHigh,GoldilocksExt5.toModel_mul,GoldilocksExt5.toModel_sub,
    toModel_embed,toModel_embed,toZMod_ofNat,extHigh,
    Fp5Model.natCast_eq_embedHom,Fp5Model.natCast_eq_embedHom]
  rfl

theorem ext_word_iff (full : GoldilocksExt5) (low : Goldilocks) (h : low.toNat < s.radix) :
    extSupplied (extWordHigh s full (GoldilocksExt5.embed low)) ↔
      full = GoldilocksExt5.embed full.c0 ∧ full.c0.toNat < 2^(s.bits+8) ∧
      full.c0.toNat % s.radix = low.toNat := by
  rw [ext_supplied,ext_word_model]
  change extLookup s full.toModel low.toNat ↔ _
  rw [ext_iff s _ h]
  change (full.toModel = embedHom full.c0.toZMod ∧ full.c0.toZMod.val < 2^(s.bits+8) ∧
      full.c0.toZMod.val % s.radix = low.toNat) ↔ _
  rw [canonical]
  have eq : full = GoldilocksExt5.embed full.c0 ↔ full.toModel = embedHom full.c0.toZMod := by
    rw [← toModel_injective.eq_iff,toModel_embed]
    rfl
  rw [eq]

end Cryptix.CertiAkita.WideLimb
