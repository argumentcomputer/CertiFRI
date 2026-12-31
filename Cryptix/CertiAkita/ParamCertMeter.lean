import Cryptix.CertiAkita.ParamCertData

/-!
# Static parameters, query accounting and recomputed setup

The tagged oracle includes 83 AIR calls, 17 paired lanes and one
final adversary unitary. The auxiliary two-oracle experiment counts
one call per domain in a round. Its count is a separate quantity.
-/

namespace Cryptix.CertiAkita.ParamCert

open Cryptix.CertiBlake2b Fp128 OuterAir
open Fp128.CommitBinding (Stage)

abbrev Setup := FirstFold.Setup

def verifierQueries : Nat := reference.transcript.airQueries + reference.transcript.foldQueries

def count (Q : Nat) := Q + (verifierQueries + 1)
def jointCount (Q : Nat) := 2 * Q + (verifierQueries + 1)
def limit : Nat := reference.transcript.ceiling - (verifierQueries + 1)

theorem queries_exact : reference.transcript.airQueries = 83 ∧
    reference.transcript.foldQueries = 17 ∧ verifierQueries = 100 ∧
    reference.transcript.ceiling = 2^64 := by decide +kernel

theorem count_eq (Q : Nat) : count Q = Q + 101 := rfl
theorem joint_count_eq (Q : Nat) : jointCount Q = 2*Q + 101 := rfl

theorem ceiling_iff (Q : Nat) : count Q ≤ 2^64 ↔ Q ≤ limit := by
  change Q + 101 ≤ 2^64 ↔ Q ≤ 2^64 - 101
  omega

def metered (c : Certificate) (Q : Nat) : Bool :=
  check c && decide (count Q ≤ reference.transcript.ceiling)

theorem metered_iff (c : Certificate) (Q : Nat) :
    metered c Q = true ↔ c = reference ∧ count Q ≤ 2^64 := by
  rw [metered,Bool.and_eq_true,check_iff,decide_eq_true_eq]
  rfl

theorem boundary :
    metered reference limit = true ∧ metered reference (limit+1) = false := by
  refine ⟨(metered_iff ..).mpr ⟨rfl,(ceiling_iff _).mpr (Nat.le_refl _)⟩,?_⟩
  cases h : metered reference (limit+1) with
  | false => rfl
  | true => exact False.elim (Nat.not_succ_le_self limit
      ((ceiling_iff _).mp ((metered_iff ..).mp h).2))

/-- Use the cached reference pin only after the certificate
and the tagged query ceiling have both been checked. -/
def pin? (c : Certificate) (Q : Nat) : Option Setup :=
  if metered c Q then Example.pin? else none

def pinned (c : Certificate) (Q : Nat) := (pin? c Q).isSome

theorem pin_iff (c : Certificate) (Q : Nat) (s : Setup) :
    pin? c Q = some s ↔ c = reference ∧ count Q ≤ 2^64 ∧ Example.pin? = some s := by
  rw [pin?]
  split
  · next h =>
    obtain ⟨rfl,hq⟩ := (metered_iff c Q).mp h
    simp [hq]
  · next h =>
    simp only [metered_iff] at h
    simp at *
    grind

theorem pinned_iff (c : Certificate) (Q : Nat) :
    pinned c Q = true ↔ c = reference ∧ count Q ≤ 2^64 ∧ ∃ s : Setup,
      setup? c.publicInput.seed = some s ∧
      commit s (grid Example.rows) = c.publicInput.commitment := by
  rw [pinned,Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨rfl,cap,pin⟩ := (pin_iff c Q s).mp h
    exact ⟨rfl,cap,s,(Example.pin_iff s).mp pin⟩
  · rintro ⟨rfl,cap,s,pin⟩
    exact ⟨s,(pin_iff _ _ _).mpr ⟨rfl,cap,(Example.pin_iff s).mpr pin⟩⟩

theorem setup_unique {c : Certificate} {Q : Nat} {s s' : Setup}
    (left : pin? c Q = some s) (right : setup? seed = some s') : s = s' :=
  Option.some.inj (((Example.pin_iff s).mp ((pin_iff c Q s).mp left).2.2).1.symm.trans right)

end Cryptix.CertiAkita.ParamCert
