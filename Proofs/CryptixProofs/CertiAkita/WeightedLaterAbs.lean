import CryptixProofs.CertiAkita.WeightedInterFinal
import CryptixProofs.CertiAkita.WeightedEntry
import CryptixProofs.CertiAkita.WeightedStepsReplay

/-!
# M22 post-initial sum-check and OOD answer predicates

The absorb number determines a single earlier entry and one of four
disjoint tests. Unknown keys, absent histories and malformed messages
cannot create a marked answer. All roots are those of the weighted seed.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Later

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical
set_option exponentiation.threshold 384

def base (k : ℕ) := (6*k+2).toUInt64

def message {A : Type} (entry : Option A) (coeff : Option (EF × EF))
    (test : A → EF → EF → Fp5Model → Prop) (y : WhirQromY) : Prop :=
  ∃ e a b, entry = some e ∧ coeff = some (a,b) ∧ Inter.answer (test e a b) y

def sc₁ (seed : Entry.Seed) (k : ℕ) (D : Table) (s : Digest64) (b : ByteArray) :=
  message (Entry.atRound seed k D s) (Steps.message D b) (Inter.test₁ k D)

def sc₂ (seed : Entry.Seed) (k : ℕ) (D : Table) (s : Digest64) (b : ByteArray) :=
  message (dbInterSc1 (Entry.atRound seed k) (base k) D s) (Steps.message D b) (Inter.test₂ k D)

def sc₃ (seed : Entry.Seed) (k : ℕ) (D : Table) (s : Digest64) (b : ByteArray) :=
  message (dbInterSc2 (Entry.atRound seed k) (base k) D s) (Steps.message D b) (Inter.test₃ k D)

def ood (k : ℕ) (D : Table) (b : ByteArray) (y : WhirQromY) :=
  k+1 < 5 ∧ ∃ root, decodeDigest64 b = some root ∧
    Peel.oodAnswer (Inter.candidates (k+1) D root) y

def tag (seed : Entry.Seed) (k : ℕ) (D : Table) (s : Digest64) (b : ByteArray) :
    ℕ → WhirQromY → Prop
  | 3 => sc₁ seed k D s b
  | 4 => sc₂ seed k D s b
  | 5 => sc₃ seed k D s b
  | 0 => ood k D b
  | _ => fun _ => False

def absorb (seed : Entry.Seed) (D : Table) (r : UInt64) (s : Digest64) (b : ByteArray)
    (y : WhirQromY) :=
  9 ≤ r.toNat ∧ r.toNat ≤ 30 ∧ tag seed ((r.toNat-3)/6) D s b (r.toNat%6) y

abbrev budget : ℝ := (3/4:ℝ)/2^259

theorem empty {P : WhirQromY → Prop} (none : ∀ y, ¬P y) : FractionLE P budget :=
  (FractionLE.false.mono_left none).mono_right (by unfold budget; positivity)

theorem message_rate {A : Type} {entry : Option A} {coeff : Option (EF × EF)}
    {test : A → EF → EF → Fp5Model → Prop}
    (each : ∀ e a b, FractionLE (Inter.answer (test e a b)) budget) :
    FractionLE (message entry coeff test) budget := by
  by_cases any : ∃ e a b, entry = some e ∧ coeff = some (a,b)
  · obtain ⟨e,a,b,he,hab⟩ := any
    refine (each e a b).mono_left ?_
    rintro y ⟨e',a',b',he',hab',ok⟩
    cases Option.some.inj (he.symm.trans he')
    cases Option.some.inj (hab.symm.trans hab')
    exact ok
  · exact empty fun _ ⟨e,a,b,he,hab,_⟩ => any ⟨e,a,b,he,hab⟩

attribute [local irreducible] Entry.atRound dbInterSc1 dbInterSc2 Steps.message
  Inter.test₁ Inter.test₂ Inter.test₃ Inter.candidates

theorem ood_rate (k : ℕ) (D : Table) (b : ByteArray) :
    FractionLE (ood k D b) budget := by
  by_cases any : k+1 < 5 ∧ ∃ root, decodeDigest64 b = some root
  · obtain ⟨hi,root,key⟩ := any
    refine ((Inter.ood_rate (by omega) hi D root).mono_right (by unfold budget; norm_num)).mono_left ?_
    rintro y ⟨_,other,h,ok⟩
    cases Option.some.inj (h.symm.trans key)
    exact ok
  · exact empty fun _ ⟨hi,r,h,_⟩ => any ⟨hi,r,h⟩

theorem tag_rate (seed : Entry.Seed) (D : Table) (s : Digest64) (b : ByteArray)
    {k : ℕ} (lo : 1 ≤ k) (hi : k < 5) (j : ℕ) :
    FractionLE (tag seed k D s b j) budget := by
  unfold tag
  split
  · exact message_rate (Inter.rate₁ lo hi D)
  · exact message_rate (Inter.rate₂ lo hi D)
  · exact message_rate (Inter.rate₃ lo hi D)
  · exact ood_rate ..
  · exact empty (fun _ h => h)

theorem absorb_rate (seed : Entry.Seed) (D : Table) (r : UInt64)
    (s : Digest64) (b : ByteArray) :
    FractionLE (absorb seed D r s b) budget := by
  by_cases active : 9 ≤ r.toNat ∧ r.toNat ≤ 30
  · exact (tag_rate seed D s b (k := (r.toNat-3)/6) (by omega) (by omega)
      (r.toNat%6)).mono_left fun _ h => h.2.2
  · exact empty fun _ h => active ⟨h.1,h.2.1⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Later
