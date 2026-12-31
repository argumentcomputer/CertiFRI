import CryptixProofs.CertiAkita.BlindedLeafCoupling
import CryptixProofs.CertiAkita.BlindedObserverWrapped

/-!
# Joint public data, unindexed WHIR leaf digests and a quantum observer

The real row payloads may depend on all real coins. The simulator
requires no unopened payloads. Both observers see the result of the
same public computation on a view and the oracle, including the opened
salts, and query that very oracle. The hidden locations must be unused
by this computation once their answers have been supplied.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Joint

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirZk Observer
open scoped Classical

variable {I J W A B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype W] {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

abbrev Output (A I J B : Type) :=
  A → (J → Salt64) → Leaf.Oracle → (I → WhirQromY) → B

variable (view : Output A I J B) (obs : B → Strategy WhirQromX W WhirQromY)
  (aux : B → Aux WhirQromX W) (q : B → ℕ)
  (f : Ω → A) (rows : Ω → I → Leaf.Payload)

def test (shown : J → Salt64) (hidden : I → Salt64) :=
  avg fun r => avg fun H : Leaf.Oracle =>
    Salt.run (view (f r) shown) obs aux q H (fun i => H (Leaf.key (rows r i) (hidden i)))

def independent :=
  avg fun shown => avg fun hidden => test view obs aux q f rows shown hidden

def response (a : A) :=
  avg fun shown => Salt.ideal64 (view a shown) obs aux q

def simulated (g : Ω' → A) := unifExpect g (response view obs aux q)

private theorem unit_avg {S : Type*} [Fintype S] [Nonempty S] {p : S → ℝ}
    (h : ∀ s, 0 ≤ p s ∧ p s ≤ 1) : 0 ≤ avg p ∧ avg p ≤ 1 :=
  ⟨(avg_const 0).symm.le.trans (avg_mono fun s => (h s).1),
   (avg_mono fun s => (h s).2).trans (avg_const 1).le⟩

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem test_bounds [Nonempty Ω] (shown : J → Salt64) (hidden : I → Salt64) :
    0 ≤ test view obs aux q f rows shown hidden ∧ test view obs aux q f rows shown hidden ≤ 1 :=
  unit_avg fun _ => unit_avg fun _ => accept_bounds ..

theorem response_bounds (a : A) :
    0 ≤ response view obs aux q a ∧ response view obs aux q a ≤ 1 :=
  unit_avg fun _ => unit_avg fun _ => unit_avg fun _ => accept_bounds ..

/-- The two experiments use the same public data. Move only the
hidden leaf answers to an independent uniform vector. -/
theorem hide [Nonempty Ω] (size : Fintype.card I + Fintype.card J ≤ 2^24)
    (queries : ∀ b, q b ≤ 2^64)
    (safe : ∀ r shown, Leaf.Off (rows r) shown (view (f r) shown)) :
    |independent view obs aux q f rows - simulated view obs aux q f| ≤ Leaf.rate := by
  change |(avg fun shown => avg fun hidden => test view obs aux q f rows shown hidden) -
    (avg fun r => avg fun shown => Salt.ideal64 (view (f r) shown) obs aux q)| ≤ _
  rw [avg_comm (fun r shown => Salt.ideal64 (view (f r) shown) obs aux q)]
  refine abs_avg_sub_le fun shown => ?_
  unfold test
  rw [avg_comm]
  exact abs_avg_sub_le fun r => Leaf.coupling (rows r) shown (view (f r) shown)
    obs aux q size queries (safe r shown)

theorem compare [Fintype A] [Nonempty Ω] [Nonempty Ω'] (g : Ω' → A)
    (size : Fintype.card I + Fintype.card J ≤ 2^24)
    (queries : ∀ b, q b ≤ 2^64)
    (safe : ∀ r shown, Leaf.Off (rows r) shown (view (f r) shown)) :
    |independent view obs aux q f rows - simulated view obs aux q g| ≤
      Leaf.rate + tvDist f g :=
  (abs_sub_le _ (simulated view obs aux q f) _).trans (add_le_add
    (hide view obs aux q f rows size queries safe)
    (abs_unifExpect_sub_le_tvDist f g _ (fun a => (response_bounds view obs aux q a).1)
      (fun a => (response_bounds view obs aux q a).2)))

end Cryptix.CertiAkita.BlindedHop.Joint
