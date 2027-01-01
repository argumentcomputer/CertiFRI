import CryptixProofs.CertiAkita.DirectExtractDisturbanceTransport

/-!
# Joint measurement bound via suffix commutators

One may bound readout either by prediction errors or by the
commutators on the actual trajectory. The latter cost is zero for
a measurement transported exactly through all later gates, even
if it has many equiprobable outcomes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

open Cryptix.CertiAkita.Direct.Sequential (Public Packet concrete execute)
open QuadField (p)

variable {W L K : Type} [Fintype W] [Fintype L] [Fintype K]
    (A : Prover Space Digest64 W) (r : Read W L) (Q : ℕ)

/-- The track is an analysis choice. The physical copy only uses
r.label once and makes no calls to this track. -/
def commutatorCost (track : Hash → ℕ → Basis W → L) :=
  (1 / (Fintype.card Hash : ℝ)) * ∑ H,
    2 * ∑ n ∈ Finset.Ico r.round Q, gap A r H (track H) n

theorem commute_bound (track : Hash → ℕ → Basis W → L)
    (start : ∀ H, track H r.round = r.label)
    (time : r.round ≤ Q) (P : W → Hash → Prop) :
    probability A xor Q P ≤ probability (record r A) xor Q (fun w => P w.1) +
      commutatorCost A r Q track := by
  unfold probability commutatorCost
  rw [← mul_add,← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  have norm : IsUnitState (target A r H (track H) Q) :=
    (tagged_norm ..).trans (state_unit A H Q)
  have comp := gentle (fun i => P i.2.2.1 H) (target A r H (track H) Q)
    (state (record r A) Q H) norm
  have eq := tagged_prob r.blank (track H Q) (state A Q H) (fun w => P w H)
  unfold target at comp
  rw [eq] at comp
  exact comp.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (transport A r H (track H) (start H) Q time) (by norm_num)))

theorem terminal_cost (track : Hash → ℕ → Basis W → L) :
    commutatorCost A r r.round track = 0 := by
  simp only [commutatorCost,Finset.Ico_self,Finset.sum_empty,mul_zero,Finset.sum_const_zero]

theorem zero_cost (track : Hash → ℕ → Basis W → L)
    (exactly : ∀ H n, n ∈ Finset.Ico r.round Q → ∀ l,
      proj (fun w => track H (n+1) w = l) (state A (n+1) H) =
        gate A H n (proj (fun w => track H n w = l) (state A n H))) :
    commutatorCost A r Q track = 0 := by
  have zero (H n) (hn : n ∈ Finset.Ico r.round Q) : gap A r H (track H) n = 0 := by
    have h := gap_squared A r H (track H) n
    simp only [exactly H n hn,sub_self,CertiFRI.Qrom.sqNorm_zero,Finset.sum_const_zero] at h
    exact sq_eq_zero_iff.mp h
  unfold commutatorCost
  rw [Finset.sum_eq_zero,mul_zero]
  intro H _
  rw [Finset.sum_eq_zero (zero H),mul_zero]

theorem suffix_bound (s : Read (W × L) K) (order : r.round ≤ s.round) (after : s.round ≤ Q)
    (f : Hash → ℕ → Basis W → L) (g : Hash → ℕ → Basis (W × L) → K)
    (start : ∀ H, f H r.round = r.label) (start' : ∀ H, g H s.round = s.label) :
    disturbance A Q (record s (record r A)) Q forget ≤
      commutatorCost A r Q f + commutatorCost (record r A) s Q g := by
  refine disturbance_of_tests A Q _ Q forget fun P => ?_
  let first := fun l : W × L => P l.1
  have left := commute_bound A r Q f start (order.trans after) P
  have right := commute_bound (record r A) s Q g start' after first
  change probability A xor Q P ≤
    probability (record s (record r A)) xor Q (fun x => first x.1) + _
  change probability A xor Q P ≤ probability (record r A) xor Q first + _ at left
  linarith only [left,right]

theorem Plan.suffix_recovery (P : Plan W L K) (pin : Public) (front : Front)
    (input : W → Packet) (later : W → Hash → TraceLine.Claim → Prop)
    (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < p)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (f : Hash → ℕ → Basis W → L) (g : Hash → ℕ → Basis (W × L) → K)
    (start : ∀ H, f H P.first.round = P.first.label)
    (start' : ∀ H, g H P.second.round = P.second.label) :
    let T := P.trial A Q pin front input later
    probability A xor Q (fun w H => ∃ c, execute (concrete front) (input w) H = some c ∧
      pin.input = some (input w).x ∧ later w H c) ≤
      mass T.prover T.queries T.recovered + T.overhead a b +
        (commutatorCost A P.first Q f + commutatorCost (record P.first A) P.second Q g) := by
  let T := P.trial A Q pin front input later
  have bound := T.native_recovery pin front A Q forget input later rfl
    (fun _ => rfl) (fun _ => rfl) room a b ha hb
  exact bound.trans (add_le_add le_rfl
    (suffix_bound A P.first Q P.second P.order after f g start start'))

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
