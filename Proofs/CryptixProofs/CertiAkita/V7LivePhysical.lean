import CryptixProofs.CertiAkita.V7LiveDomain
import CryptixProofs.CertiAkita.V7LiveTests

/-!
# A conditional readout bound at the physical v7 input type

All bounded Merkle inputs remain active beside the chosen challenge
and the absorption chain. The complement may index a different test
and recording program. Each program must actually witness the bad
predicate in every database containing its trace. This condition is
kept explicit, including the verifier cost V.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.LiveRows

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open RowLog (Log Query Collision Distinct)
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 1024

open WireHash (Reply Right share)
open PrefixChain (Parent prev)
open LiveChain (Domain)
open scoped Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

section Price

variable {Q V N : ℕ} {ε : ℝ}

theorem step_cost (m : ℕ) (nonneg : 0 ≤ ε) :
    max (8 * enter m ε) (20 * leave m) ≤ 8*ε + 80*m/2^512 := by
  unfold enter leave
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  have h : (0:ℝ) ≤ m := Nat.cast_nonneg _
  refine max_le (max_le ?_ (max_le ?_ ?_)) ?_ <;> linarith only [h,nonneg]

theorem estimate (nonneg : 0 ≤ ε) (cost : Q+1+V ≤ N) (cap : N ≤ 2^64) :
    price Q V ε ≤ (8*2^256 * ε + 1/2^184) * share N := by
  let m := Q+1+V
  have fit : (m:ℝ) ≤ N := Nat.cast_le.mpr cost
  have top : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  have positive : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have smaller : (V:ℝ) ≤ N := by exact_mod_cast (show V ≤ N by omega)
  have sq : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith only [positive]
  have order : (8*ε + 80*m/2^512) * (m:ℝ)^2 ≤ (8*ε + 80*2^64/2^512) * (N:ℝ)^2 := by
    have h := fit.trans top
    gcongr
  unfold price share
  have first := (mul_le_mul_of_nonneg_right (step_cost m nonneg) (sq_nonneg (m:ℝ))).trans order
  refine (add_le_add first le_rfl).trans ?_
  linarith only [smaller,sq,Nat.cast_nonneg (α := ℝ) N]

end Price

section Joint

variable {A M X W α : Type} [Fintype A] [Fintype M] [Fintype X] [Fintype W]
    [DecidableEq A] [DecidableEq M] [DecidableEq X] {k : ℕ}
    (e : Address A M k ↪ X) (z : Restriction.Extra e)
    (labels : A ↪ Query) (prior : M → Reply) (n : ℕ)
    (test : (Restriction.Extra e → Reply) → DrawPins.Rows → List M → Row k → Prop)
    {roots : M → List Digest64} {ε : ℝ} (cert : ∀ G, Certified (test G) roots ε)
    (record : (Restriction.Extra e → Reply) → W →
      Oracle.OracleComp (fun _ : Domain A M => Row k) α)
    (P : W → (X → Reply) → Prop)
include cert z

theorem joint_bound (B : Prover X Reply W) (Q V : ℕ)
    (cost : ∀ G w, (record G w).QueryBound V)
    (hit : ∀ G, witnesses (record G)
      (fun w H => P w (Restriction.merge e G (scalar H)))
      (bad labels prior n (test G))) :
    probability B xor Q P ≤ price Q V ε := by
  let x : Address A M k := .inr (.inr (((),Cryptix.CertiBlake2b.Digest64.zero),0))
  refine Restriction.conditioned e B xor Q P _ x z ?_
  intro G U _ read R
  exact scalar_bound labels prior n (test G) (cert G) (record G ∘ read)
    (fun u F => P (read u) (Restriction.merge e G F)) R Q V
    (fun u => cost G (read u)) (fun u => hit G (read u))

end Joint

namespace Selection
variable {sys : System5} {extra k : ℕ} (s : Selection sys extra k)

abbrev Comp (α : Type) :=
  Oracle.OracleComp (fun _ : Domain (MerkleKey sys extra) (Parent sys extra) => Row k) α

variable {W α : Type} [Fintype W] (n : ℕ)
    (test : s.Other → DrawPins.Rows → List (Parent sys extra) → Row k → Prop)
    {roots : Parent sys extra → List Digest64} {ε : ℝ}
    (cert : ∀ G, Certified (test G) roots ε)
    (record : s.Other → W → Comp (sys := sys) (extra := extra) (k := k) α)
    (P : W → PinDraw.World sys extra → Prop)
include cert

theorem measured (B : Prover (Right sys extra) Reply W) (Q V : ℕ)
    (cost : ∀ G w, (record G w).QueryBound V)
    (hit : ∀ G, witnesses (record G)
      (fun w H => P w (Restriction.merge s.joint G (scalar H)))
      (bad (label sys extra) (prev sys extra) n (test G))) :
    probability B xor Q P ≤ price Q V ε := by
  exact joint_bound s.joint s.outside (label sys extra) (prev sys extra) n test cert
    record P B Q V cost hit

end Selection

end Cryptix.CertiAkita.V7.LiveRows
