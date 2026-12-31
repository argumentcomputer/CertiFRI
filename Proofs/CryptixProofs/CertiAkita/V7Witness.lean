import CryptixProofs.CertiAkita.V7Sponge
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Existence of a witness for the pinned multi-arity sponge verifier

Use the verifier's own pruned opening, its batch coverage predicate,
and the negation of BatchHasWitness as the failure event. The proof
charges the adversary's final unitary and removes the extra query-domain
predicate from the event using the actual accepted batch.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Sponge

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {sys : System5} {b : BatchBounds} {s : Schedule} (v : Variant5)

structure Conditions (sys : System5) (b : BatchBounds) : Prop where
  decode : ∀ a : Attempt, BatchCoveredPinned sys b.toBounds a → True →
    PreOk sys b.toBounds a.batch.preamble →
    v.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble
  index : ∀ (γ : GoldilocksExt5) (i : ℕ)
    (proof : Stark.Proof Goldilocks GoldilocksExt5 Digest64
      (PrunedPaths Digest64) (PrunedPaths Digest64)),
    i < b.toBounds.shards →
    v.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i
  plain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain
  main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth
  fixed : sys.FixedOk
  height : sys.HeightOk

section Project

variable {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
  (output : Z → Y sys)
  (hash : Balanced (fun z => (output z).1))
  (coins : Balanced (fun z => (output z).2))

def projected (b : BatchBounds) :
    SpongeDbBridge Goldilocks GoldilocksExt5 Digest64 Fp5Model 32
      (sys.fri.numQueries+1) 32 (X sys b) Z where
  decQuery := (bridge sys b).decQuery
  decQuery_inj := (bridge sys b).decQuery_inj
  obs _ y := some (output y).1
  extractChal y := (output y).2

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem projected_eq (b : BatchBounds) (H : X sys b → Z) :
    (projected output b).oracleOf (encode sys b) H = oracle sys b (output ∘ H) := by
  funext query
  unfold oracle SpongeDbBridge.oracleOf
  split
  · cases query <;> rfl
  · rfl

variable {W : Type} [Fintype W] (init : Digest64)
  (attempt : W → Attempt) (A : Qrom.Prover (X sys b) Z W)
  (op : Z → Equiv.Perm Z) (blank : Z)
  (hop : ∀ u, op u blank = u) (Q Nv : ℕ)
  (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)
  (budget : Budget.check sys b = true) (key : Conditions v sys b)
  (cost : calls sys b ≤ Nv)

include hash coins hop ad degree budget key cost

theorem project :
    Qrom.probability A op Q (fun w H => forged sys b init (attempt w) (output ∘ H)) ≤
      32 * ((Q+1+Nv:ℕ):ℝ)^2 * allowance +
      96 * ((Q+1+Nv:ℕ):ℝ)^3 / (Fintype.card Digest64:ℝ) +
      2 * (Nv:ℝ) / Fintype.card Z := by
  have cap : 0 < sys.fri.maxLogArity := Nat.lt_trans (by decide) ad.multi
  have hg : (1/2:ℝ)^sys.fri.logBlowup < s.theta^2 := by rw [ad.1];exact s.gap
  have hl : (s.theta - (1/2:ℝ)^sys.fri.logBlowup) /
      (s.theta^2 - (1/2:ℝ)^sys.fri.logBlowup) < ((10:ℕ):ℝ) + 1 := by
    rw [ad.1];exact s.list
  have np : 0 ≤ allowance := by unfold allowance;positivity
  have cert := step ad degree (le_refl 32) (le_refl (sys.fri.numQueries+1)) (le_refl 32)
  have h := stdQro_verifyBatchPinned_uncond_of_pinPcsStep
    (projected output b) (encode sys b)
    (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt5 Digest64 Fp5Model
      32 (sys.fri.numQueries+1) 32 (steps b) (chunks sys b) (rows sys))
    (fun _ z => ((FractionLE.eq z).comap hash).mono_left
      fun _ h => Option.some.inj h)
    (fun _ _ _ => rfl) (fun _ _ h => h.comap coins)
    init starkModel sys s.theta b.toBounds true (fun _ => cap) v
    (pinPcsMulti starkModel sys s.theta)
    (fun _ _ p => p) (fun _ => True) key.decode key.index key.plain
    Fp5Model.two_ne_zero key.main key.fixed key.height
    s.theta_range.1 s.theta_range.2 hg hl np (le_refl 32)
    cert (Budget.round budget) np op blank hop A.unitary A.norm (Q+1) Nv cost
    (fun state => attempt state.2.2)
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness init starkModel sys s.theta l f a)
  rw [Qrom.extra_query]
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    measProb_mono (fun z bad => ?_) _) (by positivity)
  rw [projected_eq]
  exact ⟨bad.1,bad.2.1,True.intro,in_domain sys b init cap key.fixed bad,bad.2.2⟩

end Project

variable {W : Type} [Fintype W] (init : Digest64)
  (attempt : W → Attempt) (A : Qrom.Prover (X sys b) (Y sys) W)
  (op : Y sys → Equiv.Perm (Y sys)) (blank : Y sys)
  (hop : ∀ u, op u blank = u) (Q Nv : ℕ)
  (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)
  (budget : Budget.check sys b = true) (key : Conditions v sys b)
  (cost : calls sys b ≤ Nv)

include hop ad degree budget key cost

theorem full :
    Qrom.probability A op Q (fun w H => forged sys b init (attempt w) H) ≤
      32 * ((Q+1+Nv:ℕ):ℝ)^2 * allowance +
      96 * ((Q+1+Nv:ℕ):ℝ)^3 / (Fintype.card Digest64:ℝ) +
      2 * (Nv:ℝ) / Fintype.card (Y sys) := by
  exact project v (fun a => a) Balanced.fst Balanced.snd init attempt A op blank hop
    Q Nv ad degree budget key cost

theorem witness (range : Q+1+Nv ≤ 2^128) :
    Qrom.probability A op Q (fun w H => forged sys b init (attempt w) H) ≤
      193/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 :=
  (full v init attempt A op blank hop Q Nv ad degree budget key cost).trans
    (price sys Q Nv range)

end Cryptix.CertiAkita.V7.Sponge
