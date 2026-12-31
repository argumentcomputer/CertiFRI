import CryptixProofs.CertiAkita.V7Profile
import CryptixProofs.CertiAkita.V7SampleWords
import CryptixProofs.CertiFRI.Qrom.ConcreteBridge

/-!
# Pinned v7 on the finite standard sponge oracle

Use the CertiFRI bounded sponge and Merkle domain over the actual
degree-five extension, challenge widths and digest size. This oracle
answers each squeeze with an independent tensor answer. Physical v7
BLAKE2b buffering and its eight-way Merkle codec require a separate
realization argument.
-/

noncomputable section
set_option exponentiation.threshold 512
namespace Cryptix.CertiAkita.V7.Sponge

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Qrom

open scoped Classical

scoped instance extFinite : Fintype GoldilocksExt5 :=
  Fintype.ofEquiv Fp5Model V7Sample.model.symm

abbrev Attempt := PAttemptPruned Goldilocks GoldilocksExt5 Digest64

variable (sys : System5) (b : BatchBounds)

abbrev steps := pinnedSpongeMaxSteps b.toBounds 32
abbrev chunks := pinnedSpongeChunkMax sys b.toBounds 5 32
abbrev rows := pinnedSpongeRowMax sys 5 5
abbrev X := BoundedSpongeQuery Goldilocks GoldilocksExt5 Digest64 Fp5Model
  (steps b) (chunks sys b) (rows sys)
abbrev Y := ConcreteSpongeAns Digest64 Fp5Model 32 (sys.fri.numQueries+1) 32

abbrev bridge := concreteSpongeBridge Goldilocks GoldilocksExt5 Digest64 Fp5Model
  32 (sys.fri.numQueries+1) 32 (steps b) (chunks sys b) (rows sys)

abbrev encode := concreteEncQuery Goldilocks GoldilocksExt5 Digest64 Fp5Model
  (steps b) (chunks sys b) (rows sys)

abbrev oracle (H : X sys b → Y sys) := (bridge sys b).oracleOf (encode sys b) H

def calls := b.toBounds.shards * shardQueriesPinnedSponge sys b.toBounds 32

variable (s : Schedule) (init : Digest64)

def forged (a : Attempt) (H : X sys b → Y sys) :=
  batchPinnedPrunedSpongeAccepts init starkModel sys true (oracle sys b H) a = true ∧
    BatchCoveredPinned sys b.toBounds a ∧ ¬ BatchHasWitness starkModel sys a

/-- Membership of every query in the bounded domain follows from
acceptance and the batch limits, including the row-width constraints. -/
theorem in_domain {a : Attempt} {H : X sys b → Y sys}
    (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (bad : forged sys b init a H) :
    CompInDomain (encode sys b) (batchComp init starkModel sys b.toBounds true a)
      (oracle sys b H) :=
  compInDomain_batchComp_of_accepts init starkModel sys b.toBounds true
    (fun _ => cap) fixed (oracle sys b H) a bad.1 bad.2.1

theorem answer_size : (2:ℕ)^512 ≤ Fintype.card (Y sys) := by
  let embed : Digest64 → Y sys := fun z => (z,(fun _ => 0),fun _ => 0)
  have inj : Function.Injective embed := fun _ _ h => congrArg Prod.fst h
  exact card_digest64.ge.trans (Fintype.card_le_of_injective _ inj)

theorem price_at {N : ℕ} (large : 2^512 ≤ N) (Q Nv : ℕ) (range : Q+1+Nv ≤ 2^128) :
    32 * ((Q+1+Nv:ℕ):ℝ)^2 * allowance +
      96 * ((Q+1+Nv:ℕ):ℝ)^3 / (Fintype.card Digest64:ℝ) +
      2 * (Nv:ℝ) / N ≤
      193/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  let n : ℝ := ((Q+1+Nv:ℕ):ℝ)
  have h : n ≤ 2^128 := by unfold n;exact_mod_cast range
  have hn : 1 ≤ n := by unfold n;push_cast;linarith [Nat.cast_nonneg (α := ℝ) Q,Nat.cast_nonneg (α := ℝ) Nv]
  have hnv : (Nv:ℝ) ≤ n := by unfold n;push_cast;linarith [Nat.cast_nonneg (α := ℝ) Q]
  have hcube : n^3 ≤ n^2 * 2^128 := by
    rw [pow_succ];exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hs : (2:ℝ)^512 ≤ N := by exact_mod_cast large
  rw [card_digest64,Nat.cast_pow,Nat.cast_ofNat,show Q+Nv+1 = Q+1+Nv by omega]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left
    (by positivity) (by positivity) hs)).trans ?_
  change 32 * n^2 * allowance + 96 * n^3 / 2^512 + 2 * (Nv:ℝ) / 2^512 ≤ _
  change _ ≤ 193/256 * (n / 2^128)^2
  have nv := hnv.trans (by nlinarith only [hn] : n ≤ n^2)
  unfold allowance
  linarith only [nv,hcube,sq_nonneg n]

theorem price (Q Nv : ℕ) (range : Q+1+Nv ≤ 2^128) :
    32 * ((Q+1+Nv:ℕ):ℝ)^2 * allowance +
      96 * ((Q+1+Nv:ℕ):ℝ)^3 / (Fintype.card Digest64:ℝ) +
      2 * (Nv:ℝ) / Fintype.card (Y sys) ≤
      193/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := price_at (answer_size sys) Q Nv range

end Cryptix.CertiAkita.V7.Sponge
