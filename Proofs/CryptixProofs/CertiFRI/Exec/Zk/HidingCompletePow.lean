import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTotalAssembly
import CryptixProofs.CertiFRI.P3.PowSearch

/-!
# A proof of work of the memoized prover fails with probability `(1 - 2 ^ -bits) ^ fuel`

The memoized check `powCheckMO bits fuel s` tries the candidates `0, …, fuel - 1`: each sends
the transcript query of `s` followed by the candidate, and the low `bits` bits of the first word
of the answer must vanish. From a state of the invariant `GoodS` (anchored in the log, not
exhausted), every candidate's query is fresh when it is sent: the anchor starts no transcript
query of the log, and the queries of the earlier candidates differ from it when the candidates
have distinct encodings (`GrindInv`, `cand_fresh`). A fresh answer passes with probability at
least `2 ^ -bits` (`fractionLE_fail`), so the search fails with probability at most
`(1 - 2 ^ -bits) ^ fuel`.

Of the three side conditions on the bound:

* a check from an exhausted state fails for every witness (`powCheckMO_exhausted`): the
  exhaustion is sticky. It is excluded by `GoodS`, whose failure the counted freshness of the
  zk chain bounds by the rejection-sampling terms `rejectProb` of the draws before the check
  (`prob_not_goodS_beta`, `epsD`); the check itself never exhausts
  (`powCheckMO_not_exhausted`);
* the candidates wrap modulo the order of Goldilocks: distinct encodings (`hdist`) hold for
  `fuel < Goldilocks.order`, the condition of the counted freshness (`fri_hpowF`);
* a candidate's query is not stale under `GoodS`: freshness is deterministic from the anchor,
  and the stale term is the failure of `GoodS`.

## Main results

* `prob_grindCheckMO_fail_le`, `prob_powCheckMO_fail_le`: the bound for one check from `GoodS`;
* `prob_withCount_powCheckMO_fail_le`: the same under `withCount`, as the chain composes it.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.DigestWords
open Cryptix.CertiFRI.P3.PowSearch (powPass fractionLE_fail failRate_nonneg)
open Cryptix.CertiFRI.Zk.HidingProver

variable {sep : DomainSep}

/-- **From an exhausted state the check fails**, whatever the oracle. -/
theorem powCheckMO_exhausted {bits fuel : ℕ} {s : ChallengerState} (hex : s.exhausted = true) :
    powCheckMO sep bits fuel s = .pure (Goldilocks.ofNat 0, false, s) := by
  unfold powCheckMO
  simp [hex]

/-- **The search fails with probability at most `(1 - 2 ^ -bits) ^ fuel`** while every query of
the log that starts with the anchor `A` is the query of an earlier candidate. -/
theorem prob_grindCheckMO_fail_le {bits : ℕ} (hb : bits ≤ 64) {s : ChallengerState}
    {A : List UInt8} (hA : A <+: bl s.input) {F : ℕ}
    (hdist : ∀ v v', v ≤ F → v' ≤ F → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns), w + fuel ≤ F →
      GrindInv sep s A w l →
      prob (fun r _ => r.2.1 = false) (grindCheckMO sep bits fuel w first s) l ≤
        (1 - 1 / 2 ^ bits) ^ fuel
  | 0, _, _, _, _, _ => by
    rw [pow_zero]
    exact prob_le_one _ _ _
  | fuel + 1, w, first, l, hw, hg => by
    have hx := cand_fresh hg hA (show w ≤ F by omega) hdist
    show prob _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
      else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s) l ≤ _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind,
      prob_queryBind_of_fresh hx]
    have hcard : (0 : ℝ) < Fintype.card Digest := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard]
    have hterm : ∀ d : Digest,
        prob (fun (r : Goldilocks × Bool × ChallengerState) _ => r.2.1 = false)
          ((OracleComp.pure ((readWords d 0).toNat % 2 ^ bits, wordsState d 1)).bind fun p =>
            if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
            else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s)
          (l ++ [⟨sep.transcriptInput (s.observe3 (.base (Goldilocks.ofNat w))).input, d⟩]) ≤
        (if ¬ powPass bits d then (1 : ℝ) else 0) * (1 - 1 / 2 ^ bits) ^ fuel := by
      intro d
      rw [OracleComp.pure_bind]
      by_cases h : powPass bits d
      · have h' : (readWords d 0).toNat % 2 ^ bits = 0 := h
        simp only [h', h, ↓reduceIte, not_true_eq_false, zero_mul]
        refine le_of_eq (prob_eq_zero_of_outcome fun r l' ho hr => ?_)
        obtain ⟨rfl, -⟩ := ho
        exact absurd hr (by simp [wordsState])
      · have h' : ¬ (readWords d 0).toNat % 2 ^ bits = 0 := h
        simp only [h', h, ↓reduceIte, not_false_eq_true, one_mul]
        refine prob_grindCheckMO_fail_le hb hA hdist fuel (w + 1) _ _ (by omega) ?_
        intro e he P hP hAP
        rcases List.mem_append.mp he with he | he
        · obtain ⟨v, hv, hPv⟩ := hg e he P hP hAP
          exact ⟨v, by omega, hPv⟩
        · rw [List.mem_singleton] at he
          subst he
          exact ⟨w, by omega, (congrArg DomainSep.KeyedInput.payload hP).symm⟩
    calc (∑ d : Digest, prob (fun (r : Goldilocks × Bool × ChallengerState) _ => r.2.1 = false)
            ((OracleComp.pure ((readWords d 0).toNat % 2 ^ bits, wordsState d 1)).bind fun p =>
              if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
              else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s)
            (l ++ [⟨sep.transcriptInput (s.observe3 (.base (Goldilocks.ofNat w))).input, d⟩]))
        ≤ ∑ d : Digest, (if ¬ powPass bits d then (1 : ℝ) else 0) *
            (1 - 1 / 2 ^ bits) ^ fuel := Finset.sum_le_sum fun d _ => hterm d
      _ = (∑ d : Digest, if ¬ powPass bits d then (1 : ℝ) else 0) *
            (1 - 1 / 2 ^ bits) ^ fuel := by rw [Finset.sum_mul]
      _ ≤ ((1 - 1 / 2 ^ bits) * Fintype.card Digest) * (1 - 1 / 2 ^ bits) ^ fuel :=
          mul_le_mul_of_nonneg_right (fractionLE_fail hb).sum_ite_le
            (pow_nonneg (failRate_nonneg bits) _)
      _ = (1 - 1 / 2 ^ bits) ^ (fuel + 1) * Fintype.card Digest := by ring

/-- **A proof of work from `GoodS` fails with probability at most `(1 - 2 ^ -bits) ^ fuel`**,
for `bits ≤ 64` and candidates `0, …, fuel` of distinct encodings. -/
theorem prob_powCheckMO_fail_le {bits fuel : ℕ} (hb : bits ≤ 64) {s : ChallengerState}
    {l : Log ByteAns} (hs : GoodS s l)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    prob (fun r _ => r.2.1 = false) (powCheckMO .v6ZkSingle bits fuel s) l ≤
      (1 - 1 / 2 ^ bits) ^ fuel := by
  obtain ⟨⟨A, hA, hu⟩, hex, -⟩ := hs
  unfold powCheckMO
  simp only [hex, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hb0
  · refine le_trans (le_of_eq (prob_eq_zero_of_outcome fun r l' ho hr => ?_))
      (pow_nonneg (failRate_nonneg bits) _)
    obtain ⟨rfl, -⟩ := ho
    exact absurd hr (by simp)
  · refine prob_grindCheckMO_fail_le hb hA hdist fuel 0 none l (by omega) ?_
    intro e he P hP hAP
    exact absurd hAP (hu e he P hP)

/-- `prob_powCheckMO_fail_le` under `withCount`. -/
theorem prob_withCount_powCheckMO_fail_le {bits fuel : ℕ} (hb : bits ≤ 64) {s : ChallengerState}
    {l : Log ByteAns} (hs : GoodS s l)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    prob (fun r _ => r.1.2.1 = false) (withCount (powCheckMO .v6ZkSingle bits fuel s)) l ≤
      (1 - 1 / 2 ^ bits) ^ fuel :=
  (prob_withCount_fst (fun (r : Goldilocks × Bool × ChallengerState) _ => r.2.1 = false) _ _
    ).trans_le (prob_powCheckMO_fail_le hb hs hdist)

end Cryptix.CertiFRI.Zk.WholeProof
