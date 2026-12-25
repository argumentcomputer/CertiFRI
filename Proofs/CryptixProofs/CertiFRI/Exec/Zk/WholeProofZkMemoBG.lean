import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid

/-!
# The law of the stage-2 challenges `(β, γ)`

`StreamBGLaw` (`WholeProofHybrid.lean`) asks that `(β, γ)` of the stream run on `dummy` be close to
uniform in `Fp3Model × Fp3Model`. Along `lawZ`, the law of the `ζ` draw:

* `lawDraw`: an extension draw from a state that hashes next with a fresh transcript query and is
  not exhausted, from a log of at most `M` entries, is uniform up to `deltaZ M`
  (`ext3DrawClose`, `expect_ext3M_le`);
* `lawLookup`: the two draws of `lookupChallengesO` are jointly uniform up to
  `deltaZ M + deltaZ (M + extQ) + epsD M`: `β` by `lawDraw`; the draw of `β` ends anchored and
  not exhausted except with probability `epsD M` (`prob_draw_bad_le`), and then the draw of `γ`,
  after absorbing `β`, again hashes next with a fresh query;
* `streamBGLaw_of`: **`StreamBGLaw` at `deltaZ M1 + deltaZ (M1 + extQ) + epsD M1`**, for a dummy
  whose plain code makes at most `N ≤ B` queries and whose stage-1 commitment at most `M1`. The
  stream run is the lazily sampled challenge prefix (`expect_eq_avg_progRun`,
  `expect_runPrefix`); its first query of the transcript, after the stage-1 commitment, which
  queries no transcript input, is fresh.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.ChallengerUniform
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## One draw and the two lookup draws -/

section Draws

/-- **The law of one extension draw** from a state that hashes next with a fresh transcript
query and is not exhausted, from a log of at most `M` entries. -/
theorem lawDraw {M : ℕ} {s : ChallengerState} {l : Log ByteAns} (hout : s.output = [])
    (hex : s.exhausted = false)
    (hx : l.dlookup (DomainSep.v6ZkSingle.transcriptInput s.input) = none)
    (hlen : l.length ≤ M) (φ : Fp3Model → ℝ) (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    expect (fun z _ => φ (GoldilocksExt3.toModel z.1)) (sampleExt3O .v6ZkSingle s) l ≤
      avg φ + deltaZ M := by
  let g : Option GoldilocksExt3 → ℝ := fun r => match r with
    | none => 1 | some e => φ (GoldilocksExt3.toModel e)
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    rcases y with _ | e
    · exact zero_le_one
    · exact h0 _
  have hg1 : ∀ y, g y ≤ 1 := fun y => by
    rcases y with _ | e
    · exact le_rfl
    · exact h1 _
  have hpt : ∀ (z : GoldilocksExt3 × ChallengerState) (_ : Log ByteAns),
      φ (GoldilocksExt3.toModel z.1) ≤ (if z.2.exhausted then g none else g (some z.1)) := by
    intro z _
    split
    · exact h1 _
    · exact le_rfl
  refine (expect_mono hpt _ _).trans ?_
  have hd := ext3DrawClose DomainSep.v6ZkSingle s l hout hex hx g hg0 hg1
  have he := expect_ext3M_le GoldilocksExt3.toModel PinnedWalk.goldilocksExt3_toModel_injective
    DecodeZk.card_fp3Model_real φ h0 (fun r => g (r.map Prod.fst)) (fun _ _ => rfl) le_rfl
    ChallengerState.rejectionFuel 0 [] (fun _ _ => rfl)
  have hm : ((3 * ChallengerState.rejectionFuel : ℕ) : ℝ) *
      (l.length + (3 * ChallengerState.rejectionFuel : ℕ)) / 2 ^ 256 ≤
      (N3 : ℝ) * (M + N3) / 2 ^ 256 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h1 : (l.length : ℝ) ≤ M := by exact_mod_cast hlen
    have h2 : (0 : ℝ) ≤ ((3 * ChallengerState.rejectionFuel : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold N3
    exact mul_le_mul_of_nonneg_left (add_le_add_left h1 _) h2
  beta_reduce at hd
  unfold deltaZ
  linarith

/-- **The joint law of the two lookup draws.** -/
theorem lawLookup {M : ℕ} {s : ChallengerState} {l : Log ByteAns} (hout : s.output = [])
    (hex : s.exhausted = false)
    (hx : l.dlookup (DomainSep.v6ZkSingle.transcriptInput s.input) = none)
    (hlen : l.length ≤ M) (f : Fp3Model × Fp3Model → ℝ) (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∀ a, f a ≤ 1) :
    expect (fun lc _ => f (GoldilocksExt3.toModel lc.1, GoldilocksExt3.toModel lc.2.1))
        (lookupChallengesO .v6ZkSingle s) l ≤
      avg f + (deltaZ M + deltaZ (M + extQ) + epsD M) := by
  let F : Fp3Model → ℝ := fun b => avg fun c => f (b, c)
  have hF0 : ∀ b, 0 ≤ F b := fun b => le_avg_of_le fun c => h0 (b, c)
  have hF1 : ∀ b, F b ≤ 1 := fun b => avg_le_of_le fun c => h1 (b, c)
  have hz0 : 0 ≤ deltaZ (M + extQ) := deltaZ_nonneg _
  unfold lookupChallengesO
  rw [expect_bind]
  have inner : ∀ (b : GoldilocksExt3 × ChallengerState) (l' : Log ByteAns),
      Outcome (sampleExt3O .v6ZkSingle s) l b l' →
      expect (fun lc _ => f (GoldilocksExt3.toModel lc.1, GoldilocksExt3.toModel lc.2.1))
          ((sampleExt3O .v6ZkSingle (b.2.observe3 (.ext b.1))).bind fun g =>
            .pure (b.1, g.1, g.2.observe3 (.ext g.1))) l' ≤
        F (GoldilocksExt3.toModel b.1) + deltaZ (M + extQ) +
          DecodeZk.ind (¬ (Anch .v6ZkSingle b.2 l' ∧ b.2.exhausted = false)) := by
    intro b l' ho
    rw [expect_bind]
    simp only [expect_pure]
    by_cases hg : Anch .v6ZkSingle b.2 l' ∧ b.2.exhausted = false
    · rw [DecodeZk.ind_of_not (not_not.mpr hg), add_zero]
      have hl' := ho.length_le (qb_sampleExt3O .v6ZkSingle s)
      exact lawDraw (observe3_output _ _) (by rw [observe3_exhausted]; exact hg.2)
        (hg.1.observe3 _).fresh (by omega) (fun c => f (GoldilocksExt3.toModel b.1, c))
        (fun c => h0 _) (fun c => h1 _)
    · have hi : DecodeZk.ind (¬ (Anch .v6ZkSingle b.2 l' ∧ b.2.exhausted = false)) = 1 := by
        unfold DecodeZk.ind
        simp [hg]
      rw [hi]
      have := hF0 (GoldilocksExt3.toModel b.1)
      refine (expect_le_of_outcome fun g _ _ => h1 _).trans ?_
      linarith
  refine (expect_mono_of_outcome inner).trans ?_
  rw [expect_add, expect_add, expect_const]
  have hβ := lawDraw hout hex hx hlen F hF0 hF1
  have hbad : expect (fun b l' => DecodeZk.ind
      (¬ (Anch .v6ZkSingle b.2 l' ∧ b.2.exhausted = false))) (sampleExt3O .v6ZkSingle s) l ≤
      epsD M :=
    le_trans (le_of_eq rfl) ((prob_draw_bad_le .v6ZkSingle hout hex hx).trans (epsD_mono hlen))
  have hpair : avg F = avg f := (avg_prod f).symm
  rw [hpair] at hβ
  linarith

end Draws

/-! ## The stream run -/

section Stream

variable {nF H L : ℕ}

/-- **The law of `(β, γ)` of the stream run on `dummy`.** -/
theorem streamBGLaw_of (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) {N B M1 : ℕ}
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk dummy (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (h1 : ∀ salts : HidingSalts,
      (saltedCommitO .v6ZkSingle saltedEntriesBytes dummy.stage1 salts.stage1).QueryBound M1) :
    StreamBGLaw pk fuel dummy nF H L B (deltaZ M1 + deltaZ (M1 + extQ) + epsD M1) := by
  intro cl f hf0 hf1
  let F : RunChal → ℝ := fun c =>
    f (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma)
  rw [avg_prod]
  refine (avg_mono fun σ => ?_).trans (le_of_eq (avg_const _))
  have h := (expect_eq_avg_progRun
    (fun (_ : Wire.ZkShardProof) (P : Log ByteAns) =>
      F (runChalOf (logOracle P) pk dummy (saltsOf σ) cl fuel))
    (hidingSingleProofO pk dummy (saltsOf σ) cl fuel) N B (hQ cl σ) hNB []).symm
  refine le_of_eq_of_le h ?_
  simp only [runChalOf_eq_run]
  refine le_of_eq_of_le (expect_runPrefix _ (starkRunO pk dummy (saltsOf σ) cl)
    (fun sr => friOutO pk.pub.sys.fri dummy (saltsOf σ) sr.ch fuel
      (claimsOfRun pk.pub sr (dummy.opened sr.ch)) sr.state) rfl
    (fun p => F (chalOfPair p)) []) ?_
  change expect (fun p _ => F (chalOfPair p)) (chalPrefixO pk dummy (saltsOf σ) cl fuel) [] ≤ _
  rw [chalPrefixO_eq, expect_bind]
  have hrest : ∀ (x : PreZ) (l' : Log ByteAns),
      expect (fun p _ => F (chalOfPair p))
        ((sampleExt3O .v6ZkSingle (zStart x)).bind fun z =>
          (scheduleO .v6ZkSingle (sStart pk dummy x z) (mwOf pk dummy x z)
            (moOf pk dummy x z)).bind fun sched =>
            (friRestO pk.pub.sys.fri dummy (saltsOf σ) (mkSR dummy x z).ch fuel
              (clOf pk dummy x z) sched).bind fun fr => .pure (mkSR dummy x z, fr)) l' =
        f (GoldilocksExt3.toModel x.2.1.1, GoldilocksExt3.toModel x.2.1.2.1) := by
    intro x l'
    rw [← expect_const (f (GoldilocksExt3.toModel x.2.1.1, GoldilocksExt3.toModel x.2.1.2.1))
      ((sampleExt3O .v6ZkSingle (zStart x)).bind fun z =>
          (scheduleO .v6ZkSingle (sStart pk dummy x z) (mwOf pk dummy x z)
            (moOf pk dummy x z)).bind fun sched =>
            (friRestO pk.pub.sys.fri dummy (saltsOf σ) (mkSR dummy x z).ch fuel
              (clOf pk dummy x z) sched).bind fun fr => .pure (mkSR dummy x z, fr)) l']
    refine expect_congr_of_outcome fun p l'' hp => ?_
    obtain ⟨z, l₁, -, hp₁⟩ := outcome_bind.mp hp
    obtain ⟨sched, l₂, -, hp₂⟩ := outcome_bind.mp hp₁
    obtain ⟨fr, l₃, -, ⟨rfl, -⟩⟩ := outcome_bind.mp hp₂
    rfl
  simp only [hrest]
  unfold preZO
  rw [expect_bind]
  refine expect_le_of_outcome fun c1 l1 ho1 => ?_
  have hl1 := ho1.length_le (h1 (saltsOf σ))
  have hA : Anch .v6ZkSingle (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1 cl)) l1 :=
    ⟨_, List.prefix_rfl, unc_of_onlyKeys_nil (onlyKeys_saltedCommitO _ _ _ _) ho1 _⟩
  rw [expect_bind]
  have hlc : ∀ (lc : GoldilocksExt3 × GoldilocksExt3 × ChallengerState) (l2 : Log ByteAns),
      expect (fun x _ => f (GoldilocksExt3.toModel x.2.1.1, GoldilocksExt3.toModel x.2.1.2.1))
        ((saltedCommitO .v6ZkSingle saltedEntriesBytes (dummy.stage2 lc.1 lc.2.1)
          (saltsOf σ).stage2).bind fun c2 =>
          (sampleExt3O .v6ZkSingle
            (obs3 lc.2.2 (.digest c2 :: (dummy.accs lc.1 lc.2.1).toList.map .ext))).bind
            fun alpha =>
            (saltedCommitO .v6ZkSingle saltedEntriesBytes (dummy.quotient lc.1 lc.2.1 alpha.1)
              (saltsOf σ).quotient).bind fun c3 => .pure (c1, lc, c2, alpha, c3)) l2 =
        f (GoldilocksExt3.toModel lc.1, GoldilocksExt3.toModel lc.2.1) := by
    intro lc l2
    rw [← expect_const (f (GoldilocksExt3.toModel lc.1, GoldilocksExt3.toModel lc.2.1)) _ l2]
    refine expect_congr_of_outcome fun x l'' hx => ?_
    obtain ⟨c2, l₁, -, hx₁⟩ := outcome_bind.mp hx
    obtain ⟨alpha, l₂, -, hx₂⟩ := outcome_bind.mp hx₁
    obtain ⟨c3, l₃, -, ⟨rfl, -⟩⟩ := outcome_bind.mp hx₂
    rfl
  simp only [hlc]
  exact lawLookup (obs3_output_ne_nil (by simp [firstMsg]) _)
    (by rw [obs3_exhausted]; exact v6ZkSingleInit_exhausted _) hA.fresh
    (by simpa using hl1) f hf0 hf1

/-- **`StreamBGLaw` from the dimension bounds of the dummy**, at
`deltaZ (treeQ h) + deltaZ (treeQ h + extQ) + epsD (treeQ h)`. -/
theorem streamBGLaw_of_dims (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) {B h nR TS : ℕ}
    (hd : DimsLe pk dummy h nR TS) (hB : proverQ pk.pub.sys.fri.numQueries fuel h nR TS ≤ B) :
    StreamBGLaw pk fuel dummy nF H L B
      (deltaZ (treeQ h) + deltaZ (treeQ h + extQ) + epsD (treeQ h)) :=
  streamBGLaw_of pk fuel dummy (fun cl σ => qb_hidingSingleProofO hd (saltsOf σ) cl fuel) hB
    (fun salts => qb_saltedCommitO .v6ZkSingle saltedEntriesBytes dummy.stage1 salts.stage1
      hd.stage1)

end Stream

end Cryptix.CertiFRI.Zk.WholeProof
