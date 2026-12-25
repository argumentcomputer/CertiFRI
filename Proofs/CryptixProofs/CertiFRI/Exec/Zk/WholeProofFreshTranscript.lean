import CryptixProofs.CertiFRI.P3.ByteZkStreamFresh
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshFriPhase

/-!
# The transcript samples of the memoized prover, along its run

The invariants of `P3/ByteZkStreamFresh.lean` carried along the honest run, for the counted
freshness of the memoized prover (`nfP`, `withCount`).

* `qBnd N m = N (m + N + 1) / 2^256`: the bound of a sample of at most `N` queries from a log of
  `m` entries (`nfP_le_of_det`, `prob_not_det_le`).
* `prob_withCount_fst`: an event of the result has the same probability under `withCount c`.
* Salted commitments keep `Anch`, `Hs`, `AE`, `HE` (`Anch.of_commit` and the like): they make no
  transcript query.
* `hβγ_holds`: the lookup challenges after the stage-1 commitment are fresh at
  `qBnd (2 extQ) (|l₀| + treeQ h)` after **every** outcome, for a starting log without transcript
  queries (a key-generation log).
* The end-state bounds, each for the outcomes of `withCount` of the sample:
  - `prob_not_AE_sampleExt3O`, `prob_not_AE_lookup`, `prob_not_AE_scheduleO`,
    `prob_not_AE_powCheckMO`: from a start in `HE` (resp. `AE`), the end state is in `AE` except
    with probability `qBnd N m`;
  - `prob_not_good_sampleExt3O`, `prob_not_good_lookup`: from a start that hashes next with a
    fresh query and is not exhausted, the end state is anchored and not exhausted except with
    probability `epsD m` (resp. `epsD m + epsD (m + extQ)`);
  - `prob_scheduleO_exhausted_le`: the exhaustion of a schedule from such a start.
* Exhaustion of a draw after a proof of work: the check leaves its start or the three other
  words of an answer (`powCheckMO_state`); from such a state with a fresh query a draw exhausts
  with probability at most `3 · rejectProb 253 + N₃ (m + N₃) / 2^256`
  (`prob_ext3_exhausted_le'`, from `idealW_ext3W_le`: with at most three given words, rejection
  sampling fails only if all of its other words are rejected).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

attribute [local irreducible] Digest.toBytes

/-! ## The bound of a sample -/

section Bound

/-- `N (m + N + 1) / 2^256`. -/
noncomputable def qBnd (N m : ℕ) : ℝ := (N : ℝ) * (((m + N + 1 : ℕ) : ℝ) / 2 ^ 256)

theorem qBnd_nonneg (N m : ℕ) : 0 ≤ qBnd N m :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))

theorem qBnd_mono {N m m' : ℕ} (h : m ≤ m') : qBnd N m ≤ qBnd N m' :=
  mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast (show m + N + 1 ≤ m' + N + 1 by omega))
      (by norm_num)) (Nat.cast_nonneg _)

end Bound

/-! ## Counted runs -/

section Counted

variable {sep : DomainSep}

/-- An event of the result has the same probability under the counted run. -/
theorem prob_withCount_fst {α : Type} (E : α → Log ByteAns → Prop) (c : OracleComp ByteAns α)
    (l : Log ByteAns) :
    prob (fun r l' => E r.1 l') (withCount c) l = prob E c l := by
  conv_rhs => rw [← withCount_map_fst c]
  rw [prob_bind_pure]

theorem OnlyKeys.withCount {P : DomainSep.KeyedInput → Prop} {α : Type}
    {c : OracleComp ByteAns α} (hc : OnlyKeys P c) : OnlyKeys P (withCount c) := by
  induction c with
  | pure a => trivial
  | queryBind x k ih => exact ⟨hc.1, fun y => (ih y (hc.2 y)).bind fun _ => trivial⟩

/-- **A `Det` sample ends in `Q`**, on the outcomes of its counted run, except with probability
`qBnd N m`. -/
theorem prob_not_Q_withCount_le {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {Q : α → Log ByteAns → Prop} (hd : Det sep c l Q) {N : ℕ} (hN : c.QueryBound N) :
    prob (fun r l' => ¬ Q r.1 l') (withCount c) l ≤ qBnd N l.length :=
  (prob_mono (fun _ _ h => Or.inr h) _ _).trans (prob_not_det_le hd hN)

end Counted

/-! ## Commitments keep the invariants -/

section Commit

variable {sep : DomainSep} {α : Type} {c : OracleComp ByteAns α} {l l' : Log ByteAns} {a : α × ℕ}
  {s : ChallengerState}

theorem Anch.of_commit (h : Anch sep s l) (hc : OnlyKeys (NonT sep) c)
    (ho : Outcome (withCount c) l a l') : Anch sep s l' :=
  h.of_onlyKeys hc.withCount ho

theorem Hs.of_commit (h : Hs sep s l) (hc : OnlyKeys (NonT sep) c)
    (ho : Outcome (withCount c) l a l') : Hs sep s l' :=
  Or.imp (fun hA => hA.of_commit hc ho)
    (fun hf => ⟨hf.1, (dlookup_transcript_of_onlyKeys hc.withCount ho _).trans hf.2⟩) h

theorem AE.of_commit (h : AE sep s l) (hc : OnlyKeys (NonT sep) c)
    (ho : Outcome (withCount c) l a l') : AE sep s l' :=
  Or.imp (fun hA => hA.of_commit hc ho) id h

theorem HE.of_commit (h : HE sep s l) (hc : OnlyKeys (NonT sep) c)
    (ho : Outcome (withCount c) l a l') : HE sep s l' :=
  Or.imp (fun hA => Hs.of_commit hA hc ho) id h

theorem AE.obs3 {l : Log ByteAns} :
    ∀ (os : List (Observation Goldilocks Ext Digest)) {s : ChallengerState}, AE sep s l →
      AE sep (obs3 s os) l
  | [], _, h => h
  | o :: os, _, h => AE.obs3 os (h.observe3 o)

theorem len_observe_digest (s : ChallengerState) (d : Digest) :
    32 ≤ (bl (s.observe3 (.digest d)).input).length := by
  show 32 ≤ (bl (s.input ++ d.toBytes)).length
  rw [bl_append, List.length_append, ByteZk.bl_digest_length]
  omega

end Commit

/-! ## The first transcript sample -/

section First

variable {nF H L : ℕ}

/-- **The lookup challenges are fresh after every stage-1 commitment**, from a log with no
transcript query: the commitment adds none, so the first transcript input is anchored by itself. -/
theorem hβγ_holds (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (l₀ : Log ByteAns)
    {h LS NN : ℕ} (hT : StarkTreesOk alg H L h LS NN)
    (hl₀ : ∀ e ∈ l₀, NonT .v6ZkSingle e.1) :
    ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      nfP (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims))) l₁ ≤
        qBnd (2 * extQ) (l₀.length + treeQ h) := by
  intro σ0 p l₁ ho
  have hq := qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
    hT.stage1.height
  have hlen := ho.length_le (queryBound_withCount _ hq)
  obtain ⟨t, rfl, ht⟩ := (onlyKeys_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
    (saltsOf σ0).stage1).withCount.outcome ho
  have hA : Anch .v6ZkSingle
      (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)) (l₀ ++ t) := by
    refine ⟨_, List.prefix_rfl, fun e he P hP => absurd hP ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hl₀ e he P
    · exact ht e he P
  exact (nfP_lookupChallengesO_le (Or.inl (Or.inl hA))).trans (qBnd_mono hlen)

end First

/-! ## The end states of the samples -/

section Ends

variable {sep : DomainSep} {s : ChallengerState} {l : Log ByteAns}

theorem prob_not_AE_sampleExt3O (h : HE sep s l) :
    prob (fun r l' => ¬ AE sep r.1.2 l') (withCount (sampleExt3O sep s)) l ≤
      qBnd extQ l.length :=
  prob_not_Q_withCount_le (det_sampleExt3O h) (qb_sampleExt3O sep s)

theorem prob_not_AE_lookup (h : HE sep s l) :
    prob (fun r l' => ¬ AE sep r.1.2.2 l') (withCount (lookupChallengesO sep s)) l ≤
      qBnd (2 * extQ) l.length :=
  prob_not_Q_withCount_le (det_lookupChallengesO h) (qb_lookupChallengesO sep s)

theorem prob_not_AE_scheduleO {mw : ℕ} (mo : ℕ) (hk : 1 ≤ Fri.tensorNumChallenges mw)
    (h : HE sep s l) :
    prob (fun r l' => ¬ AE sep r.1.2 l') (withCount (scheduleO sep s mw mo)) l ≤
      qBnd ((Fri.tensorNumChallenges mw + Fri.tensorNumChallenges mo) * extQ) l.length :=
  prob_not_Q_withCount_le (det_scheduleO mo hk h) (qb_scheduleO sep s mw mo)

theorem prob_not_AE_powCheckMO (bits fuel : ℕ) (h : AE sep s l)
    (h32 : 32 ≤ (bl s.input).length)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    prob (fun r l' => ¬ AE sep r.1.2.2 l') (withCount (powCheckMO sep bits fuel s)) l ≤
      qBnd (8 * fuel + 8) l.length :=
  prob_not_Q_withCount_le (det_powCheckMO bits fuel h h32 hdist)
    (qb_powCheckMO_fresh sep bits fuel s)

/-- From a state that hashes next with a fresh query and is not exhausted, a draw ends anchored
and not exhausted except with probability `epsD m`. -/
theorem prob_not_good_sampleExt3O (hout : s.output = []) (hex : s.exhausted = false)
    (hK : l.dlookup (sep.transcriptInput s.input) = none) :
    prob (fun r l' => ¬ (Anch sep r.1.2 l' ∧ r.1.2.exhausted = false))
      (withCount (sampleExt3O sep s)) l ≤ epsD l.length := by
  exact (prob_withCount_fst (fun (r : GoldilocksExt3 × ChallengerState) l' =>
    ¬ (Anch sep r.2 l' ∧ r.2.exhausted = false)) _ _).trans_le
    (prob_draw_bad_le sep hout hex hK)

theorem prob_not_good_lookup (hout : s.output = []) (hex : s.exhausted = false)
    (hK : l.dlookup (sep.transcriptInput s.input) = none) :
    prob (fun r l' => ¬ (Anch sep r.1.2.2 l' ∧ r.1.2.2.exhausted = false))
      (withCount (lookupChallengesO sep s)) l ≤ epsD l.length + epsD (l.length + extQ) := by
  exact (prob_withCount_fst (fun (r : GoldilocksExt3 × GoldilocksExt3 × ChallengerState) l' =>
    ¬ (Anch sep r.2.2 l' ∧ r.2.2.exhausted = false)) _ _).trans_le
    (prob_lookup_bad_le sep hout hex hK)

open ChallengerUniform DecodeZk in
/-- **A schedule exhausts** with probability at most
`3 (k + 2 + c₂) rejectProb 256 + (k + 2 + c₂) N₃ (m + (k + 2 + c₂) N₃) / 2^256`, for `k + 2`
column and `c₂` opening draws, from a state that hashes next with a fresh query. -/
theorem prob_scheduleO_exhausted_le (mw mo k : ℕ) (hk : Fri.tensorNumChallenges mw = k + 2)
    (hout : s.output = []) (hex : s.exhausted = false)
    (hx : l.dlookup (DomainSep.v6ZkSingle.transcriptInput s.input) = none) :
    prob (fun sched _ => sched.2.exhausted = true) (scheduleO .v6ZkSingle s mw mo) l ≤
      3 * ((k + 2 + Fri.tensorNumChallenges mo : ℕ) : ℝ) *
          rejectProb ChallengerState.rejectionFuel +
        (((k + 2 + Fri.tensorNumChallenges mo) * N3 : ℕ) : ℝ) *
          (l.length + (((k + 2 + Fri.tensorNumChallenges mo) * N3 : ℕ) : ℝ)) / 2 ^ 256 := by
  set c2 := Fri.tensorNumChallenges mo with hc2
  let ψ : (Fp3Model × Fp3Model) × (Fin c2 → Fp3Model) → ℝ := fun _ => 0
  have hp : prob (fun sched _ => sched.2.exhausted = true) (scheduleO .v6ZkSingle s mw mo) l ≤
      expect (fun sched _ => if sched.2.exhausted then 1 else ψ (schedSample c2 sched.1))
        (scheduleO .v6ZkSingle s mw mo) l := by
    unfold prob
    refine expect_mono (fun r _ => ?_) _ _
    by_cases h : r.2.exhausted = true <;> simp [h, ψ]
  refine hp.trans ?_
  rw [expect_scheduleO_test c2 s hex mw mo ψ l, hk]
  have hH0 : ∀ r : Option (List GoldilocksExt3 × List GoldilocksExt3),
      0 ≤ (match r with | none => 1 | some p => ψ (schedSampleL c2 p.1 p.2)) := fun r => by
    rcases r with _ | p
    · exact zero_le_one
    · exact le_rfl
  have hH1 : ∀ r : Option (List GoldilocksExt3 × List GoldilocksExt3),
      (match r with | none => 1 | some p => ψ (schedSampleL c2 p.1 p.2)) ≤ (1 : ℝ) :=
    fun r => by
      rcases r with _ | p
      · exact le_rfl
      · exact zero_le_one
  have hR : (schedW ChallengerState.rejectionFuel (k + 2) c2).Reads ((k + 2 + c2) * N3) :=
    (schedW_reads ChallengerState.rejectionFuel (k + 2) c2).mono
      (by unfold N3 ChallengerState.rejectionFuel; omega)
  have hc := (run_close .v6ZkSingle _ hH0 hH1 _ _ hR).1 s l hout hx
  have hi := ideal_schedW_le ChallengerState.rejectionFuel k c2 ψ (fun _ => le_rfl)
    (fun _ => zero_le_one)
  have hz : avg ψ = 0 := avg_const 0
  refine hc.trans ((add_le_add hi le_rfl).trans ?_)
  rw [hz]
  push_cast
  linarith

end Ends


/-! ## Exhaustion of a draw from a buffer of words -/

section Words

open WordProg ChallengerUniform DigestWords

/-- The expectation of `G` at the result and the given words left unread, the other words
uniform. -/
noncomputable def idealWR {α : Type} (G : α → List UInt64 → ℝ) :
    WordProg α → List UInt64 → ℝ
  | .done a, ws => G a ws
  | .read k, [] => avg fun w => idealWR G (k w) []
  | .read k, w :: ws => idealWR G (k w) ws

theorem idealW_bind {α β : Type} (F : β → ℝ) (f : α → WordProg β) :
    ∀ (p : WordProg α) (ws : List UInt64),
      idealW F (p.bind f) ws = idealWR (fun a rest => idealW F (f a) rest) p ws
  | .done _, _ => rfl
  | .read k, [] => by
    show avg (fun w => ideal F ((k w).bind f)) = avg fun w => idealWR _ (k w) []
    refine congrArg avg (funext fun w => ?_)
    rw [← idealW_nil F ((k w).bind f)]
    exact idealW_bind F f (k w) []
  | .read k, w :: ws => idealW_bind F f (k w) ws

theorem idealWR_nil {α : Type} (G : α → List UInt64 → ℝ) :
    ∀ p : WordProg α, idealWR G p [] = ideal (fun a => G a []) p
  | .done _ => rfl
  | .read k => by
    show avg (fun w => idealWR G (k w) []) = avg fun w => ideal _ (k w)
    exact congrArg avg (funext fun w => idealWR_nil G (k w))

theorem rejectProb_anti {m m' : ℕ} (h : m ≤ m') : rejectProb m' ≤ rejectProb m := by
  rw [rejectProb_eq, rejectProb_eq]
  have h0 : (0 : ℝ) ≤ rejectRate := by unfold rejectRate; norm_num
  have h1 : rejectRate ≤ (1 : ℝ) := by unfold rejectRate; norm_num
  exact pow_le_pow_of_le_one h0 h1 h

/-- **Rejection sampling fails with probability at most `rejectProb n`** over uniform words. -/
theorem ideal_rejW_le (g : Option Goldilocks → ℝ) {B : ℝ} (hN : g none ≤ 1)
    (hS : ∀ a, g (some a) ≤ B) (hB : 0 ≤ B) (n : ℕ) :
    ideal g (rejW n) ≤ rejectProb n + B := by
  rw [← expect_rejectM_eq_ideal g n 0 [] (fun _ _ => rfl)]
  have hpt : ∀ (r : Option (Goldilocks × ℕ)) (l : Log WordAns),
      g (r.map Prod.fst) ≤ DecodeZk.ind (r = none) + B := by
    intro r _
    rcases r with _ | ⟨a, i⟩
    · rw [ind_eq_one' rfl]
      show g none ≤ 1 + B
      linarith
    · rw [DecodeZk.ind_of_not (Option.some_ne_none _), zero_add]
      exact hS a
  refine (expect_mono hpt _ _).trans (le_of_eq ?_)
  rw [expect_add, expect_const, expect_ind_eq_prob (fun r => r = none),
    prob_rejectM_none n 0 [] fun _ _ => rfl]

/-- **Rejection sampling with given first words** fails with probability at most
`rejectProb (n - |ws|)` beyond them. -/
theorem idealWR_rejW_le {G : Option Goldilocks → List UInt64 → ℝ} {B : ℝ} {L : ℕ} (hB : 0 ≤ B)
    (hN : ∀ rest, rest.length ≤ L → G none rest ≤ 1)
    (hS : ∀ a rest, rest.length ≤ L → G (some a) rest ≤ B) :
    ∀ (n : ℕ) (ws : List UInt64), ws.length ≤ L →
      idealWR G (rejW n) ws ≤ rejectProb (n - ws.length) + B
  | 0, ws, hws => by
    show G none ws ≤ _
    rw [Nat.zero_sub]
    have := hN ws hws
    show G none ws ≤ 1 + B
    linarith
  | n + 1, [], _ => by
    rw [idealWR_nil]
    exact ideal_rejW_le _ (hN [] (Nat.zero_le _)) (fun a => hS a [] (Nat.zero_le _)) hB (n + 1)
  | n + 1, w :: ws, hws => by
    have hws' : ws.length ≤ L := by simp at hws; omega
    show idealWR G (match Goldilocks.ofCanonical? w with
      | some a => WordProg.done (some a) | none => rejW n) ws ≤ _
    rw [List.length_cons, Nat.add_sub_add_right]
    cases hc : Goldilocks.ofCanonical? w with
    | some a =>
      have := rejectProb_nonneg (n - ws.length)
      have := hS a ws hws'
      show G (some a) ws ≤ _
      linarith
    | none => exact idealWR_rejW_le hB hN hS n ws hws'

/-- The failure indicator of an extension draw. -/
def failInd : Option GoldilocksExt3 → ℝ
  | none => 1
  | some _ => 0

/-- **An extension draw with given first words** fails with probability at most
`3 · rejectProb (n - |ws|)`. -/
theorem idealW_ext3W_le (n : ℕ) (ws : List UInt64) :
    idealW failInd (ext3W n) ws ≤ 3 * rejectProb (n - ws.length) := by
  have hR := rejectProb_nonneg (n - ws.length)
  have hanti : ∀ rest : List UInt64, rest.length ≤ ws.length →
      rejectProb (n - rest.length) ≤ rejectProb (n - ws.length) :=
    fun rest h => rejectProb_anti (by omega)
  unfold ext3W
  rw [idealW_bind]
  refine (idealWR_rejW_le (B := 2 * rejectProb (n - ws.length)) (L := ws.length) (by positivity)
    (fun _ _ => le_rfl) (fun c0 rest hr => ?_) n ws le_rfl).trans (by linarith)
  show idealW failInd ((rejW n).bind _) rest ≤ _
  rw [idealW_bind]
  refine (idealWR_rejW_le (B := rejectProb (n - ws.length)) (L := ws.length) hR
    (fun _ _ => le_rfl) (fun c1 rest' hr' => ?_) n rest hr).trans (by linarith [hanti rest hr])
  show idealW failInd ((rejW n).bind _) rest' ≤ _
  rw [idealW_bind]
  refine (idealWR_rejW_le (B := 0) (L := ws.length) le_rfl (fun _ _ => le_rfl)
    (fun c2 rest'' _ => le_of_eq rfl) n rest' hr').trans (by linarith [hanti rest' hr'])

theorem length_wordsFrom (d : Digest) (k : ℕ) : (wordsFrom d k).length = 4 - k := by
  simp [wordsFrom]

variable (sep : DomainSep)

/-- **A draw from a state that hashes next, or holds words of a digest, with a fresh query**
exhausts with probability at most `3 · rejectProb 253 + N₃ (m + N₃) / 2^256`. -/
theorem prob_ext3_exhausted_le' {s : ChallengerState} {l : Log ByteAns}
    (hshape : s.output = [] ∨ ∃ d k, 1 ≤ k ∧ k ≤ 4 ∧ s = wordsState d k)
    (hex : s.exhausted = false) (hK : l.dlookup (sep.transcriptInput s.input) = none) :
    prob (fun r _ => r.2.exhausted = true) (sampleExt3O sep s) l ≤
      3 * rejectProb (ChallengerState.rejectionFuel - 3) +
        (N3 : ℝ) * (l.length + N3) / 2 ^ 256 := by
  rcases hshape with hout | ⟨d, k, hk1, hk4, rfl⟩
  · have h := prob_ext3_exhausted_le sep hout hex hK
    have := rejectProb_anti (show ChallengerState.rejectionFuel - 3 ≤
      ChallengerState.rejectionFuel by omega)
    linarith
  · have hp : prob (fun r _ => r.2.exhausted = true) (sampleExt3O sep (wordsState d k)) l ≤
        expect (fun r _ => if r.2.exhausted then failInd none else failInd (some r.1))
          (sampleExt3O sep (wordsState d k)) l := by
      unfold prob
      refine expect_mono (fun r _ => ?_) _ _
      by_cases h : r.2.exhausted = true <;> simp [h, failInd]
    have hg0 : ∀ y, 0 ≤ failInd y := fun y => by rcases y <;> norm_num [failInd]
    have hg1 : ∀ y, failInd y ≤ 1 := fun y => by rcases y <;> norm_num [failInd]
    have hR : (ext3W ChallengerState.rejectionFuel).Reads N3 :=
      (ext3W_reads ChallengerState.rejectionFuel).mono (by unfold N3; omega)
    have hc := (run_close sep failInd hg0 hg1 _ _ hR).2 d k l hk1 hk4 hK
    have hi := idealW_ext3W_le ChallengerState.rejectionFuel (wordsFrom d k)
    rw [length_wordsFrom] at hi
    have ha := rejectProb_anti (show ChallengerState.rejectionFuel - 3 ≤
      ChallengerState.rejectionFuel - (4 - k) by omega)
    refine hp.trans ?_
    rw [expect_sampleExt3O_eq_run sep failInd _ l hex]
    refine hc.trans ?_
    linarith

/-- The state of a sample of words from a state that hashes next is the state with the other
three words of the answer. -/
theorem sampleBitsO_nil_state {s : ChallengerState} (hs : s.output = []) {bits : ℕ}
    {l l' : Log ByteAns} {p : ℕ × ChallengerState}
    (h : Outcome (sampleBitsO sep s bits) l p l') : ∃ d, p.2 = wordsState d 1 := by
  rw [sampleBitsO_nil hs] at h
  cases hx : l.dlookup (sep.transcriptInput s.input) with
  | some y =>
    rw [outcome_queryBind_of_lookup hx] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨y, rfl⟩
  | none =>
    rw [outcome_queryBind_of_fresh hx] at h
    obtain ⟨y, rfl, -⟩ := h
    exact ⟨y, rfl⟩

theorem grindCheckMO_state {bits : ℕ} {s : ChallengerState} :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l l' : Log ByteAns)
      (r : Goldilocks × Bool × ChallengerState),
      (∀ q, first = some q → ∃ d, q.2 = wordsState d 1) →
      Outcome (grindCheckMO sep bits fuel w first s) l r l' → ∃ d, r.2.2 = wordsState d 1
  | 0, _, none, l, l', r, _, h => by
    have h' : Outcome ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).bind
        fun p => .pure (Goldilocks.ofNat 0, !p.2.exhausted && (p.1 == 0), p.2)) l r l' := h
    obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h'
    obtain ⟨rfl, -⟩ := h₂
    exact sampleBitsO_nil_state sep (observe3_output _ _) h₁
  | 0, _, some q, _, _, r, hq, h => by
    obtain ⟨rfl, -⟩ := h
    exact hq q rfl
  | fuel + 1, w, first, l, l', r, hq, h => by
    have h' : Outcome ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind
        fun p => if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
          else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s) l r l' := h
    obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h'
    have hp := sampleBitsO_nil_state sep (observe3_output _ _) h₁
    by_cases hp0 : p.1 = 0
    · simp only [hp0, ↓reduceIte] at h₂
      obtain ⟨rfl, -⟩ := h₂
      exact hp
    · simp only [hp0, ↓reduceIte] at h₂
      refine grindCheckMO_state fuel (w + 1) _ l₁ l' r (fun q hq' => ?_) h₂
      cases first with
      | none =>
        obtain rfl := Option.some.inj hq'
        exact hp
      | some q0 =>
        obtain rfl := Option.some.inj hq'
        exact hq q0 rfl

/-- **The state after a proof-of-work check** is its start, or holds the three other words of
an answer. -/
theorem powCheckMO_state {bits fuel : ℕ} {s : ChallengerState} {l l' : Log ByteAns}
    {r : Goldilocks × Bool × ChallengerState} (h : Outcome (powCheckMO sep bits fuel s) l r l') :
    r.2.2 = s ∨ ∃ d, r.2.2 = wordsState d 1 := by
  unfold powCheckMO at h
  split_ifs at h
  · obtain ⟨rfl, -⟩ := h
    exact Or.inl rfl
  · obtain ⟨rfl, -⟩ := h
    exact Or.inl rfl
  · exact Or.inr (grindCheckMO_state sep fuel 0 none l l' r (fun q hq => by cases hq) h)

end Words

end Cryptix.CertiFRI.Zk.WholeProof
