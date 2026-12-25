import CryptixProofs.CertiFRI.P3.CompleteEndPow

/-!
# The unpinned honest run with its proof of work, from any start state and with any fork tags

`HonestRunPow.honestRunPowUC` starts from the state after the preamble of the batch
(`preambleState`) and runs shard `h` from the state after `β`, `γ` forked by absorbing the position
`observeNat h`. Here both are parameters:

* the start state `s₀`, from which `β` is sampled: any state with `exhausted = false` and an empty
  output buffer;
* the fork tag `tag : ℕ → List Obs`: shard `h` runs from the state after `β`, `γ` once `tag h` is
  absorbed (`shardStateWith`). The batch absorbs its position (`fun h => [observeNat h]`); a lone
  shard absorbs nothing (`fun _ => []`).

The ideal bound needs the forked shards to be separated (`TagSep`): the input of one shard is not
a prefix of anything hashed from another. It holds for the positions of at most `p` shards
(`tagSep_observeNat`) and for every tag when there is at most one shard (`tagSep_le_one`).

* `honestRunPowUCWith`: the run; `honestRunPowUC_eq_with`: the batch run is the instance at the
  preamble state with the positions as tags.
* `queryBound_honestRunPowUCWith`: at most `runQueries S + powQueriesU` queries.
* `honestRunPowUCWith_ideal`: the ideal bound `idealUnpinned + powCostU`, and
  `prob_false_honestRunPowUCWith_le` the probability of `false`.
* `run_honestRunPowUCWith`: a run against `GT` that returns `true` gives, under the challenger of
  `mix GM GT`, the good challenges at `β`, `γ` sampled from `s₀` and the points `ζ` of the tagged
  forks, and the proof of work at the opening call of every shard.
* `honestRunPowUCWith_end`: the three facts for the candidates `candsOf W`, as
  `verifyBytes_complete_end_pow` uses them.
-/

namespace Cryptix.CertiFRI.P3.HonestRunPow

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound
  HonestRunIdeal GoldilocksExt3 ChallengerUniform DigestWords PowSearch PowProgram Pw

/-! ## Forked states -/

/-- The state from which shard `h` is run, forked from `B` by absorbing `tag h`. -/
def shardStateWith (tag : ℕ → List Obs) (B : ChallengerState) (h : ℕ) : ChallengerState :=
  observeAll3 B (tag h)

theorem shardStateWith_input (tag : ℕ → List Obs) (B : ChallengerState) (h : ℕ) :
    ∃ Y : ByteArray, (shardStateWith tag B h).input = B.input ++ Y :=
  observeAll3_input (tag h) B

theorem shardStateWith_exhausted (tag : ℕ → List Obs) (B : ChallengerState) (h : ℕ) :
    (shardStateWith tag B h).exhausted = B.exhausted :=
  observeAll3_exhausted (tag h) B

theorem shardStateWith_output (tag : ℕ → List Obs) {B : ChallengerState} (hB : B.output = [])
    (h : ℕ) : (shardStateWith tag B h).output = [] :=
  observeAll3_output_nil (tag h) B hB

/-- With the positions as tags, the forked state is `shardState`. -/
theorem shardStateWith_observeNat (B : ChallengerState) (h : ℕ) :
    shardStateWith (fun h => [observeNat h]) B h = shardState B h :=
  rfl

/-- **The forked shards are separated**: for distinct shards `h ≠ h'` below `S`, the input of
shard `h'` is not a prefix of anything hashed from shard `h`. -/
def TagSep (tag : ℕ → List Obs) (S : ℕ) : Prop :=
  ∀ h h', h < S → h' < S → h ≠ h' → ∀ (B : ChallengerState) (X : ByteArray) (u : List UInt8),
    ¬ bl (shardStateWith tag B h').input <+: bl ((shardStateWith tag B h).input ++ X) ++ u

/-- The positions separate at most `p` shards. -/
theorem tagSep_observeNat {S : ℕ} (hS : S ≤ Goldilocks.order) :
    TagSep (fun h => [observeNat h]) S :=
  fun _ _ hh hh' hne B X u => shard_sep hS hh hh' hne B X u

/-- Every tag separates at most one shard. -/
theorem tagSep_le_one (tag : ℕ → List Obs) {S : ℕ} (hS : S ≤ 1) : TagSep tag S :=
  fun _ _ hh hh' hne => absurd (by omega) hne

/-! ## The run -/

section Run

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (key : Key)
  (bw : BatchWitness Goldilocks)

/-- The lookup challenges and the shards with their opening transcripts, from the state `s` from
which `β` is sampled, shard `h` forked by `tag h`. -/
noncomputable def lookupRestPowCWith (cands : List Goldilocks) (GM : DomainSep.KeyedInput → Digest)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (tag : ℕ → List Obs) (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × GoldilocksExt3 × List (GoldilocksExt3 × Bool)) :=
  (sampleExt3C s).bind fun b =>
    (sampleExt3C (ChallengerState.observe3 b.2 (.ext b.1))).bind fun g =>
      (listC (fun h => shardPowC cands
          (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
          (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
          (progOf b.1 g.1 h)
          (shardStateWith tag (ChallengerState.observe3 g.2 (.ext g.1)) h))
        (List.range bw.shards.size)).bind fun zs => .pure (b.1, g.1, zs)

theorem lookupRestPowC_eq_with (cands : List Goldilocks) (GM : DomainSep.KeyedInput → Digest)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (s : ChallengerState) :
    lookupRestPowC sys T bw cands GM progOf s =
      lookupRestPowCWith sys T bw cands GM progOf (fun h => [observeNat h]) s :=
  rfl

open Classical in
/-- **The unpinned honest run with its proof of work** over the transcript oracle, from the start
state `s₀`, shard `h` forked by `tag h`: `true` when the challenges are good and every opening
transcript succeeds. -/
noncomputable def honestRunPowUCWith (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs) (s₀ : ChallengerState) :
    OracleComp ByteAns Bool :=
  (lookupRestPowCWith sys T bw cands GM (fun β γ => shardProgU sys T bw P GM β γ) tag s₀).bind
    fun r => .pure (decide (ChallengesGoodU starkModel sys T bw
      (tupleOfU bw r.1 r.2.1 (r.2.2.map Prod.fst))) && r.2.2.all Prod.snd)

/-- The batch run is the instance at the preamble state with the positions as tags. -/
theorem honestRunPowUC_eq_with (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest) :
    honestRunPowUC sys T key bw P cands GM =
      honestRunPowUCWith sys T bw P cands GM (fun h => [observeNat h])
        (preambleState sys T key bw GM) :=
  rfl

end Run

/-! ## Query bound -/

section Queries

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

theorem queryBound_lookupRestPowCWith (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (q : ℕ → ℕ)
    (hq : ∀ β γ, ∀ h < bw.shards.size, ∀ α ζ, QB cands.length (progOf β γ h α ζ) (q h))
    (tag : ℕ → List Obs) (s : ChallengerState) :
    (lookupRestPowCWith sys T bw cands GM progOf tag s).QueryBound
      (extQueries * (2 + 2 * bw.shards.size) + ((List.range bw.shards.size).map q).sum) := by
  unfold lookupRestPowCWith
  have hl : ∀ b g : GoldilocksExt3 × ChallengerState, (listC (fun h => shardPowC cands
      (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
      (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
      (progOf b.1 g.1 h)
      (shardStateWith tag (ChallengerState.observe3 g.2 (.ext g.1)) h))
      (List.range bw.shards.size)).QueryBound
        (bw.shards.size * (2 * extQueries) + ((List.range bw.shards.size).map q).sum) := by
    intro b g
    rw [show bw.shards.size * (2 * extQueries) + ((List.range bw.shards.size).map q).sum =
        ((List.range bw.shards.size).map fun h => 2 * extQueries + q h).sum by
      rw [sum_map_add_const, List.length_range]]
    exact queryBound_listC_sum _ _ fun h hh =>
      queryBound_shardPowC cands _ _ _ _ (hq b.1 g.1 h (List.mem_range.mp hh))
  exact (QueryBound.bind (queryBound_sampleExt3C s) fun b =>
    QueryBound.bind (queryBound_sampleExt3C _) fun g =>
      QueryBound.bind (m := 0) (hl b g) fun _ => queryBound_pure _ _).mono
        (by unfold extQueries; omega)

/-- **The queries of the run**: at most `runQueries S + powQueriesU`. -/
theorem queryBound_honestRunPowUCWith (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs) (s₀ : ChallengerState)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true) :
    (honestRunPowUCWith sys T bw P cands GM tag s₀).QueryBound
      (runQueries bw.shards.size + powQueriesU sys bw cands.length P.multiArity) := by
  unfold honestRunPowUCWith
  have hq : ∀ (β γ : GoldilocksExt3), ∀ h < bw.shards.size, ∀ α ζ,
      QB cands.length (shardProgU sys T bw P GM β γ h α ζ)
        (friQueries cands.length P.multiArity sys.fri
          (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
            (bw.shardAt h).active (bw.shardAt h).logDegrees)) := by
    intro β γ h hh α ζ
    have := qb_pcsProg cands.length P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch GM))
      sys.fri (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) β γ α)
      (claimsOfU sys T (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ α ζ)
    rwa [claimShape_claimsOfU hrank hT hcommit _ (hw h hh)] at this
  exact (QueryBound.bind (m := 0) (queryBound_lookupRestPowCWith sys T bw cands GM _ _ hq tag _)
      fun _ => queryBound_pure _ _).mono (by unfold runQueries powQueriesU extQueries; omega)

end Queries

/-! ## The ideal bound -/

open Classical in
/-- **One shard with its opening transcript**, forked by a tag: `shard_step_pow` with the fork
`shardStateWith tag` and the separation `TagSep tag S` of the forks. -/
theorem shard_step_pow_with {γ' : Type} {S : ℕ} (tag : ℕ → List Obs) (hsep : TagSep tag S)
    (B : ChallengerState) (h : ℕ) (hs : List ℕ) (cands : List Goldilocks) (hnd : cands.Nodup)
    (msg : List Obs) (qt : GoldilocksExt3 → Digest)
    (prog : GoldilocksExt3 → GoldilocksExt3 → Pw Unit) {cost : ℝ}
    (hcost0 : 0 ≤ cost) (hcost : ∀ α ζ, eW id (rd (powRate cands.length) (prog α ζ)) ≤ cost)
    (Bad : Finset GoldilocksExt3) (R : ℝ) (hR : 0 ≤ R)
    (C : GoldilocksExt3 × Bool → OracleComp ByteAns γ') (E : γ' → Log ByteAns → Prop)
    (l : Log ByteAns) (hB : B.exhausted = false) (hBo : B.output = []) (hDP : DP B) (hh : h < S)
    (hlt : ∀ h' ∈ hs, h' < S) (hnot : h ∉ hs) (hfresh : FreshP l (shardStateWith tag B h).input)
    (hfresh' : ∀ h' ∈ hs, FreshP l (shardStateWith tag B h').input)
    (hC : ∀ z l₂, z ∉ Bad → (∀ h' ∈ hs, FreshP l₂ (shardStateWith tag B h').input) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (C (z, true)) l₂ ≤ R) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
        ((shardPowC cands msg qt prog (shardStateWith tag B h)).bind C) l ≤
      6 * rejE + accE * Bad.card + cost + R := by
  have hφ : ∀ b, 0 ≤ powRate cands.length b := powRate_nonneg _
  have hshB : (shardStateWith tag B h).exhausted = false := by
    rw [shardStateWith_exhausted]; exact hB
  have hαex : (observeAll3 (shardStateWith tag B h) msg).exhausted = false := by
    rw [observeAll3_exhausted]; exact hshB
  have hαo : (observeAll3 (shardStateWith tag B h) msg).output = [] :=
    observeAll3_output_nil _ _ (shardStateWith_output tag hBo h)
  have hαfr : Fr l (observeAll3 (shardStateWith tag B h) msg) := fr_observeAll3 hfresh msg
  let Q : ByteArray → Prop := fun P => ∃ h' ∈ hs, P = (shardStateWith tag B h').input
  have hαk : ∀ P, Q P → KP l (observeAll3 (shardStateWith tag B h) msg) P := by
    rintro P ⟨h', hh', rfl⟩
    obtain ⟨d₀, hd₀⟩ := hDP
    obtain ⟨X, hX⟩ := observeAll3_input msg (shardStateWith tag B h)
    obtain ⟨Y, hY⟩ := shardStateWith_input tag B h
    obtain ⟨Y', hY'⟩ := shardStateWith_input tag B h'
    have hne : h ≠ h' := fun e => hnot (e ▸ hh')
    refine ⟨hfresh' h' hh', d₀, ?_, .inr ⟨?_, fun u => ?_⟩⟩
    · rw [hY']; exact hd₀.trans (bl_prefix_append _ _)
    · rw [hX, hY, ByteArray.append_assoc]; exact hd₀.trans (bl_prefix_append _ _)
    · rw [hX]
      exact hsep h h' hh (hlt h' hh') hne B X u
  have hK : 0 ≤ accE * Bad.card + cost + R + 3 * rejE := by
    have := rejE_nonneg; have := accE_nonneg; positivity
  have hbound : accE * ∑ _c : GoldilocksExt3, (accE * Bad.card + cost + R + 3 * rejE) +
      3 * rejE ≤ 6 * rejE + accE * Bad.card + cost + R := by
    have := accE_mul_sum_add_le (fun _ => (0 : ℝ)) hK
    simp only [zero_add, Finset.sum_const_zero, mul_zero] at this
    linarith
  have hunfold : (shardPowC cands msg qt prog (shardStateWith tag B h)).bind C =
      (sampleExt3C (observeAll3 (shardStateWith tag B h) msg)).bind fun a =>
        (sampleExt3C (ChallengerState.observe3 a.2 (.digest (qt a.1)))).bind fun z =>
          (Pw.execP cands (prog a.1 z.1) z.2).bind fun o => C (z.1, o.isSome) := by
    simp only [shardPowC, bind_assoc, OracleComp.pure_bind]
  rw [hunfold]
  refine le_trans (prob_sampleExt3C_bind_le_sum _ l hαex hαo hαfr _ E
    (fun _ => accE * Bad.card + cost + R + 3 * rejE) (fun _ => hK) ?_) hbound
  intro a s₁ l₁ hout₁ hbad₁ hex₁ _ hfr₁ _
  obtain ⟨-, hk₁⟩ := sampleExt3C_keeps Q hout₁ hbad₁ hαex (pendOk_of_output_nil hαo) hαfr hαk
  obtain ⟨-, -, hkp₁, -⟩ := hk₁ hex₁
  have hζex : (ChallengerState.observe3 s₁ (.digest (qt a))).exhausted = false := by
    rw [observe3_exhausted]; exact hex₁
  have hζo : (ChallengerState.observe3 s₁ (.digest (qt a))).output = [] := observe3_output _ _
  have hζfr : Fr l₁ (ChallengerState.observe3 s₁ (.digest (qt a))) :=
    fr_observeAll3 hfr₁ [.digest (qt a)]
  have hζk : ∀ P, Q P → KP l₁ (ChallengerState.observe3 s₁ (.digest (qt a))) P :=
    fun P hP => kp_observeAll3 (hkp₁ P hP) [.digest (qt a)]
  let V : Option GoldilocksExt3 → Rd ℝ := fun o => match o with
    | none => Rd.done 1
    | some z => (rd (powRate cands.length) (prog a z)).bind
        fun x => Rd.done (x + ((if z ∈ Bad then 1 else 0) + R))
  have hV : ∀ o, RdPos (V o) := fun o => by
    rcases o with _ | z
    · exact zero_le_one
    · exact rdPos_bind_add (by split <;> linarith) _ (rdPos_rd hφ _)
  have hζ := prob_sampleExt3C_bind_le_id Q _ l₁ hζex (pendOk_of_output_nil hζo) hζfr hζk
    (fun z => (Pw.execP cands (prog a z.1) z.2).bind fun o => C (z.1, o.isSome)) E V hV
    (fun q => by rw [feed_done]; exact le_rfl) (fun z s₂ l₂ hbad₂ hex₂ hp₂ hfr₂ hk₂ => by
      show _ ≤ eW id (feed (pend s₂) ((rd (powRate cands.length) (prog a z)).bind
        fun x => Rd.done (x + ((if z ∈ Bad then 1 else 0) + R))))
      rw [eW_feed_bind_add]
      have hF := eW_id_nonneg (rdPos_feed _ (pend s₂) (rdPos_rd hφ (prog a z)))
      by_cases hz : z ∈ Bad
      · rw [ite_eq_left hz]
        have := prob_le_one (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
          ((Pw.execP cands (prog a z) s₂).bind fun o => C (z, o.isSome)) l₂
        linarith
      · rw [ite_eq_right hz, zero_add]
        exact prob_execP_bind_le Q cands hnd (fun o => C (z, o.isSome)) E hR
          (fun _ s' l' _ _ _ _ hk' => hC z l' hz fun h' hh' => (hk' _ ⟨h', hh', rfl⟩).1)
          (prog a z) s₂ l₂ hex₂ hp₂ hfr₂ hk₂)
  rw [pend_of_output_nil hζo, feed_nil, eW_bind] at hζ
  refine hζ.trans ?_
  refine (eW_ext3Rd_le (fun o => eW id (V o)) (fun z => eW_id_nonneg (hV (some z)))
    zero_le_one le_rfl _).trans ?_
  have hz : ∀ z : GoldilocksExt3, eW id (V (some z)) ≤
      (if z ∈ Bad then (1 : ℝ) else 0) + (cost + R) := fun z => by
    show eW id ((rd (powRate cands.length) (prog a z)).bind
      fun x => Rd.done (x + ((if z ∈ Bad then 1 else 0) + R))) ≤ _
    have e := eW_feed_bind_add ((if z ∈ Bad then 1 else 0) + R)
      (rd (powRate cands.length) (prog a z)) []
    rw [feed_nil, feed_nil] at e
    rw [e]
    linarith [hcost a z]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz z
  have h1 := accE_mul_sum_add_le (fun z => if z ∈ Bad then (1 : ℝ) else 0)
    (show 0 ≤ cost + R by linarith)
  have h2 : ∑ z : GoldilocksExt3, (if z ∈ Bad then (1 : ℝ) else 0) = Bad.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2] at h1
  have hA := accE_nonneg
  have h3 : accE * ∑ z : GoldilocksExt3, eW id (V (some z)) ≤
      accE * ∑ z : GoldilocksExt3, ((if z ∈ Bad then (1 : ℝ) else 0) + (cost + R)) :=
    mul_le_mul_of_nonneg_left hsum hA
  show accE * _ + 3 * rejE ≤ _
  linarith

section Shards

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

open Classical in
/-- **The shards with their opening transcripts, forked by a tag**: `prob_listC_pow_le` with the
fork `shardStateWith tag` and the separation `TagSep tag S`. -/
theorem prob_listC_pow_le_with (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs)
    (hsep : TagSep tag bw.shards.size) (B : ChallengerState) (β γ : GoldilocksExt3)
    (prog : ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit) (cost : ℕ → ℝ)
    (hcost0 : ∀ h, 0 ≤ cost h)
    (hcost : ∀ h < bw.shards.size, ∀ α ζ, eW id (rd (powRate cands.length) (prog h α ζ)) ≤ cost h)
    (Bad : ℕ → Finset GoldilocksExt3) (hB : B.exhausted = false) (hBo : B.output = [])
    (hDP : DP B) :
    ∀ (hs : List ℕ) (l : Log ByteAns), hs.Nodup → (∀ h ∈ hs, h < bw.shards.size) →
      (∀ h ∈ hs, FreshP l (shardStateWith tag B h).input) →
      prob (fun zs l' => ShardsBad Bad hs zs ∧ ¬ HasBad badQ l')
          (listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardStateWith tag B h)) hs) l ≤
        (hs.map fun h => 6 * rejE + accE * (Bad h).card + cost h).sum
  | [], l, _, _, _ => by
    show prob _ (OracleComp.pure []) l ≤ _
    rw [prob_pure, ite_eq_right (by simp [ShardsBad])]
    simp
  | h :: hs, l, hnd', hlt, hfresh => by
    have hnd'' := List.nodup_cons.mp hnd'
    have hRrest0 : 0 ≤ (hs.map fun h => 6 * rejE + accE * (Bad h).card + cost h).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
        have := rejE_nonneg
        have := accE_nonneg
        have := hcost0 h'
        positivity
    have hunfold : listC (fun h => shardPowC cands
          (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
          (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
          (prog h) (shardStateWith tag B h)) (h :: hs) =
        (shardPowC cands (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
          (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
          (prog h) (shardStateWith tag B h)).bind fun zb =>
          (listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardStateWith tag B h)) hs).bind fun bs => .pure (zb :: bs) := rfl
    rw [hunfold, List.map_cons, List.sum_cons]
    have hlt' := hlt h List.mem_cons_self
    refine le_trans (shard_step_pow_with tag hsep B h hs cands hnd _ _ (prog h) (hcost0 h)
      (hcost h hlt') (Bad h) _ hRrest0 (fun zb => (listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardStateWith tag B h)) hs).bind fun bs => .pure (zb :: bs))
      (fun zs _ => ShardsBad Bad (h :: hs) zs) l hB hBo hDP hlt'
      (fun h' hh' => hlt h' (List.mem_cons_of_mem _ hh')) hnd''.1
      (hfresh h List.mem_cons_self) (fun h' hh' => hfresh h' (List.mem_cons_of_mem _ hh')) ?_)
      (le_of_eq (by ring))
    intro z l₂ hz hf₂
    rw [prob_bind_pure]
    have hlist := prob_listC_pow_le_with cands hnd GM tag hsep B β γ prog cost hcost0 hcost Bad
      hB hBo hDP hs l₂ hnd''.2 (fun h' hh' => hlt h' (List.mem_cons_of_mem _ hh')) hf₂
    refine le_trans (prob_mono (fun bs l' hev => ?_) _ _) hlist
    refine ⟨?_, hev.2⟩
    rcases hev.1 with ⟨i, hi, hmem⟩ | hany
    · rcases i with _ | i
      · exact absurd hmem hz
      · simp only [List.length_cons] at hi
        exact .inl ⟨i, by omega, hmem⟩
    · right
      simpa using hany

open Classical in
/-- **After `γ`, with the opening transcripts, forked by a tag**: `prob_after_gamma_pow` with the
fork `shardStateWith tag`. -/
theorem prob_after_gamma_pow_with (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs) (hsep : TagSep tag bw.shards.size)
    (s₃ : ChallengerState) (l₃ : Log ByteAns)
    (β γ : GoldilocksExt3) (prog : ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (cost : ℕ → ℝ) (hcost0 : ∀ h, 0 ≤ cost h)
    (hcost : ∀ h < bw.shards.size, ∀ α ζ, eW id (rd (powRate cands.length) (prog h α ζ)) ≤ cost h)
    (Bad : ℕ → Finset GoldilocksExt3) (hex : s₃.exhausted = false) (hfr : Fr l₃ s₃) (hdp : DP s₃)
    (Good : List GoldilocksExt3 → Prop)
    (hgood : ∀ zs, ¬ Good zs → ∃ i < bw.shards.size, zs.getD i 0 ∈ Bad i) :
    prob (fun b l' => b = false ∧ ¬ HasBad badQ l')
        ((listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardStateWith tag (ChallengerState.observe3 s₃ (.ext γ)) h))
            (List.range bw.shards.size)).bind
          fun zs => .pure (decide (Good (zs.map Prod.fst)) && zs.all Prod.snd)) l₃ ≤
      ((List.range bw.shards.size).map fun h =>
        6 * rejE + accE * (Bad h).card + cost h).sum := by
  have hBex : (ChallengerState.observe3 s₃ (.ext γ)).exhausted = false := by
    rw [observe3_exhausted]; exact hex
  have hBdp : DP (ChallengerState.observe3 s₃ (.ext γ)) := dP_observeAll3 hdp [.ext γ]
  have hfB : Fr l₃ (ChallengerState.observe3 s₃ (.ext γ)) := fr_observeAll3 hfr [.ext γ]
  have hlist := prob_listC_pow_le_with sys T bw cands hnd GM tag hsep
    (ChallengerState.observe3 s₃ (.ext γ)) β γ prog cost hcost0 hcost Bad hBex
    (observe3_output _ _) hBdp (List.range bw.shards.size) l₃ List.nodup_range
    (fun h hh => List.mem_range.mp hh)
    fun h _ => freshP_of_prefix hfB (by
      obtain ⟨Y, hY⟩ := shardStateWith_input tag (ChallengerState.observe3 s₃ (.ext γ)) h
      rw [hY]; exact bl_prefix_append _ _)
  rw [prob_bind_pure]
  refine le_trans (prob_mono (fun zs l' hev => ?_) _ _) hlist
  refine ⟨?_, hev.2⟩
  have hf := hev.1
  rw [Bool.and_eq_false_iff] at hf
  rcases hf with hng | hall
  · left
    have hng' : ¬ Good (zs.map Prod.fst) := fun hg => by simp [hg] at hng
    obtain ⟨i, hi, hmem⟩ := hgood _ hng'
    have hr : (List.range bw.shards.size).getD i 0 = i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]
      rfl
    refine ⟨i, by rw [List.length_range]; exact hi, ?_⟩
    rw [hr]
    have e : (zs.map Prod.fst).getD i 0 = (zs.getD i (0, true)).1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases zs[i]? <;> rfl
    rw [← e]
    exact hmem
  · right
    rw [List.all_eq_not_any_not] at hall
    simpa using hall

end Shards

section Runs

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

open Classical in
/-- **The ideal bound of the unpinned honest run with its proof of work, from any start state and
with separated fork tags**: at most `idealUnpinned + powCostU`. -/
theorem honestRunPowUCWith_ideal (P : Profile) (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs) (s₀ : ChallengerState)
    (hs₀ : s₀.exhausted = false) (hs₀o : s₀.output = [])
    (hsep : TagSep tag bw.shards.size)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true) :
    HonestRunIdealBound (honestRunPowUCWith sys T bw P cands GM tag s₀)
      (idealUnpinned sys T bw + powCostU sys bw cands.length P.multiArity) := by
  have htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShape sys starkModel.extData.d (bw.shardAt h).active
        (bw.shardAt h).logDegrees) ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := fun h hh => by
    have hp := hpcs h hh
    simp only [pcsShapeOkU, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  let cost : ℕ → ℝ := fun h => friCost cands.length P.multiArity sys.fri
    (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees)
  have hcost0 : ∀ h, 0 ≤ cost h := fun h => friCost_nonneg _ _ _ _
  let items := (honestBatchItems starkModel sys T bw).map Prod.snd
  let iL : GoldilocksExt3 → GoldilocksExt3 → ℝ := fun b g =>
    if LookupBad items (starkModel.ext.toModel b) (starkModel.ext.toModel g) then 1 else 0
  let Bad := zetaBadSetU sys bw
  let Rsh := ((List.range bw.shards.size).map fun h =>
    6 * rejE + accE * (Bad h).card + cost h).sum
  have hi0 : ∀ z : GoldilocksExt3, (0 : ℝ) ≤ (fun _ => (0 : ℝ)) z := fun _ => le_rfl
  have hiL : ∀ b g, 0 ≤ iL b g := fun b g => by simp only [iL]; split <;> norm_num
  have hRsh : 0 ≤ Rsh := List.sum_nonneg fun x hx => by
    obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
    have := rejE_nonneg; have := accE_nonneg; have := hcost0 h'; positivity
  let f := fP (fun _ => 0) iL Rsh
  have hf : ∀ o, 0 ≤ f o := fP_nonneg hi0 hiL hRsh
  have hfeed1 : ∀ (q : List UInt64) (o : Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3)),
      feed q (Rd.done o) = Rd.done o := fun q o => by cases q <;> rfl
  have htail : eW f (feed (pend s₀) ((ext3Rd ChallengerState.rejectionFuel).bind vBU)) ≤
      idealUnpinned sys T bw + powCostU sys bw cands.length P.multiArity := by
    rw [pend_of_output_nil hs₀o, feed_nil]
    refine (eW_prefixU_le hiL hRsh).trans ?_
    have hL : ∑ b, ∑ g, iL b g ≤ (items.length : ℝ) * Fintype.card Fp3Model :=
      sum_lookupBad_le items
    have hR0 : ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum ≤
        6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size,
          (pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d) :
            ℝ) := shardBound_le bw Bad
      (fun h => pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d))
      (card_zetaBadSetU_le sys bw)
    have hsplit := shardsBound_split bw Bad cost
    have hpc : powCostU sys bw cands.length P.multiArity =
        ((List.range bw.shards.size).map cost).sum :=
      powCostU_eq_sum sys bw cands.length P.multiArity
    have hR' : Rsh - powCostU sys bw cands.length P.multiArity ≤
        6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size,
          (pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d) :
            ℝ) := by
      rw [hpc]
      simp only [Rsh]
      rw [hsplit]
      linarith
    have hc := closed_form_le (a0 := 0) (N0 := 0) le_rfl hL le_rfl (Nat.cast_nonneg _) hR'
      (Finset.sum_nonneg fun h _ => Nat.cast_nonneg _)
    unfold idealUnpinned rejectionTerm
    push_cast
    rw [add_div, Finset.sum_div]
    rw [Finset.sum_div] at hc
    have := rejE_nonneg
    have e : ChallengerUniform.rejectProb ChallengerState.rejectionFuel = rejE := rfl
    rw [e]
    simp only [mul_zero, zero_div, zero_add] at hc
    linarith
  unfold HonestRunIdealBound honestRunPowUCWith lookupRestPowCWith
  rw [OracleComp.bind_assoc]
  refine le_trans (prob_sampleExt3C_bind_le s₀ [] hs₀ (pendOk_of_output_nil hs₀o) (fr_nil _) _
    (fun b _ => b = false) vBU f hf (fun q => by cases q <;> exact le_rfl) ?_) htail
  intro cb s'' l'' _ _ hex' hpok' hfr' _
  have hγex : (ChallengerState.observe3 s'' (.ext cb)).exhausted = false := by
    rw [observe3_exhausted]; exact hex'
  have hγo : (ChallengerState.observe3 s'' (.ext cb)).output = [] := observe3_output _ _
  have hγfr : Fr l'' (ChallengerState.observe3 s'' (.ext cb)) := fr_observeAll3 hfr' [.ext cb]
  show prob _ (((sampleExt3C (ChallengerState.observe3 s'' (.ext cb))).bind _).bind _) l'' ≤
    eW f (feed (pend s'') (.absorb [.ext cb] ((ext3Rd ChallengerState.rejectionFuel).bind
      (vGU cb))))
  rw [eW_feed_absorb_cons, OracleComp.bind_assoc]
  have heq : eW f ((ext3Rd ChallengerState.rejectionFuel).bind (vGU cb)) =
      eW f (feed (pend (ChallengerState.observe3 s'' (.ext cb)))
        ((ext3Rd ChallengerState.rejectionFuel).bind (vGU cb))) := by
    rw [pend_of_output_nil hγo, feed_nil]
  rw [heq]
  refine prob_sampleExt3C_bind_le _ l'' hγex (pendOk_of_output_nil hγo) hγfr _ _ (vGU cb) f hf
    (fun q => by cases q <;> exact le_rfl) ?_
  intro cg s₃ l₃ _ _ hex₃ _ hfr₃ hdp₃
  rw [show vGU cb (some cg) = Rd.done (some (0, cb, cg)) from rfl, hfeed1]
  show _ ≤ (0 : ℝ) + iL cb cg + Rsh
  simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
  by_cases hb : LookupBad items (starkModel.ext.toModel cb) (starkModel.ext.toModel cg)
  · refine (prob_le_one _ _ _).trans ?_
    have : iL cb cg = 1 := by simp only [iL]; rw [ite_eq_left hb]
    linarith
  · refine le_trans ?_ (show Rsh ≤ 0 + iL cb cg + Rsh by linarith [hiL cb cg])
    refine prob_after_gamma_pow_with sys T bw cands hnd GM tag hsep s₃ l₃ cb cg
      (fun h => shardProgU sys T bw P GM cb cg h) cost hcost0 (fun h hh α ζ => ?_) Bad hex₃ hfr₃
      hdp₃ (fun zs => ChallengesGoodU starkModel sys T bw (tupleOfU bw cb cg zs))
      fun zs hng => ?_
    · have := eW_rd_pcsProg_le cands.length P.multiArity
        (HonestMmcs.pruned (ext3HasherOf .v6Batch GM)) sys.fri
        (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) cb cg α)
        (claimsOfU sys T (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) cb cg α ζ)
      rwa [claimShape_claimsOfU hrank hT hcommit _ (hw h hh)] at this
    · have hbad := mt (challengesGoodU_of_not_bad starkModel sys T bw htwo _) hng
      rw [not_not] at hbad
      rcases hbad with hb0 | hbl | ⟨h, hbz⟩
      · exact hb0.elim
      · exact absurd hbl hb
      · refine ⟨h.val, h.isLt, ?_⟩
        simp only [Bad, zetaBadSetU, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbz

/-- **The run returns `false` with probability at most `idealUnpinned + powCostU` plus the
collision bound of its queries.** -/
theorem prob_false_honestRunPowUCWith_le (P : Profile) (cands : List Goldilocks)
    (hnd : cands.Nodup) (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs)
    (s₀ : ChallengerState) (hs₀ : s₀.exhausted = false) (hs₀o : s₀.output = [])
    (hsep : TagSep tag bw.shards.size)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true) :
    prob (fun b _ => b = false) (honestRunPowUCWith sys T bw P cands GM tag s₀) [] ≤
      idealUnpinned sys T bw + powCostU sys bw cands.length P.multiArity +
        collisionBound (runQueries bw.shards.size + powQueriesU sys bw cands.length P.multiArity) :=
  prob_false_le (queryBound_honestRunPowUCWith sys T bw P cands GM tag s₀ hrank hT hcommit hw)
    (honestRunPowUCWith_ideal sys T bw P cands hnd GM tag s₀ hs₀ hs₀o hsep hrank hT hcommit hw
      hpcs)

end Runs

/-! ## Runs against a total oracle -/

section Total

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

/-- The lookup challenges `β`, `γ` that the challenger `chal` samples from `s₀`, and the state
after them from which the shards are forked. -/
noncomputable def lookupStateOf (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (s₀ : ChallengerState) : GoldilocksExt3 × GoldilocksExt3 × ChallengerState :=
  ((chal.sampleExt s₀).1,
    (chal.sampleExt (chal.observe (chal.sampleExt s₀).2 (.ext (chal.sampleExt s₀).1))).1,
    chal.observe (chal.sampleExt (chal.observe (chal.sampleExt s₀).2
      (.ext (chal.sampleExt s₀).1))).2
      (.ext (chal.sampleExt (chal.observe (chal.sampleExt s₀).2
        (.ext (chal.sampleExt s₀).1))).1))

/-- The points of the shards of the honest run under the challenger `chal` and the commitment
`cm`, each from the state after `β`, `γ` forked by its tag. -/
noncomputable def zetasOf (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (cm : List (Merkle.Matrix Goldilocks) → Digest) (tag : ℕ → List Obs) (s₀ : ChallengerState) :
    List GoldilocksExt3 :=
  (List.range bw.shards.size).map fun h =>
    (zetaOf sys chal cm (bw.shardAt h) (polysOf sys T bw h)
      (chal.observeAll (lookupStateOf chal s₀).2.2 (tag h))
      (lookupStateOf chal s₀).1 (lookupStateOf chal s₀).2.1).1

/-- **The proof of work at the opening call of shard `h`**, under the oracle `G` and the search
`grind`: the condition of the opening prover at the state after `ζ` of the fork `sh` of the shard,
on its committed data and opening claims for the lookup challenges `β`, `γ`. -/
def ShardPowOkAt (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (grind : ChallengerState → ℕ → Goldilocks) (sh : ChallengerState) (β γ : GoldilocksExt3)
    (h : ℕ) : Prop :=
  (powProver P G grind).pre
    (zetaOf sys (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
      (bw.shardAt h) (polysOf sys T bw h) sh β γ).2 sys.fri
    (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) β γ
      (alphaOf sys (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
        (bw.shardAt h) (polysOf sys T bw h) sh β γ).1)
    (claimsOfU sys T (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit (bw.shardAt h)
      (polysOf sys T bw h) β γ
      (alphaOf sys (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
        (bw.shardAt h) (polysOf sys T bw h) sh β γ).1
      (zetaOf sys (challengerOf .v6Batch G) (HonestMmcs.pruned (baseHasherOf .v6Batch G)).commit
        (bw.shardAt h) (polysOf sys T bw h) sh β γ).1)

theorem run_lookupRestPowCWith (GM G : DomainSep.KeyedInput → Digest) (cands : List Goldilocks)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (tag : ℕ → List Obs) (s : ChallengerState) :
    (lookupRestPowCWith sys T bw cands GM progOf tag s).run G =
      ((lookupStateOf (challengerOf .v6Batch G) s).1,
        (lookupStateOf (challengerOf .v6Batch G) s).2.1,
        (List.range bw.shards.size).map fun h =>
          (shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h)
              (lookupStateOf (challengerOf .v6Batch G) s).1
              (lookupStateOf (challengerOf .v6Batch G) s).2.1)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h)
              (lookupStateOf (challengerOf .v6Batch G) s).1
              (lookupStateOf (challengerOf .v6Batch G) s).2.1)
            (progOf (lookupStateOf (challengerOf .v6Batch G) s).1
              (lookupStateOf (challengerOf .v6Batch G) s).2.1 h)
            (shardStateWith tag (lookupStateOf (challengerOf .v6Batch G) s).2.2 h)).run G) := by
  unfold lookupRestPowCWith
  simp only [run_bind, run_sampleExt3C, run_pure, run_listC]
  rfl

/-- **A run of the generic computation that returns `true`** gives, under the challenger of
`mix GM GT` and the search `grindList` over `cands`, the good challenges at the lookup challenges
sampled from `s₀` and the points of the tagged forks, and the proof of work at the opening call of
every shard. -/
theorem run_honestRunPowUCWith (P : Profile) (cands : List Goldilocks)
    (GM GT : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs) (s₀ : ChallengerState)
    (hrun : (honestRunPowUCWith sys T bw P cands GM tag s₀).run GT = true) :
    ChallengesGoodU starkModel sys T bw
        (tupleOfU bw (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).1
          (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).2.1
          (zetasOf sys T bw (challengerOf .v6Batch (mix GM GT))
            (HonestMmcs.pruned (baseHasherOf .v6Batch (mix GM GT))).commit tag s₀)) ∧
      ∀ h < bw.shards.size, ShardPowOkAt sys T bw P (mix GM GT)
        (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b)
        (shardStateWith tag (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).2.2 h)
        (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).1
        (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).2.1 h := by
  unfold honestRunPowUCWith at hrun
  simp only [run_bind, run_pure, Bool.and_eq_true, decide_eq_true_eq] at hrun
  obtain ⟨hgood, hall⟩ := hrun
  refine ⟨?_, ?_⟩
  · have hz : zetasOf sys T bw (challengerOf .v6Batch GT)
        (HonestMmcs.pruned (baseHasherOf .v6Batch GM)).commit tag s₀ =
        ((lookupRestPowCWith sys T bw cands GM (fun β γ => shardProgU sys T bw P GM β γ) tag
          s₀).run GT).2.2.map Prod.fst := by
      rw [run_lookupRestPowCWith, List.map_map]
      unfold zetasOf
      refine List.map_congr_left fun h _ => ?_
      simp only [Function.comp_apply, run_shardPowC]
      rfl
    rw [challengerOf_mix, baseHasherOf_mix, hz]
    rw [run_lookupRestPowCWith] at hgood ⊢
    exact hgood
  · intro h hh
    rw [List.all_eq_true, run_lookupRestPowCWith] at hall
    have hx := hall _ (List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩)
    rw [run_shardPowC] at hx
    obtain ⟨⟨a, s'⟩, hsome⟩ := Option.isSome_iff_exists.mp hx
    have hR := Pw.runH_of_execP GT cands _ _ _ _ hsome
    have hpow := tensorPowOk_of_runH _ _ _ _ _ _ _ _ (congrArg (fun t => t.2.2) hR)
    show tensorPowOk starkModel P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch (mix GM GT)))
      (challengerOf .v6Batch (mix GM GT))
      (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b) _ _ _ _
    rw [ext3HasherOf_mix, challengerOf_mix, baseHasherOf_mix]
    exact hpow

/-- **The facts of the generic run for the candidates `0, …, W - 1`**: its query bound, the
probability that it returns `false`, and what a run returning `true` gives. -/
theorem honestRunPowUCWith_end (P : Profile) (W : ℕ) (hW : W ≤ Goldilocks.order)
    (GM : DomainSep.KeyedInput → Digest) (tag : ℕ → List Obs) (s₀ : ChallengerState)
    (hs₀ : s₀.exhausted = false) (hs₀o : s₀.output = [])
    (hsep : TagSep tag bw.shards.size)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true) :
    (honestRunPowUCWith sys T bw P (candsOf W) GM tag s₀).QueryBound
        (runQueries bw.shards.size + powQueriesU sys bw W P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowUCWith sys T bw P (candsOf W) GM tag s₀) [] ≤
        idealUnpinned sys T bw + powCostU sys bw W P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueriesU sys bw W P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUCWith sys T bw P (candsOf W) GM tag s₀).run GT = true →
        ChallengesGoodU starkModel sys T bw
            (tupleOfU bw (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).1
              (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).2.1
              (zetasOf sys T bw (challengerOf .v6Batch (mix GM GT))
                (HonestMmcs.pruned (baseHasherOf .v6Batch (mix GM GT))).commit tag s₀)) ∧
          ∀ h < bw.shards.size, ShardPowOkAt sys T bw P (mix GM GT)
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)
            (shardStateWith tag (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).2.2 h)
            (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).1
            (lookupStateOf (challengerOf .v6Batch (mix GM GT)) s₀).2.1 h := by
  have hQ := queryBound_honestRunPowUCWith sys T bw P (candsOf W) GM tag s₀ hrank hT hcommit hw
  have hp := prob_false_honestRunPowUCWith_le sys T bw P (candsOf W) (candsOf_nodup hW) GM tag s₀
    hs₀ hs₀o hsep hrank hT hcommit hw hpcs
  rw [length_candsOf] at hQ hp
  exact ⟨hQ, hp, fun GT hrun => run_honestRunPowUCWith sys T bw P (candsOf W) GM GT tag s₀ hrun⟩

end Total

end Cryptix.CertiFRI.P3.HonestRunPow
