import CryptixProofs.CertiFRI.P3.HonestRunPow

/-!
# The ideal bound of the honest run with its proof of work

For every Merkle oracle `GM`, the honest runs with their opening transcripts (`honestRunPowC`,
`honestRunPowUC`) return `false` without a collision of the transcript with probability at most
the ideal bound of the challenges (`idealPinned`, `idealUnpinned`) plus the cost of the opening
transcripts of the shards (`powCost`, `powCostU`): for each shard, `friCost` of the shape of its
opening claims, that is a rejection term per extension sample and `(1 - 2 ^ -b) ^ |cands|` per
search at difficulty `b ≠ 0` (`honestRunPowC_ideal`, `honestRunPowUC_ideal`).

The proof follows `HonestRunIdeal.honestRunC_ideal`. After `ζ_h`, the opening transcript of shard
`h` starts from a fresh state and keeps the inputs of the other shards fresh, so that
`Pw.prob_execP_bind_le` bounds it and the run of the other shards is unaffected (`shard_step_pow`).
-/

namespace Cryptix.CertiFRI.P3.HonestRunPow

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound
  HonestRunIdeal GoldilocksExt3 ChallengerUniform DigestWords PowSearch PowProgram Pw

/-! ## One sample, with separated byte strings -/

open Classical in
/-- **One sample, then a continuation**, for a continuation bounded by the expectation of a reader
with nonnegative values, keeping the byte strings separated from the state. -/
theorem prob_sampleExt3C_bind_le_id (Q : ByteArray → Prop) {γ : Type} (s : ChallengerState)
    (l : Log ByteAns) (hs : s.exhausted = false) (hp : PendOk s) (hfr : Fr l s)
    (hk : ∀ P, Q P → KP l s P)
    (g : GoldilocksExt3 × ChallengerState → OracleComp ByteAns γ) (E : γ → Log ByteAns → Prop)
    (V : Option GoldilocksExt3 → Rd ℝ) (hV : ∀ o, RdPos (V o))
    (hV1 : ∀ q, 1 ≤ eW id (feed q (V none)))
    (hE : ∀ c s' l', ¬ HasBad badQ l' → s'.exhausted = false → PendOk s' → Fr l' s' →
      (∀ P, Q P → KP l' s' P) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (g (c, s')) l' ≤
        eW id (feed (pend s') (V (some c)))) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') ((sampleExt3C s).bind g) l ≤
      eW id (feed (pend s) ((ext3Rd ChallengerState.rejectionFuel).bind V)) := by
  rw [sampleExt3C_eq_exec s hs, bind_assoc]
  simp only [OracleComp.pure_bind]
  rw [prob_bind]
  refine le_trans (expect_mono_of_outcome fun r l' hr => ?_)
    (expect_exec_le_id V hV _ s (pend s) l (pend_spec hp) hfr)
  by_cases hb : HasBad badQ l'
  · rw [ite_eq_left hb, prob_zero_of_hasBad _ _ hb]
  · rw [ite_eq_right hb]
    obtain ⟨h1, h2, h3, -, h5⟩ := exec_keeps Q _ s l r.1 r.2 l' hr hb hp hfr hk
    rcases r with ⟨_ | c, s'⟩
    · exact (prob_le_one _ _ _).trans (hV1 _)
    · exact hE c s' l' hb (h5 hs) h1 h2 h3

/-! ## One shard -/

open Classical in
/-- **One shard with its opening transcript**: from the forked state of shard `h`, sample `α` and
`ζ`, run the routine `prog α ζ`, and continue with `C`. If the continuation is bounded by `R`
whenever `ζ ∉ Bad`, the routine succeeded and the inputs of the shards `hs` are still fresh, the
whole is bounded by `6 · rejectProb + acceptProb ^ 3 · |Bad| + cost + R`, where `cost` bounds the
cost of every routine. -/
theorem shard_step_pow {γ' : Type} {S : ℕ} (hS : S ≤ Goldilocks.order) (B : ChallengerState)
    (h : ℕ) (hs : List ℕ) (cands : List Goldilocks) (hnd : cands.Nodup) (msg : List Obs)
    (qt : GoldilocksExt3 → Digest) (prog : GoldilocksExt3 → GoldilocksExt3 → Pw Unit) {cost : ℝ}
    (hcost0 : 0 ≤ cost) (hcost : ∀ α ζ, eW id (rd (powRate cands.length) (prog α ζ)) ≤ cost)
    (Bad : Finset GoldilocksExt3) (R : ℝ) (hR : 0 ≤ R)
    (C : GoldilocksExt3 × Bool → OracleComp ByteAns γ') (E : γ' → Log ByteAns → Prop)
    (l : Log ByteAns) (hB : B.exhausted = false) (hDP : DP B) (hh : h < S)
    (hlt : ∀ h' ∈ hs, h' < S) (hnot : h ∉ hs) (hfresh : FreshP l (shardState B h).input)
    (hfresh' : ∀ h' ∈ hs, FreshP l (shardState B h').input)
    (hC : ∀ z l₂, z ∉ Bad → (∀ h' ∈ hs, FreshP l₂ (shardState B h').input) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (C (z, true)) l₂ ≤ R) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
        ((shardPowC cands msg qt prog (shardState B h)).bind C) l ≤
      6 * rejE + accE * Bad.card + cost + R := by
  have hφ : ∀ b, 0 ≤ powRate cands.length b := powRate_nonneg _
  have hshB : (shardState B h).exhausted = false := by
    rw [shardState, observe3_exhausted]; exact hB
  have hαex : (observeAll3 (shardState B h) msg).exhausted = false := by
    rw [observeAll3_exhausted]; exact hshB
  have hαo : (observeAll3 (shardState B h) msg).output = [] :=
    observeAll3_output_nil _ _ (observe3_output _ _)
  have hαfr : Fr l (observeAll3 (shardState B h) msg) := fr_observeAll3 hfresh msg
  let Q : ByteArray → Prop := fun P => ∃ h' ∈ hs, P = (shardState B h').input
  have hαk : ∀ P, Q P → KP l (observeAll3 (shardState B h) msg) P := by
    rintro P ⟨h', hh', rfl⟩
    obtain ⟨d₀, hd₀⟩ := hDP
    obtain ⟨X, hX⟩ := observeAll3_input msg (shardState B h)
    have hne : h ≠ h' := fun e => hnot (e ▸ hh')
    refine ⟨hfresh' h' hh', d₀, ?_, .inr ⟨?_, fun u => ?_⟩⟩
    · rw [shardState_input]; exact hd₀.trans (bl_prefix_append _ _)
    · rw [hX, shardState_input, ByteArray.append_assoc]; exact hd₀.trans (bl_prefix_append _ _)
    · rw [hX]
      exact shard_sep hS hh (hlt h' hh') hne B X u
  have hK : 0 ≤ accE * Bad.card + cost + R + 3 * rejE := by
    have := rejE_nonneg; have := accE_nonneg; positivity
  have hbound : accE * ∑ _c : GoldilocksExt3, (accE * Bad.card + cost + R + 3 * rejE) +
      3 * rejE ≤ 6 * rejE + accE * Bad.card + cost + R := by
    have := accE_mul_sum_add_le (fun _ => (0 : ℝ)) hK
    simp only [zero_add, Finset.sum_const_zero, mul_zero] at this
    linarith
  have hunfold : (shardPowC cands msg qt prog (shardState B h)).bind C =
      (sampleExt3C (observeAll3 (shardState B h) msg)).bind fun a =>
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

/-! ## The shards -/

section Shards

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

/-- The event of the shards: the point of some shard lands in its bad set, or the opening
transcript of some shard fails. -/
def ShardsBad (Bad : ℕ → Finset GoldilocksExt3) (hs : List ℕ) (zs : List (GoldilocksExt3 × Bool)) :
    Prop :=
  (∃ i < hs.length, (zs.getD i (0, true)).1 ∈ Bad (hs.getD i 0)) ∨ zs.any (fun x => !x.2) = true

open Classical in
/-- **The shards with their opening transcripts.** From a forked state whose shard inputs are
fresh, the probability that the point of some shard lands in its bad set or the opening transcript
of some shard fails, without collision, is at most
`∑ (6 · rejectProb + acceptProb ^ 3 · |Bad h| + cost h)` over the shards. -/
theorem prob_listC_pow_le (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest) (B : ChallengerState) (β γ : GoldilocksExt3)
    (prog : ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit) (cost : ℕ → ℝ)
    (hcost0 : ∀ h, 0 ≤ cost h)
    (hcost : ∀ h < bw.shards.size, ∀ α ζ, eW id (rd (powRate cands.length) (prog h α ζ)) ≤ cost h)
    (Bad : ℕ → Finset GoldilocksExt3) (hB : B.exhausted = false) (hDP : DP B)
    (hS : bw.shards.size ≤ Goldilocks.order) :
    ∀ (hs : List ℕ) (l : Log ByteAns), hs.Nodup → (∀ h ∈ hs, h < bw.shards.size) →
      (∀ h ∈ hs, FreshP l (shardState B h).input) →
      prob (fun zs l' => ShardsBad Bad hs zs ∧ ¬ HasBad badQ l')
          (listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardState B h)) hs) l ≤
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
          (prog h) (shardState B h)) (h :: hs) =
        (shardPowC cands (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
          (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
          (prog h) (shardState B h)).bind fun zb =>
          (listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardState B h)) hs).bind fun bs => .pure (zb :: bs) := rfl
    rw [hunfold, List.map_cons, List.sum_cons]
    have hlt' := hlt h List.mem_cons_self
    refine le_trans (shard_step_pow hS B h hs cands hnd _ _ (prog h) (hcost0 h) (hcost h hlt')
      (Bad h) _ hRrest0 (fun zb => (listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (shardState B h)) hs).bind fun bs => .pure (zb :: bs))
      (fun zs _ => ShardsBad Bad (h :: hs) zs) l hB hDP hlt'
      (fun h' hh' => hlt h' (List.mem_cons_of_mem _ hh')) hnd''.1
      (hfresh h List.mem_cons_self) (fun h' hh' => hfresh h' (List.mem_cons_of_mem _ hh')) ?_)
      (le_of_eq (by ring))
    intro z l₂ hz hf₂
    rw [prob_bind_pure]
    have hlist := prob_listC_pow_le cands hnd GM B β γ prog cost hcost0 hcost Bad hB hDP hS hs l₂
      hnd''.2 (fun h' hh' => hlt h' (List.mem_cons_of_mem _ hh')) hf₂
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
/-- **After `γ`, with the opening transcripts**: if a tuple whose points avoid the bad sets is
good, the run after `γ` returns `false` without collision with probability at most the shards'
bound. -/
theorem prob_after_gamma_pow (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest) (s₃ : ChallengerState) (l₃ : Log ByteAns)
    (β γ : GoldilocksExt3) (prog : ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (cost : ℕ → ℝ) (hcost0 : ∀ h, 0 ≤ cost h)
    (hcost : ∀ h < bw.shards.size, ∀ α ζ, eW id (rd (powRate cands.length) (prog h α ζ)) ≤ cost h)
    (Bad : ℕ → Finset GoldilocksExt3) (hex : s₃.exhausted = false) (hfr : Fr l₃ s₃) (hdp : DP s₃)
    (hS : bw.shards.size ≤ Goldilocks.order) (Good : List GoldilocksExt3 → Prop)
    (hgood : ∀ zs, ¬ Good zs → ∃ i < bw.shards.size, zs.getD i 0 ∈ Bad i) :
    prob (fun b l' => b = false ∧ ¬ HasBad badQ l')
        ((listC (fun h => shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
            (prog h) (ChallengerState.observe3 (ChallengerState.observe3 s₃ (.ext γ))
              (observeNat h))) (List.range bw.shards.size)).bind
          fun zs => .pure (decide (Good (zs.map Prod.fst)) && zs.all Prod.snd)) l₃ ≤
      ((List.range bw.shards.size).map fun h =>
        6 * rejE + accE * (Bad h).card + cost h).sum := by
  have hBex : (ChallengerState.observe3 s₃ (.ext γ)).exhausted = false := by
    rw [observe3_exhausted]; exact hex
  have hBdp : DP (ChallengerState.observe3 s₃ (.ext γ)) := dP_observeAll3 hdp [.ext γ]
  have hfB : Fr l₃ (ChallengerState.observe3 s₃ (.ext γ)) := fr_observeAll3 hfr [.ext γ]
  have hlist := prob_listC_pow_le sys T bw cands hnd GM (ChallengerState.observe3 s₃ (.ext γ)) β γ
    prog cost hcost0 hcost Bad hBex hBdp hS (List.range bw.shards.size) l₃ List.nodup_range
    (fun h hh => List.mem_range.mp hh)
    fun h _ => freshP_of_prefix hfB (by rw [shardState_input]; exact bl_prefix_append _ _)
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

/-! ## The honest runs -/

section Runs

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (key : Key)
  (bw : BatchWitness Goldilocks)

/-- **The cost of the opening transcripts of the pinned run**, with `W` candidates per search: the
sum over the shards of `friCost` of their pinned opening shape. -/
noncomputable def powCost (W : ℕ) (multiArity : Bool) : ℝ :=
  ∑ h : Fin bw.shards.size, friCost W multiArity sys.fri
    (starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees)

/-- **The cost of the opening transcripts of the unpinned run.** -/
noncomputable def powCostU (W : ℕ) (multiArity : Bool) : ℝ :=
  ∑ h : Fin bw.shards.size, friCost W multiArity sys.fri
    (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees)

variable {sys T bw} in
theorem claimShape_claimsOf (hfixed : sys.FixedOk) (hrank : rankOk sys = true)
    (hT : fixedTraceOk sys T = true) {GM : DomainSep.KeyedInput → Digest}
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    {w : ShardWitness Goldilocks} (Pp : ShardPolys Fp3Model) (hw : shardWitnessOk sys w = true)
    (β γ z0 α ζ : GoldilocksExt3) :
    claimShape (claimsOf sys T (cmOf GM) w Pp β γ z0 α ζ) =
      starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        w.active w.logDegrees :=
  claimShape_skeleton starkModel sys T (cmOf GM) hfixed hrank hT
    (isNone_iff_of_commit starkModel sys T (cmOf GM) hcommit) w Pp hw _ _ _ _ ζ z0 _ _ _

variable {sys T bw} in
theorem claimShape_claimsOfU (hrank : rankOk sys = true)
    (hT : fixedTraceOk sys T = true) {GM : DomainSep.KeyedInput → Digest}
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    {w : ShardWitness Goldilocks} (Pp : ShardPolys Fp3Model) (hw : shardWitnessOk sys w = true)
    (β γ α ζ : GoldilocksExt3) :
    claimShape (claimsOfU sys T (cmOf GM) w Pp β γ α ζ) =
      starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        w.active w.logDegrees :=
  claimShape_skeletonU starkModel sys T (cmOf GM) hrank hT
    (isNone_iff_of_commit starkModel sys T (cmOf GM) hcommit) w Pp hw _ _ _ _ ζ _ _ _

theorem powCost_eq_sum (W : ℕ) (multiArity : Bool) :
    powCost sys bw W multiArity = ((List.range bw.shards.size).map fun h =>
      friCost W multiArity sys.fri
        (starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
          (bw.shardAt h).active (bw.shardAt h).logDegrees)).sum := by
  rw [sum_map_range_real, powCost, Finset.sum_range (fun h => friCost W multiArity sys.fri
    (starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees))]

theorem powCostU_eq_sum (W : ℕ) (multiArity : Bool) :
    powCostU sys bw W multiArity = ((List.range bw.shards.size).map fun h =>
      friCost W multiArity sys.fri
        (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
          (bw.shardAt h).active (bw.shardAt h).logDegrees)).sum := by
  rw [sum_map_range_real, powCostU, Finset.sum_range (fun h => friCost W multiArity sys.fri
    (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees))]

theorem shardsBound_split (Bad : ℕ → Finset GoldilocksExt3) (c : ℕ → ℝ) :
    ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card + c h).sum =
      ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum +
        ((List.range bw.shards.size).map c).sum := by
  rw [sum_map_range_real, sum_map_range_real, sum_map_range_real, ← Finset.sum_add_distrib]

open Classical in
/-- **The ideal bound of the pinned honest run with its proof of work**, for every Merkle oracle
`GM` with the commitment to the fixed traces of the key: the run returns `false` without a
collision of the transcript with probability at most `idealPinned + powCost`. -/
theorem honestRunPowC_ideal (P : Profile) (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hcount : shardCountOk bw = true) :
    HonestRunIdealBound (honestRunPowC sys T key bw P cands GM)
      (idealPinned sys T bw + powCost sys bw cands.length P.multiArity) := by
  have htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys starkModel.extData.d (bw.shardAt h).active
        (bw.shardAt h).logDegrees) ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := fun h hh => by
    have hp := hpcs h hh
    simp only [pcsShapeOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  have hS : bw.shards.size ≤ Goldilocks.order := by
    simpa [shardCountOk] using hcount
  let cost : ℕ → ℝ := fun h => friCost cands.length P.multiArity sys.fri
    (starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees)
  have hcost0 : ∀ h, 0 ≤ cost h := fun h => friCost_nonneg _ _ _ _
  let items := (honestBatchItems starkModel sys T bw).map Prod.snd
  let z0Bad : Fp3Model → Prop :=
    PointBad starkModel.shift (genOr starkModel) sys.fri.logBlowup
      (batchKs sys bw starkModel.extData.d)
  let i0 : GoldilocksExt3 → ℝ := fun z => if z0Bad (starkModel.ext.toModel z) then 1 else 0
  let iL : GoldilocksExt3 → GoldilocksExt3 → ℝ := fun b g =>
    if LookupBad items (starkModel.ext.toModel b) (starkModel.ext.toModel g) then 1 else 0
  let Bad := zetaBadSet sys bw
  let Rsh := ((List.range bw.shards.size).map fun h =>
    6 * rejE + accE * (Bad h).card + cost h).sum
  have hi0 : ∀ z, 0 ≤ i0 z := fun z => by simp only [i0]; split <;> norm_num
  have hiL : ∀ b g, 0 ≤ iL b g := fun b g => by simp only [iL]; split <;> norm_num
  have hRsh : 0 ≤ Rsh := List.sum_nonneg fun x hx => by
    obtain ⟨h', _, rfl⟩ := List.mem_map.mp hx
    have := rejE_nonneg; have := accE_nonneg; have := hcost0 h'; positivity
  let f := fP i0 iL Rsh
  have hf : ∀ o, 0 ≤ f o := fP_nonneg hi0 hiL hRsh
  let pm : GoldilocksExt3 → List Obs := fun z => pinnedMessage (pinsAt sys T bw z)
  have hfeed1 : ∀ (q : List UInt64) (o : Option (GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3)),
      feed q (Rd.done o) = Rd.done o := fun q o => by cases q <;> rfl
  have htail : eW f (feed (pend (preambleState sys T key bw GM))
      ((ext3Rd ChallengerState.rejectionFuel).bind (vZ pm))) ≤
      idealPinned sys T bw + powCost sys bw cands.length P.multiArity := by
    rw [pend_of_output_nil (preambleState_output sys T key bw GM), feed_nil]
    refine (eW_prefix_le hi0 hiL hRsh pm).trans ?_
    have h0 : ∑ z, i0 z ≤ pointBadCount sys.fri.logBlowup (batchKs sys bw starkModel.extData.d) :=
      card_filter_toModel_le (fractionLE_pointBad starkModel.shift_ne (genOr_ne_zero starkModel))
    have hL : ∑ b, ∑ g, iL b g ≤ (items.length : ℝ) * Fintype.card Fp3Model :=
      sum_lookupBad_le items
    have hR0 : ((List.range bw.shards.size).map fun h => 6 * rejE + accE * (Bad h).card).sum ≤
        6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size,
          (pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d) :
            ℝ) := shardBound_le bw Bad
      (fun h => pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d))
      (card_zetaBadSet_le sys bw)
    have hsplit := shardsBound_split bw Bad cost
    have hpc : powCost sys bw cands.length P.multiArity =
        ((List.range bw.shards.size).map cost).sum :=
      powCost_eq_sum sys bw cands.length P.multiArity
    have hR' : Rsh - powCost sys bw cands.length P.multiArity ≤
        6 * bw.shards.size * rejE + accE * ∑ h : Fin bw.shards.size,
          (pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d) :
            ℝ) := by
      rw [hpc]
      simp only [Rsh]
      rw [hsplit]
      linarith
    have hc := closed_form_le h0 hL (Finset.sum_nonneg fun z _ => hi0 z) (Nat.cast_nonneg _) hR'
      (Finset.sum_nonneg fun h _ => Nat.cast_nonneg _)
    unfold idealPinned rejectionTerm
    push_cast
    rw [add_div, add_div, Finset.sum_div]
    rw [Finset.sum_div] at hc
    have e : ChallengerUniform.rejectProb ChallengerState.rejectionFuel = rejE := rfl
    rw [e]
    linarith
  unfold HonestRunIdealBound honestRunPowC
  refine le_trans (prob_sampleExt3C_bind_le (preambleState sys T key bw GM) []
    (preambleState_exhausted sys T key bw GM)
    (pendOk_of_output_nil (preambleState_output sys T key bw GM)) (fr_nil _) _
    (fun b _ => b = false) (vZ pm) f hf (fun q => by cases q <;> exact le_rfl) ?_) htail
  intro c s' l' _ _ hex hpok hfr _
  have hβex : (observeAll3 s' (pm c)).exhausted = false := by
    rw [observeAll3_exhausted]; exact hex
  have hβp : PendOk (observeAll3 s' (pm c)) := pendOk_observeAll3 hpok _
  have hβfr : Fr l' (observeAll3 s' (pm c)) := fr_observeAll3 hfr _
  show prob _ ((lookupRestPowC sys T bw cands GM (fun β γ => shardProg sys T bw P GM β γ c)
    (observeAll3 s' (pm c))).bind _) l' ≤
    eW f (feed (pend s') (.absorb (pm c) ((ext3Rd ChallengerState.rejectionFuel).bind (vB c))))
  rw [← eW_feed_pend_observeAll3 f hpok]
  unfold lookupRestPowC
  rw [OracleComp.bind_assoc]
  refine prob_sampleExt3C_bind_le _ l' hβex hβp hβfr _ _ (vB c) f hf
    (fun q => by cases q <;> exact le_rfl) ?_
  intro cb s'' l'' _ _ hex' hpok' hfr' _
  have hγex : (ChallengerState.observe3 s'' (.ext cb)).exhausted = false := by
    rw [observe3_exhausted]; exact hex'
  have hγo : (ChallengerState.observe3 s'' (.ext cb)).output = [] := observe3_output _ _
  have hγfr : Fr l'' (ChallengerState.observe3 s'' (.ext cb)) := fr_observeAll3 hfr' [.ext cb]
  show prob _ (((sampleExt3C (ChallengerState.observe3 s'' (.ext cb))).bind _).bind _) l'' ≤
    eW f (feed (pend s'') (.absorb [.ext cb] ((ext3Rd ChallengerState.rejectionFuel).bind
      (vG c cb))))
  rw [eW_feed_absorb_cons, OracleComp.bind_assoc]
  have heq : eW f ((ext3Rd ChallengerState.rejectionFuel).bind (vG c cb)) =
      eW f (feed (pend (ChallengerState.observe3 s'' (.ext cb)))
        ((ext3Rd ChallengerState.rejectionFuel).bind (vG c cb))) := by
    rw [pend_of_output_nil hγo, feed_nil]
  rw [heq]
  refine prob_sampleExt3C_bind_le _ l'' hγex (pendOk_of_output_nil hγo) hγfr _ _ (vG c cb) f hf
    (fun q => by cases q <;> exact le_rfl) ?_
  intro cg s₃ l₃ _ _ hex₃ _ hfr₃ hdp₃
  rw [show vG c cb (some cg) = Rd.done (some (c, cb, cg)) from rfl, hfeed1]
  show _ ≤ i0 c + iL cb cg + Rsh
  simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
  by_cases hb : z0Bad (starkModel.ext.toModel c) ∨
      LookupBad items (starkModel.ext.toModel cb) (starkModel.ext.toModel cg)
  · refine (prob_le_one _ _ _).trans ?_
    rcases hb with hb | hb
    · have : i0 c = 1 := by simp only [i0]; rw [ite_eq_left hb]
      linarith [hiL cb cg]
    · have : iL cb cg = 1 := by simp only [iL]; rw [ite_eq_left hb]
      linarith [hi0 c]
  · push Not at hb
    refine le_trans ?_ (show Rsh ≤ i0 c + iL cb cg + Rsh by linarith [hi0 c, hiL cb cg])
    refine prob_after_gamma_pow sys T bw cands hnd GM s₃ l₃ cb cg
      (fun h => shardProg sys T bw P GM cb cg c h) cost hcost0 (fun h hh α ζ => ?_) Bad hex₃ hfr₃
      hdp₃ hS (fun zs => ChallengesGood starkModel sys T bw (tupleOf bw c cb cg zs))
      fun zs hng => ?_
    · have := eW_rd_pcsProg_le cands.length P.multiArity
        (HonestMmcs.pruned (ext3HasherOf .v6Batch GM)) sys.fri
        (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) cb cg α)
        (claimsOf sys T (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) cb cg c α ζ)
      rwa [claimShape_claimsOf hfixed hrank hT hcommit _ (hw h hh)] at this
    · have hbad := mt (challengesGood_of_not_bad starkModel sys T bw htwo _) hng
      rw [not_not] at hbad
      rcases hbad with hb0 | hbl | ⟨h, hbz⟩
      · exact absurd hb0 hb.1
      · exact absurd hbl hb.2
      · refine ⟨h.val, h.isLt, ?_⟩
        simp only [Bad, zetaBadSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbz

open Classical in
/-- **The ideal bound of the unpinned honest run with its proof of work**: at most
`idealUnpinned + powCostU`. -/
theorem honestRunPowUC_ideal (P : Profile) (cands : List Goldilocks) (hnd : cands.Nodup)
    (GM : DomainSep.KeyedInput → Digest)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hcount : shardCountOk bw = true) :
    HonestRunIdealBound (honestRunPowUC sys T key bw P cands GM)
      (idealUnpinned sys T bw + powCostU sys bw cands.length P.multiArity) := by
  have htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShape sys starkModel.extData.d (bw.shardAt h).active
        (bw.shardAt h).logDegrees) ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := fun h hh => by
    have hp := hpcs h hh
    simp only [pcsShapeOkU, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  have hS : bw.shards.size ≤ Goldilocks.order := by
    simpa [shardCountOk] using hcount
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
  have htail : eW f (feed (pend (preambleState sys T key bw GM))
      ((ext3Rd ChallengerState.rejectionFuel).bind vBU)) ≤
      idealUnpinned sys T bw + powCostU sys bw cands.length P.multiArity := by
    rw [pend_of_output_nil (preambleState_output sys T key bw GM), feed_nil]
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
  unfold HonestRunIdealBound honestRunPowUC lookupRestPowC
  rw [OracleComp.bind_assoc]
  refine le_trans (prob_sampleExt3C_bind_le (preambleState sys T key bw GM) []
    (preambleState_exhausted sys T key bw GM)
    (pendOk_of_output_nil (preambleState_output sys T key bw GM)) (fr_nil _) _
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
    refine prob_after_gamma_pow sys T bw cands hnd GM s₃ l₃ cb cg
      (fun h => shardProgU sys T bw P GM cb cg h) cost hcost0 (fun h hh α ζ => ?_) Bad hex₃ hfr₃
      hdp₃ hS (fun zs => ChallengesGoodU starkModel sys T bw (tupleOfU bw cb cg zs))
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

end Runs

/-! ## Query bounds -/

section Queries

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (key : Key)
  (bw : BatchWitness Goldilocks)

/-- The transcript queries of the opening transcripts of the pinned run, with `W` candidates per
search. -/
def powQueries (W : ℕ) (multiArity : Bool) : ℕ :=
  ((List.range bw.shards.size).map fun h => friQueries W multiArity sys.fri
    (starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees)).sum

/-- The transcript queries of the opening transcripts of the unpinned run. -/
def powQueriesU (W : ℕ) (multiArity : Bool) : ℕ :=
  ((List.range bw.shards.size).map fun h => friQueries W multiArity sys.fri
    (starkShape sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      (bw.shardAt h).active (bw.shardAt h).logDegrees)).sum

theorem queryBound_listC_sum {β : Type} {f : ℕ → OracleComp ByteAns β} (m : ℕ → ℕ) :
    ∀ hs : List ℕ, (∀ h ∈ hs, (f h).QueryBound (m h)) → (listC f hs).QueryBound (hs.map m).sum
  | [], _ => queryBound_pure _ _
  | h :: hs, hf => by
    rw [listC, List.map_cons, List.sum_cons]
    exact (QueryBound.bind (hf h List.mem_cons_self) fun b =>
      QueryBound.bind (m := 0) (queryBound_listC_sum m hs fun h' hh' =>
        hf h' (List.mem_cons_of_mem _ hh')) fun _ => queryBound_pure _ _).mono (by omega)

theorem sum_map_add_const (c : ℕ) (q : ℕ → ℕ) :
    ∀ hs : List ℕ, (hs.map fun h => c + q h).sum = hs.length * c + (hs.map q).sum
  | [] => by simp
  | h :: hs => by
    rw [List.map_cons, List.sum_cons, sum_map_add_const c q hs, List.map_cons, List.sum_cons,
      List.length_cons]
    ring

theorem queryBound_shardPowC (cands : List Goldilocks) (msg2 : List Obs)
    (quot : GoldilocksExt3 → Digest) (prog : GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (s : ChallengerState) {n : ℕ} (hn : ∀ α ζ, QB cands.length (prog α ζ) n) :
    (shardPowC cands msg2 quot prog s).QueryBound (2 * extQueries + n) := by
  unfold shardPowC
  exact (QueryBound.bind (queryBound_sampleExt3C _) fun a =>
    QueryBound.bind (queryBound_sampleExt3C _) fun z =>
      QueryBound.bind (m := 0) (queryBound_execP cands _ _ n (hn a.1 z.1)) fun _ =>
        queryBound_pure _ _).mono (by omega)

theorem queryBound_lookupRestPowC (cands : List Goldilocks) (GM : DomainSep.KeyedInput → Digest)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (q : ℕ → ℕ)
    (hq : ∀ β γ, ∀ h < bw.shards.size, ∀ α ζ, QB cands.length (progOf β γ h α ζ) (q h))
    (s : ChallengerState) :
    (lookupRestPowC sys T bw cands GM progOf s).QueryBound
      (extQueries * (2 + 2 * bw.shards.size) + ((List.range bw.shards.size).map q).sum) := by
  unfold lookupRestPowC
  have hl : ∀ b g : GoldilocksExt3 × ChallengerState, (listC (fun h => shardPowC cands
      (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
      (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
      (progOf b.1 g.1 h)
      (ChallengerState.observe3 (ChallengerState.observe3 g.2 (.ext g.1)) (observeNat h)))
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

theorem queryBound_honestRunPowC (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true) :
    (honestRunPowC sys T key bw P cands GM).QueryBound
      (runQueries bw.shards.size + powQueries sys bw cands.length P.multiArity) := by
  unfold honestRunPowC
  have hq : ∀ (z0 β γ : GoldilocksExt3), ∀ h < bw.shards.size, ∀ α ζ,
      QB cands.length (shardProg sys T bw P GM β γ z0 h α ζ)
        (friQueries cands.length P.multiArity sys.fri
          (starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
            (bw.shardAt h).active (bw.shardAt h).logDegrees)) := by
    intro z0 β γ h hh α ζ
    have := qb_pcsProg cands.length P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch GM))
      sys.fri (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) β γ α)
      (claimsOf sys T (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ z0 α ζ)
    rwa [claimShape_claimsOf hfixed hrank hT hcommit _ (hw h hh)] at this
  exact (QueryBound.bind (queryBound_sampleExt3C _) fun z =>
    QueryBound.bind (m := 0) (queryBound_lookupRestPowC sys T bw cands GM _ _ (hq z.1) _)
      fun _ => queryBound_pure _ _).mono (by unfold runQueries powQueries extQueries; omega)

theorem queryBound_honestRunPowUC (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest)
    (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (cmOf GM (fixedMatsF starkModel sys T)))
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true) :
    (honestRunPowUC sys T key bw P cands GM).QueryBound
      (runQueries bw.shards.size + powQueriesU sys bw cands.length P.multiArity) := by
  unfold honestRunPowUC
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
  exact (QueryBound.bind (m := 0) (queryBound_lookupRestPowC sys T bw cands GM _ _ hq _)
      fun _ => queryBound_pure _ _).mono (by unfold runQueries powQueriesU extQueries; omega)

end Queries

end Cryptix.CertiFRI.P3.HonestRunPow
