import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch

/-!
# Query-Completeness Congruence: Shared Helpers and Binary-Arity Pinned Verifier

Shared challenger/MMCS congruence lemmas and binary-arity query-completeness congruence
(`checkAfterChallengesPinned_congr_bin`) for `batchPinnedPrunedSpongeAccepts`.
-/

namespace Cryptix.CertiFRI.Qrom

open scoped BigOperators
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark

section AcceptCongrBin

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ### Shared Challenger & Pruned-MMCS Congruence Helpers -/

theorem getElem_of_mapM_id_eq_some {α : Type*} :
    ∀ {xs : List (Option α)} {ys : List α},
      xs.mapM id = some ys →
      ys.length = xs.length ∧
        ∀ (i : ℕ) (hi : i < xs.length) (hi' : i < ys.length), xs[i] = some ys[i]
  | [], ys, h => by
      simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | none :: _, _, h => by
      simp [List.mapM_cons, bind, Option.bind] at h
  | some a :: rest, ys, h => by
      simp only [List.mapM_cons, id_eq, bind, Option.bind_some] at h
      cases hr : rest.mapM id with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr, Option.bind_some, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := getElem_of_mapM_id_eq_some hr
        refine ⟨by simp [hlen], fun i hi hi' => ?_⟩
        cases i with
        | zero => rfl
        | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

theorem restorePaths_size {T D : Type} {H : MerkleHasher T D} {dims : Array Dimensions}
    {indices : Array ℕ} {rows : Array (Array (Array T))} {proof : PrunedPaths D}
    {paths : Array (List D)}
    (h : Cryptix.CertiFRI.P3.restorePaths H dims indices rows proof = some paths) :
    paths.size = indices.size := by
  unfold Cryptix.CertiFRI.P3.restorePaths at h
  split_ifs at h
  cases hw : Cryptix.CertiFRI.P3.Pruned.walk H dims.toList (Merkle.maxLogHeight dims.toList)
      (Cryptix.CertiFRI.P3.Pruned.leaves H dims.toList (Merkle.maxLogHeight dims.toList)
        (indices.toList.zip (rows.toList.map (·.toList)))) proof.siblingHashes.toList with
  | none => simp [hw] at h
  | some ps =>
    rcases ps with ⟨nodes, rem⟩
    cases rem with
    | cons _ _ => simp [hw] at h
    | nil =>
      simp only [hw] at h
      obtain ⟨a, ha, rfl⟩ : ∃ a, (indices.toList.mapM fun index =>
          ((nodes.flatMap (·.below)).lookup index).map List.reverse) = some a ∧
          a.toArray = paths := by
        simpa [Array.mapM_eq_mapM_toList] using h
      have hsz : ∀ {α β : Type} (f : α → Option β) {l : List α} {r : List β},
          l.mapM f = some r → r.length = l.length := by
        intro α β f l
        induction l with
        | nil =>
          intro r hr
          simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hr
          subst hr; rfl
        | cons x xs ih =>
          intro r hr
          simp only [List.mapM_cons, bind, Option.bind] at hr
          cases fx : f x with
          | none => simp [fx] at hr
          | some y =>
            simp only [fx] at hr
            cases fr : xs.mapM f with
            | none => simp [fr] at hr
            | some ys =>
              simp only [fr, Pure.pure, Option.some.injEq] at hr
              subst hr
              simp [ih fr]
      rw [List.size_toArray, ← Array.length_toList (xs := indices)]
      exact hsz _ ha

theorem prunedMmcs_of_restore {T D : Type} [DecidableEq D] {H : MerkleHasher T D}
    {root : D} {dims : Array Dimensions} {indices : Array Nat}
    {openedRows : Array (Array (Array T))} {proof : PrunedPaths D} {paths : Array (List D)}
    (hr : restorePaths H dims indices openedRows proof = some paths)
    (hv : Merkle.verifyOpenings H root dims indices openedRows paths = true) :
    (prunedMmcs H).verifyMultiBatch root dims indices openedRows proof = true := by
  show (match restorePaths H dims indices openedRows proof with
    | some p => Merkle.verifyOpenings H root dims indices openedRows p
    | none => false) = true
  rw [hr]
  exact hv

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExt_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb)
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleExt s = (uChallengerTensor f₂ m).sampleExt s := by
  have h1 := (h.sampleExt f₁ m).1
  have h2 := (h.sampleExt f₂ m).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleBits_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b : ℕ)
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleBits s b = (uChallengerTensor f₂ m).sampleBits s b := by
  have h1 := (h.sampleBits f₁ m b).1
  have h2 := (h.sampleBits f₂ m b).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
theorem uChallengerTensor_sampleExtMany_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig} :
    ∀ (cnt : ℕ) {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool},
      UAtTensor ms s i (ms i) sq nf nb →
      Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i →
      sampleExtMany (uChallengerTensor f₁ m) cnt s = sampleExtMany (uChallengerTensor f₂ m) cnt s
  | 0, _, _, _, _, _, _, _ => rfl
  | cnt + 1, s, i, nf, nb, sq, h, hans => by
      unfold sampleExtMany
      have hs := uChallengerTensor_sampleExt_congr m h hans
      rw [hs]
      have h' := (h.sampleExt f₂ m).2
      rcases hstep : (uChallengerTensor f₂ m).sampleExt s with ⟨r, s'⟩
      rw [hstep] at h'
      dsimp only
      rw [uChallengerTensor_sampleExtMany_congr m cnt h' hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
theorem uChallengerTensor_checkWitness_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i : ℕ} {cur : RawMsg F EF D_dig}
    (h : UAtTensor ms s i cur false 0 0) (b : ℕ) (w : F)
    (hms : ms i = cur ++ if b = 0 then [] else [.base w])
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).checkWitness s b w = (uChallengerTensor f₂ m).checkWitness s b w := by
  by_cases hb : b = 0
  · simp only [Challenger.checkWitness, hb, ↓reduceIte]; rfl
  · rw [ite_eq_right hb] at hms
    have h' := h.observe f₁ m (.base w)
    rw [← hms] at h'
    have hobs_eq : (uChallengerTensor f₁ m).observe s (.base w) =
        (uChallengerTensor f₂ m).observe s (.base w) := rfl
    have hsb := uChallengerTensor_sampleBits_congr m h' b hans
    unfold Challenger.checkWitness
    simp only [hb, ↓reduceIte, hobs_eq] at hsb ⊢
    change (true && ((uChallengerTensor f₁ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₁ m).sampleBits _ b).2) =
      (true && ((uChallengerTensor f₂ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₂ m).sampleBits _ b).2)
    rw [hsb]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
theorem uChallengerTensor_sampleIndices_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b count : ℕ)
    (hans : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms i = Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleIndices b count s =
      (uChallengerTensor f₂ m).sampleIndices b count s := by
  rw [h.sampleIndices f₁ m b count, h.sampleIndices f₂ m b count, hans]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem uChallengerTensor_commitPhase_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (cpb : ℕ) (commits : Array D_dig) (witnesses : Array F) (i₀ : ℕ) :
    ∀ (r : ℕ) {s : UStateTensor F EF D_dig} {nf nb : ℕ},
      UAtTensor ms s i₀ (ms i₀) true nf nb →
      (∀ i < r, ms (i₀ + 1 + i) = .digest (commits.getD i default) ::
        (if cpb = 0 then [] else [.base (witnesses.getD i 0)])) →
      (∀ i < r, Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + 1 + i) =
        Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + 1 + i)) →
      commitPhase (uChallengerTensor f₁ m) cpb commits witnesses r s =
        commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, s, nf, nb, h, hms, hans => by
      have hih := uChallengerTensor_commitPhase_congr m cpb commits witnesses i₀ r h
        (fun i hi => hms i (Nat.lt_succ_of_lt hi))
        (fun i hi => hans i (Nat.lt_succ_of_lt hi))
      obtain ⟨_, _, nf', nb', hs⟩ :=
        commitPhase_ufreeTensor f₂ m cpb commits witnesses r i₀
          (fun i hi => hms i (Nat.lt_succ_of_lt hi)) h
      have e : i₀ + r + 1 = i₀ + 1 + r := Nat.add_right_comm i₀ r 1
      have h1 := hs.observe_next f₂ m (.digest (commits.getD r default))
      rw [e] at h1
      have hcw := uChallengerTensor_checkWitness_congr m h1 cpb (witnesses.getD r 0)
        (hms r (Nat.lt_succ_self r)) (hans r (Nat.lt_succ_self r))
      have h2 := (h1.checkWitness f₂ m cpb (witnesses.getD r 0) (hms r (Nat.lt_succ_self r))).2
      have hse := uChallengerTensor_sampleExt_congr m h2 (hans r (Nat.lt_succ_self r))
      unfold commitPhase
      rw [hih]
      change let prev := commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
        let s' := (uChallengerTensor f₂ m).observe prev.2.2 (.digest (commits.getD r default))
        let pow := (uChallengerTensor f₁ m).checkWitness s' cpb (witnesses.getD r 0)
        let beta := (uChallengerTensor f₁ m).sampleExt pow.2
        (prev.1.push beta.1, prev.2.1 && pow.1, beta.2) = _
      dsimp only
      rw [hcw, hse]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem verifyOpenings_eq_true_of_eq {α D : Type} [DecidableEq D]
    (h : MerkleHasher α D) {r₁ r₂ : D} {d₁ d₂ : Array Dimensions} {i₁ i₂ : Array ℕ}
    {rows₁ rows₂ : Array (Array (Array α))} {p₁ p₂ : Array (List D)}
    (hr : r₁ = r₂) (hd : d₁ = d₂) (hi : i₁ = i₂) (hrows : rows₁ = rows₂) (hp : p₁ = p₂)
    (hv : Merkle.verifyOpenings h r₁ d₁ i₁ rows₁ p₁ = true) :
    Merkle.verifyOpenings h r₂ d₂ i₂ rows₂ p₂ = true := by
  subst hr; subst hd; subst hi; subst hrows; subst hp; exact hv

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: if two sponge oracles produce the same length-`k` transcript `t`, their messages and
answers agree up to `k`. -/
theorem answer_congr_of_fsTranscript_eq
    {fFS₁ fFS₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (next : (j : ℕ) → Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) j →
      RawMsg F EF D_dig)
    {k : ℕ} {t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) k}
    (htl₁ : t = fsTranscriptA fFS₁ next k)
    (htl₂ : t = fsTranscriptA fFS₂ next k) :
    let ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
    let ms₂ := fun j => next j (fsTranscriptA fFS₂ next j)
    (∀ j < k, ms₁ j = ms₂ j) ∧
    (∀ j < k, Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j =
      Cryptix.CertiFRI.Exec.Transcript.answer fFS₂ ms₂ j) ∧
    (∀ j < k, Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j =
      Cryptix.CertiFRI.Exec.Transcript.answer fFS₂ ms₁ j) := by
  intro ms₁ ms₂
  have hms_eq : ∀ j < k, ms₁ j = ms₂ j := fun j hj => by
    have h1 := getElem?_msgs_fsTranscriptA_S fFS₁ next hj
    have h2 := getElem?_msgs_fsTranscriptA_S fFS₂ next hj
    rw [← htl₁, htl₂] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hans_eq : ∀ j < k,
      Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₂ ms₂ j := fun j hj => by
    have h1 := tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next hj
    have h2 := tAnsAt_chalsOf_fsTranscriptA_S fFS₂ next hj
    rw [← h1, ← htl₁, htl₂, h2]
  refine ⟨hms_eq, hans_eq, fun j hj => ?_⟩
  rw [hans_eq j hj]
  unfold Cryptix.CertiFRI.Exec.Transcript.answer
  rw [hms_eq j hj]
  congr 2
  exact Cryptix.CertiFRI.Exec.Transcript.fsTranscript_congr fFS₂ fun i hi =>
    (hms_eq i (lt_trans hi hj)).symm

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper (shared by binary and multi-arity): `mainChallenges` congruence and round-5 `UAtTensor`
state after observing `claimValues`. -/
theorem mainChallenges_congr_pinned
    (multiArity : Bool) (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hshape : Stark.shapeOk sys pproof = true)
    (γ z0 : EF) (s : UStateTensor F EF D_dig)
    (hz0 : z0 = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor
      (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA (spongeToFS s₀ f₁)
          (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
      s 3 (.ext γ :: mid) false 0 0)
    (hans_ms1 : ∀ j < 5,
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j =
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₂)
        (fun j => nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned multiArity M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity
      M sys (pproof.withPaths #[] #[]) m0 pm mid pins
    let ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
    let mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) s pproof
    let claims := openingClaimsPinned sys pproof mc.zeta z0 pins
    mc = mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof ∧
    mc.zeta = rep M (Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 4).field ∧
    UAtTensor ms₁
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll mc.state
        ((claimValues claims).toList.map .ext)) 5 (ms₁ 5) false 0 0 := by
  intro fFS₁ fFS₂ next ms₁ mc claims
  have hlast₁ := tLastField_fsTranscriptA_S fFS₁ next
  have h3 : ms₁ 3 = (.ext γ :: mid) ++ secondMessage pproof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next 3))) ::
      (mid ++ secondMessage (pproof.withPaths #[] #[])) = _
    rw [hlast₁ 2, hγ]; rfl
  have h4 : ms₁ 4 = [.digest pproof.quotientCommit] := rfl
  have ha3 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof))
      3 (ms₁ 3) false 0 0 := by
    rw [h3]; exact hs.observeAll fFS₁ M.toFieldModel (secondMessage pproof)
  have hα_eq : (uChallengerTensor fFS₁ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof)) =
      (uChallengerTensor fFS₂ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll s (secondMessage pproof)) :=
    uChallengerTensor_sampleExt_congr M.toFieldModel ha3 (hans_ms1 3 (by omega))
  have ha4 : UAtTensor ms₁
      ((uChallengerTensor fFS₁ M.toFieldModel).observe
        ((uChallengerTensor fFS₁ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit)) 4 (ms₁ 4) false 0 0 := by
    rw [h4]
    exact (ha3.sampleExt_zero fFS₁ M.toFieldModel).2.observe_next fFS₁ M.toFieldModel _
  have hζ_eq : (uChallengerTensor fFS₁ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₁ M.toFieldModel).observe
        ((uChallengerTensor fFS₁ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₁ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit)) =
      (uChallengerTensor fFS₂ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₂ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit)) := by
    have h1 := uChallengerTensor_sampleExt_congr M.toFieldModel ha4 (hans_ms1 4 (by omega))
    change _ = (uChallengerTensor fFS₂ M.toFieldModel).sampleExt
      ((uChallengerTensor fFS₁ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll s (secondMessage pproof))).2
        (.digest pproof.quotientCommit))
    rw [← hα_eq]
    exact h1
  have hmc_eq : mc = mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof := by
    unfold mc mainChallenges
    dsimp only
    rw [hζ_eq, hα_eq]
  have hζ_val : mc.zeta = rep M (Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 4).field :=
    (ha4.sampleExt_zero fFS₁ M.toFieldModel).1
  have ha4_st : UAtTensor ms₁ mc.state 4 (ms₁ 4) true 1 0 :=
    (ha4.sampleExt_zero fFS₁ M.toFieldModel).2
  have h5_msg : ms₁ 5 = (claimValues claims).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
      (rep M (tLastField (fsTranscriptA fFS₁ next 5)))
      (rep M (tFieldAt (chalsOf (fsTranscriptA fFS₁ next 5)) 0)) pins)).toList = _
    have hz5 : rep M (tFieldAt (chalsOf (fsTranscriptA fFS₁ next 5)) 0) = z0 := by
      rw [hz0]; show rep M (tAnsAt _ 0).field = _
      rw [tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next (show 0 < 5 by omega)]; rfl
    rw [hlast₁ 4, ← hζ_val, hz5]; rfl
  have hne := claimValues_openingClaimsPinned_ne_nil sys pproof hshape
    (M.degree_eq ▸ M.extData.d_pos) mc.zeta z0 pins
  refine ⟨hmc_eq, hζ_val, ?_⟩
  rw [h5_msg]
  exact ha4_st.observeAll_next fFS₁ M.toFieldModel (fun h => hne (List.map_eq_nil_iff.mp h))

/-! ### Binary-Arity Query-Completeness Congruence -/

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_transcriptTail_congr
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (params : FriParams) (shape : ClaimShape)
    {InputProof CommitProof : Type} (proof : FriProof F EF D_dig InputProof CommitProof)
    (i₀ : ℕ) {s : UStateTensor F EF D_dig}
    (h : UAtTensor ms s i₀ (ms i₀) false 0 0)
    (hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
    (hmC : ∀ i < numRounds params shape,
      ms (i₀ + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hmF : ms (i₀ + 1 + numRounds params shape) =
      finalMessage (numRounds params shape) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hfinal : proof.finalPoly.size ≠ 0)
    (hans : ∀ j ≤ numRounds params shape + 1,
      Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + j) =
        Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + j)) :
    transcriptTailTensor (uChallengerTensor f₁ m) s params shape proof =
      transcriptTailTensor (uChallengerTensor f₂ m) s params shape proof := by
  have hsched : TensorSchedule.sample (uChallengerTensor f₁ m) s (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) =
      TensorSchedule.sample (uChallengerTensor f₂ m) s (maxWidth shape)
        (maxOpeningsPerHeight params.logBlowup shape) := by
    unfold TensorSchedule.sample
    dsimp only
    have h1 := uChallengerTensor_sampleExtMany_congr m (tensorNumChallenges (maxWidth shape))
      h (by simpa using hans 0 (Nat.zero_le _))
    rw [h1]
    have hs1 := (h.sampleExtMany f₂ m (tensorNumChallenges (maxWidth shape))).2
    have h2 := uChallengerTensor_sampleExtMany_congr m
      (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
      hs1 (by simpa using hans 0 (Nat.zero_le _))
    rw [h2]
  obtain ⟨_, _, _, _, h1⟩ :=
    tensorSchedule_ufreeTensor f₂ m (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) i₀ hpos h
  have hcom := uChallengerTensor_commitPhase_congr (f₁ := f₁) (f₂ := f₂) m params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses i₀ (numRounds params shape) h1 hmC
    (fun i hi => by
      rw [show i₀ + 1 + i = i₀ + (i + 1) by omega]
      exact hans (i + 1) (by omega))
  obtain ⟨_, _, nf, nb, h2⟩ :=
    commitPhase_ufreeTensor f₂ m params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses (numRounds params shape) i₀ hmC h1
  have hne : finalMessage (F := F) (D := D_dig) (numRounds params shape) proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessage, List.length_append, List.length_map, Array.length_toList,
      List.length_replicate, List.length_nil] at hlen
    omega
  have e : i₀ + numRounds params shape + 1 = i₀ + 1 + numRounds params shape :=
    Nat.add_right_comm i₀ (numRounds params shape) 1
  have h3 := h2.observeAll_next f₂ m hne
  rw [e] at h3
  have hansF : Cryptix.CertiFRI.Exec.Transcript.answer f₁ ms (i₀ + 1 + numRounds params shape) =
      Cryptix.CertiFRI.Exec.Transcript.answer f₂ ms (i₀ + 1 + numRounds params shape) := by
    have := hans (numRounds params shape + 1) le_rfl
    rw [show i₀ + (numRounds params shape + 1) = i₀ + 1 + numRounds params shape by omega] at this
    exact this
  have hcw := uChallengerTensor_checkWitness_congr m h3 params.queryPowBits proof.queryPowWitness
    hmF hansF
  have h4 := (h3.checkWitness f₂ m params.queryPowBits proof.queryPowWitness hmF).2
  have hidx := uChallengerTensor_sampleIndices_congr m h4 (logMaxHeight params.logBlowup shape)
    params.numQueries hansF
  unfold transcriptTailTensor
  dsimp only
  rw [hsched, hcom]
  have hobsAll_eq : ∀ s' l', (uChallengerTensor f₁ m).observeAll s' l' =
      (uChallengerTensor f₂ m).observeAll s' l' := fun _ _ => rfl
  simp only [hobsAll_eq] at hcw ⊢
  rw [hcw, hidx]

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `inputChecks` under binary `modelParams` from `f₁` to `f₂`. -/
private theorem inputChecks_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (inL : List (Array (List D_dig)))
    (idxM : Fin (modelParams M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (M.wellFormed sys.fri _ htwo)).queries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length)
    (hmsg0 : msgM 0 = view M.toFieldModel sys.fri
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      (messages sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys pproof ζ z0 pins))
        (claimValues (openingClaimsPinned sys pproof ζ z0 pins)) pproof.openingProof 0))
    (hidxM : ∀ k, idxM k = ch.indices.getD k.val 0)
    (hinPruned₁ : inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true)
    (hinArr : inL.toArray = inPaths)
    (hinM : (List.map (fun b : Fin (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).batches =>
      (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        ((modelParams M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParams M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).n -
            Merkle.maxLogHeight ((modelParams M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (M.wellFormed sys.fri _ htwo)).dims b).toList))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths #[] #[]).openingProof).inputRows b))
        (match pproof.openingProof.inputOpenings[b.val]? with
          | some o => o.openingProof | none => ⟨#[]⟩)).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂))
      (List.finRange _)).mapM id = some inL)
    (hverIn₂ : ∀ b : Fin (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).batches,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) ((msgM 0).inputRoots b)
        ((modelParams M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParams M.toFieldModel sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).n -
            Merkle.maxLogHeight ((modelParams M.toFieldModel sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
              (M.wellFormed sys.fri _ htwo)).dims b).toList))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputRows b))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths b)) = true) :
    inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
      ((openingClaimsPinned sys pproof ζ z0 pins).map (·.commitment))
      pproof.openingProof.inputOpenings ch.indices = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  obtain ⟨hinLen, hinGet⟩ := getElem_of_mapM_id_eq_some hinM
  refine Exec.CompletenessChecks.inputChecks_of_open
    (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂))) fun b hb => ?_
  have hbP : b < P.batches := hb
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hinPruned₁
  have hb1 := hinPruned₁ b hb
  split at hb1
  · next root o hroot ho =>
    obtain ⟨_, _, hver1⟩ := prunedMmcs_accepts hb1
    obtain ⟨hrowsSz, _⟩ := Exec.Checks.size_of_verifyOpenings hver1
    rw [Array.size_ofFn] at hrowsSz
    have ho' : pproof.openingProof.inputOpenings[b]? = some (o : BatchOpening F (PrunedPaths D_dig)) := ho
    have ho0 : (pproof.withPaths #[] #[]).openingProof.inputOpenings[b]? =
        some { openedValues := o.openedValues, openingProof := #[] } := by
      dsimp only [Proof.withPaths]; rw [Array.getElem?_mapIdx, ho']; rfl
    have hrowsEq : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel :=
      Exec.Checks.ofFn_inputRows M.toFieldModel sys.fri shape ⟨b, hbP⟩ ho0 hrowsSz
    have hidx_eq : (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList)) := by
      congr 1; funext k; rw [hidxM k]; rfl
    have hrest_b := hinGet b
      (by rw [List.length_map, List.length_finRange]; exact hbP)
      (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, run_restorePathsM,
      hhash₂, ho'] at hrest_b
    let paths := inL[b]'(by rw [hinLen, List.length_map, List.length_finRange]; exact hbP)
    have hrest_in : restorePaths (inputHasher M.toFieldModel (hasherOf fFS₂))
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList))
        o.openedValues o.openingProof = some paths :=
      (restorePaths_map M.base.toModel (hasherOf fFS₂) _ _ _ _).trans
        (by rw [← hrowsEq, ← hidx_eq]; exact hrest_b)
    have hpaths_eq : inPaths.getD b #[] = paths := by
      rw [← hinArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hinLen, List.length_map, List.length_finRange]; exact hbP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.inputOpenings[b]? =
        some (BatchOpening.mk o.openedValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_b
      simpa using h1
    have hver_b : Merkle.verifyOpenings (hasherOf fFS₂) ((msgM 0).inputRoots ⟨b, hb⟩)
        (batchDims sys.fri.logBlowup (shape.getD b []))
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩))
        (Array.ofFn ((modelProof M.toFieldModel sys.fri shape
          (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩)) = true :=
      hverIn₂ ⟨b, hbP⟩
    have hroot_eq : (msgM 0).inputRoots ⟨b, hb⟩ = root := by
      rw [hmsg0]
      simp only [view, messages, ite_true, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hrowsEqU : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel :=
      Exec.Checks.ofFn_inputRows M.toFieldModel sys.fri shape ⟨b, hbP⟩ hoU hrowsSz
    have hpathsEqU : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).inputPaths ⟨b, hbP⟩) =
        paths :=
      Exec.Checks.ofFn_inputPaths M.toFieldModel sys.fri shape ⟨b, hbP⟩ hoU hpathsSz
    rw [hroot_eq, hrowsEqU, hpathsEqU, hidx_eq] at hver_b
    refine ⟨root, o, hroot, ho, ?_⟩
    exact prunedMmcs_of_restore hrest_in
      ((Exec.Checks.verifyOpenings_inputHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_b)
  · exact absurd hb1 (by simp)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem commitRowTensor_congr_bin {P : Compiled.Params K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf₁ pf₂ : Compiled.Proof K D_dig P.batches P.queries}
    (hir : pf₁.inputRows = pf₂.inputRows) (hsib : pf₁.siblings = pf₂.siblings)
    (msg₀ : Compiled.Msg K D_dig P.batches) (r : TensorChal K W Mopen)
    (β : ℕ → K) (index : ℕ) (t : Fin P.queries) :
    ∀ i, P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
  have hop : P.opened pf₁ t = P.opened pf₂ t := by
    funext j k
    unfold Compiled.Params.opened
    rw [hir]
  have hfold : ∀ i, P.foldedTensor W Mopen coord pf₁ msg₀ r β index t i =
      P.foldedTensor W Mopen coord pf₂ msg₀ r β index t i := by
    intro i
    induction i with
    | zero => rw [P.foldedTensor_zero, P.foldedTensor_zero, hop]
    | succ i ih =>
      rw [P.foldedTensor_succ, P.foldedTensor_succ, hop]
      have hcr : P.commitRowTensor W Mopen coord pf₁ msg₀ r β index t i =
          P.commitRowTensor W Mopen coord pf₂ msg₀ r β index t i := by
        unfold Compiled.Params.commitRowTensor
        rw [ih, hsib]
      rw [hcr]
  intro i
  unfold Compiled.Params.commitRowTensor
  rw [hfold i, hsib]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-batch input `Merkle.verifyOpenings` checks from binary `P.verifyWithTensor`. -/
private theorem verifyWithTensor_bin_input_of_run {P : Compiled.Params K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.Proof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ b : Fin P.batches,
      Merkle.verifyOpenings (hasherOf g) ((msg 0).inputRoots b) (P.dims b)
        (Array.ofFn fun t => idx t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hin := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h').1).1
  exact fun b => List.all_eq_true.mp hin b (List.mem_finRange b)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract per-round commit `Merkle.verifyOpenings` checks from binary `P.verifyWithTensor`. -/
private theorem verifyWithTensor_bin_commit_of_run {P : Compiled.Params K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.Proof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : TensorChal K W Mopen} {β : ℕ → K} {idx : Fin P.queries → ℕ}
    {g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT β idx).run g =
      true) :
    ∀ i < P.rounds,
      Merkle.verifyOpenings (hasherOf g) (msg (i + 1)).commitRoot (P.commitDims i)
        (Array.ofFn fun t => idx t >>> (i + 1))
        (Array.ofFn fun t => #[P.encRow #[(P.commitRowTensor W Mopen coord pf (msg 0) rT β (idx t) t i).1,
          (P.commitRowTensor W Mopen coord pf (msg 0) rT β (idx t) t i).2]])
        (Array.ofFn (pf.commitPaths i)) = true := by
  have h' := (P.run_verifyWithTensor W Mopen coord g pf msg rT β idx).symm.trans h
  have hcom := ((Bool.and_eq_true _ _).mp h').2
  exact fun i hi => List.all_eq_true.mp hcom i (List.mem_range.mpr hi)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Per-round commit-path restoration list for binary `modelParams` over an abstract `shape`. -/
private noncomputable def comRestoreListBin
    (M : StarkModel F EF K) (sys : System F D_dig) (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (msg0 : Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) :
    List (Option (Array (List D_dig))) :=
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let basePf := modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  List.map (fun i : ℕ =>
    (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
      (P.commitDims i)
      (Array.ofFn fun k : Fin P.queries => idxM k >>> (i + 1))
      (Array.ofFn fun k : Fin P.queries =>
        #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT βM
            (idxM k) k i).1,
          (P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT βM
            (idxM k) k i).2]])
      (match pproof.openingProof.commitPhaseOpenings[i]? with
        | some o => o.openingProof | none => ⟨#[]⟩)).run g)
    (List.range P.rounds)

omit [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Compiled binary tensor verifier execution over an abstract `shape`. -/
private noncomputable def verBinRun
    (M : StarkModel F EF K) (sys : System F D_dig) (shape : ClaimShape)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) : Bool :=
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
    (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tensorCoord sys.fri shape)
    (modelProof M.toFieldModel sys.fri shape
      (pproof.withPaths inPaths comPaths).openingProof)
    msgM rT βM idxM).run g

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Binary pinned message view at round `j`. -/
private noncomputable def pinnedMsgBin
    (M : StarkModel F EF K) (sys : System F D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ζ z0 : EF) (pins : Array (Array EF)) (j : ℕ) :
    Compiled.Msg K D_dig (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length :=
  let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  let claims := openingClaimsPinned sys pproof ζ z0 pins
  view M.toFieldModel sys.fri shape
    (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
      (claimValues claims) pproof.openingProof j)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `commitChecks` under binary `modelParams` from `f₁` to `f₂`. -/
private theorem commitChecks_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (shape : ClaimShape)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    (coms : Array D_dig) (pts vals : Array EF) (ch : TensorChallenges EF)
    (inPaths comPaths : Array (Array (List D_dig)))
    (comL : List (Array (List D_dig)))
    (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
    (βM : ℕ → K)
    (idxM : Fin sys.fri.numQueries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig shape.length)
    (hmsgM : ∀ j, msgM j = view M.toFieldModel sys.fri shape
      (messages sys.fri shape coms pts vals pproof.openingProof j))
    (hfs : Fri.shapeOk (F := F) sys.fri shape coms pts vals pproof.openingProof = true)
    (hag0 : AgreesTensor M.toFieldModel sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM)
    (hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensor (F := F) sys.fri shape pts vals
        (pproof.withPaths #[] #[]).openingProof ch k.val).ok = true)
    (hcomPruned₁ : commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
          (·.rows)) = true)
    (hcomArr : comL.toArray = comPaths)
    (hcomM : (comRestoreListBin M sys shape pproof htwo (msgM 0) rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂)).mapM id = some comL)
    (hverRun₂ : verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
      (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true) :
    commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
      pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
          (·.rows)) = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ := (hasherOf_spongeToFS s₀ f₂).symm
  have hfs0 : Fri.shapeOk (F := F) sys.fri shape coms pts vals
      (pproof.withPaths #[] #[]).openingProof = true := by
    rw [withPaths_friShapeOk]; exact hfs
  unfold comRestoreListBin at hcomM
  obtain ⟨hcomLen, hcomGet⟩ := getElem_of_mapM_id_eq_some hcomM
  unfold verBinRun at hverRun₂
  have hverCom₂ := verifyWithTensor_bin_commit_of_run hverRun₂
  refine Exec.CompletenessChecks.commitChecks_of_open
    (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) fun i hi => ?_
  have hiP : i < P.rounds := hi
  simp only [Fri.commitChecks, List.all_eq_true, List.mem_range] at hcomPruned₁
  have hci := hcomPruned₁ i hi
  split at hci
  · next root o hroot ho =>
    let oP : CommitPhaseStep EF (PrunedPaths D_dig) := o
    have ho' : pproof.openingProof.commitPhaseOpenings[i]? = some oP := ho
    have hrowsEq :
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[#[((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).1,
              ((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).2]]).map
          (fun r => r.map fun row => Compiled.encRow M.leafEnc (row.map M.ext.toModel)) =
        Array.ofFn fun k : Fin P.queries =>
          #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).1,
            (P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).2]] := by
      rw [Exec.Checks.map_ofFn_pair_enc]
      congr 1; funext k
      have hqr := rows_queryResultTensor M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo) hfs0 hag0 k (hok_all k) hiP
      rw [withPaths_queryResultTensor] at hqr
      exact congrArg (fun p : K × K => #[Compiled.encRow M.leafEnc #[p.1, p.2]]) hqr
    have hidx_eq : (Array.ofFn fun k : Fin P.queries => idxM k >>> (i + 1)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k => ch.indices.getD k.val 0 >>> (i + 1)) := by
      congr 1; funext k; rw [hag0.index k]
    have hrest_i := hcomGet i
      (by rw [List.length_map, List.length_range]; exact hiP)
      (by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    simp only [List.getElem_map, List.getElem_range, run_restorePathsM, hhash₂, ho'] at hrest_i
    let paths := comL[i]'(by rw [hcomLen, List.length_map, List.length_range]; exact hiP)
    have hrest_com : restorePaths (friHasher M.toFieldModel (hasherOf fFS₂))
        #[⟨2, logMaxHeight sys.fri.logBlowup shape - i - 1⟩]
        (Array.ofFn (n := sys.fri.numQueries) fun k => ch.indices.getD k.val 0 >>> (i + 1))
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[#[((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).1,
              ((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
              k.val).rows.getD i (0, 0)).2]])
        oP.openingProof = some paths :=
      (restorePaths_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _).trans
        (by
          rw [← Exec.Checks.commitDims_modelParams M.toFieldModel sys.fri shape
            (M.wellFormed sys.fri shape htwo) i, ← hidx_eq, hrowsEq]
          exact hrest_i)
    have hpaths_eq : comPaths.getD i #[] = paths := by
      rw [← hcomArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_eq_getElem (by rw [hcomLen, List.length_map, List.length_range]; exact hiP),
        Option.getD_some]
    have hoU : (pproof.withPaths inPaths comPaths).openingProof.commitPhaseOpenings[i]? =
        some (CommitPhaseStep.mk oP.logArity oP.siblingValues paths) := by
      dsimp only [Proof.withPaths]
      rw [Array.getElem?_mapIdx, ho']
      dsimp only [Option.map]
      rw [hpaths_eq]
    have hpathsSz : paths.size = P.queries := by
      have h1 := restorePaths_size hrest_i
      simpa using h1
    have hver_i := hverCom₂ i hiP
    rw [hhash₂] at hver_i
    have hroot_eq : (msgM (i + 1)).commitRoot = root := by
      have hne0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
      have hle : i + 1 ≤ numRounds sys.fri shape := hiP
      rw [hmsgM (i + 1)]
      simp only [view, messages, hne0, ↓reduceIte, hle, Nat.add_sub_cancel]
      have hdig : digestsIn ((.digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then [] else
            [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) : RawMsg F EF D_dig) =
          [pproof.openingProof.commitPhaseCommits.getD i default] := by
        split_ifs <;> simp [digestsIn]
      rw [hdig]
      simp [Array.getD_eq_getD_getElem?, hroot]
    have hpathsEqU : Array.ofFn
          ((modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof).commitPaths i) =
        paths :=
      Exec.Checks.ofFn_commitPaths M.toFieldModel sys.fri shape i hoU hpathsSz
    have hrow_u : ∀ k : Fin P.queries,
        P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
          (modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths inPaths comPaths).openingProof)
          (msgM 0) rT βM (idxM k) k i =
        P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
          (modelProof M.toFieldModel sys.fri shape
            (pproof.withPaths #[] #[]).openingProof)
          (msgM 0) rT βM (idxM k) k i := fun k => by
      refine commitRowTensor_congr_bin ?_ ?_ _ _ _ _ _ _
      · funext b t
        simp only [modelProof, queryRows, Proof.withPaths]
        congr 2
        refine Array.ext (by simp) fun j h1 h2 => by simp [Array.getElem_map, Array.getElem_mapIdx]
      · funext j t
        simp only [modelProof, sibling, Proof.withPaths, Array.getElem?_mapIdx]
        cases pproof.openingProof.commitPhaseOpenings[j]? <;> rfl
    have hrowsU_eq :
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths inPaths comPaths).openingProof)
              (msgM 0) rT βM (idxM k) k i).1,
            (P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths inPaths comPaths).openingProof)
              (msgM 0) rT βM (idxM k) k i).2]]) =
        (Array.ofFn fun k : Fin P.queries =>
          #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).1,
            (P.commitRowTensor W Mopen (tensorCoord sys.fri shape)
              (modelProof M.toFieldModel sys.fri shape
                (pproof.withPaths #[] #[]).openingProof)
              (msgM 0) rT βM (idxM k) k i).2]]) :=
      congrArg Array.ofFn (funext fun k =>
        congrArg (fun p : K × K => #[P.encRow #[p.1, p.2]]) (hrow_u k))
    have hver_i' := verifyOpenings_eq_true_of_eq (hasherOf fFS₂) hroot_eq
      (Exec.Checks.commitDims_modelParams M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo) i)
      hidx_eq (hrowsU_eq.trans hrowsEq.symm) hpathsEqU hver_i
    refine ⟨root, oP, hroot, ho', ?_⟩
    have hrows_simp :
        (Array.ofFn (n := sys.fri.numQueries) fun t =>
          #[#[(((Array.ofFn fun k : Fin sys.fri.numQueries =>
              queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
                (·.rows)).getD t.val []).getD i (0, 0) |>.1,
            (((Array.ofFn fun k : Fin sys.fri.numQueries =>
              queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch k.val).map
                (·.rows)).getD t.val []).getD i (0, 0) |>.2]]) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          #[#[((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
                k.val).rows.getD i (0, 0)).1,
            ((queryResultTensor (F := F) sys.fri shape pts vals pproof.openingProof ch
                k.val).rows.getD i (0, 0)).2]]) := by
      congr 1; funext t; simp only [Exec.Checks.getD_map_ofFn]
    rw [hrows_simp]
    exact prunedMmcs_of_restore hrest_com
      ((Exec.Checks.verifyOpenings_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_i')
  · exact absurd hci (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: construct `AgreesTensor` from `transcriptFromTensor` and transcript answers (binary). -/
private theorem agreesTensor_of_transcript_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig) (ms₁ : ℕ → RawMsg F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => view M.toFieldModel sys.fri shape
        (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2))),
      UAtTensor ms₁
        ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
          ((claimValues claims).toList.map .ext)) 5 (ms₁ 5) false 0 0 →
      0 < tensorNumChallenges W + tensorNumChallenges Mopen →
      (∀ i < numRounds sys.fri shape,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)])) →
      ms₁ (5 + 1 + numRounds sys.fri shape) =
        finalMessage (numRounds sys.fri shape) pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) →
      pproof.openingProof.finalPoly.size ≠ 0 →
      (∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j = Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j) →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM
        (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
        (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) := by
  intro fFS₁ shape P W Mopen claims ch msgM t ha5 hpos hmC hmF hfinal hans_t
  obtain ⟨hcol, hopen, hcolW, hopenW, hβ, _, hidx⟩ :=
    transcriptTailTensor_ufreeTensor fFS₁ M.toFieldModel sys.fri shape pproof.openingProof
      5 ha5 hpos hmC hmF hfinal
  change ch.schedule.colChallenges = _ at hcol
  change ch.schedule.openChallenges = _ at hopen
  change ch.betas = _ at hβ
  change ch.indices = _ at hidx
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  refine
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => ?_
      openChals := fun b => ?_
      beta := fun i hi => ?_
      index := fun k => ?_ }
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
    have hg : ch.schedule.colChallenges[b.val]'hlt =
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt b.val) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt k))
        (tensorNumChallenges W) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · dsimp only [tensorChalOfAns]
    rw [hans_t 5 (by omega)]
    have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
    have hg : ch.schedule.openChallenges[b.val]'hlt =
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + b.val)) := by
      have := Cryptix.CertiFRI.Exec.Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj
          ((Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ 5).fieldAt (tensorNumChallenges W + k)))
        (tensorNumChallenges Mopen) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · have hi' : i < P.rounds := hi
    rw [ite_eq_left hi', tFieldAt, hans_t (6 + i) (by omega), hβ,
      Cryptix.CertiFRI.Exec.Transcript.getD_map_range, ite_eq_left hi, Function.surjInv_eq M.surj]
  · rw [hans_t (6 + P.rounds) (by omega), hidx, Cryptix.CertiFRI.Exec.Transcript.getD_map_range,
      ite_eq_left k.isLt]
    rfl

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: lift unpruned binary `verifyClaimsFromTensor` acceptance on `f₁` to compiled
`P.verifyWithTensor` acceptance on `projHashFun f₁`. -/
private theorem verRun_of_unprune_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    (f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (st : UStateTensor F EF D_dig)
    (inPaths comPaths : Array (Array (List D_dig))) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let ch := transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri shape
      (claimValues claims) pproof.openingProof
    let msgM : ℕ → Compiled.Msg K D_dig shape.length :=
      fun j => view M.toFieldModel sys.fri shape
        (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) pproof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin P.queries → ℕ),
      claimShape claims = shape →
      Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) (pproof.withPaths #[] #[]).openingProof
        ch msgM rT βM idxM →
      verifyClaimsFromTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
        (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri claims
        (pproof.withPaths inPaths comPaths).openingProof = true →
      (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
        (tensorCoord sys.fri shape)
        (modelProof M.toFieldModel sys.fri shape (pproof.withPaths inPaths comPaths).openingProof)
        msgM rT βM idxM).run (Cryptix.CertiFRI.Sponge.projHashFun f₁) = true := by
  intro fFS₁ shape P W Mopen claims ch msgM rT βM idxM hsh hfs hag0 hvUnp₁
  simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at hvUnp₁
  have hvtUnp₁ : verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch = true := by
    have haux : ∀ sh, sh = shape →
        verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof
          (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) st sys.fri sh
            (claimValues claims) (pproof.withPaths inPaths comPaths).openingProof) = true →
        verifyWithTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          (pproof.withPaths inPaths comPaths).openingProof ch = true := by
      rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hvUnp₁.2.2
  have hfsU : Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof = true := by
    rw [withPaths_friShapeOk]; exact hfs
  have hagU : AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims)
      (pproof.withPaths inPaths comPaths).openingProof ch msgM rT βM idxM :=
    { msg := fun j _ => congrArg (view M.toFieldModel sys.fri shape) (by cases j <;> rfl)
      colSize := hag0.colSize
      openSize := hag0.openSize
      colWeights := hag0.colWeights
      openWeights := hag0.openWeights
      colChals := hag0.colChals
      openChals := hag0.openChals
      beta := hag0.beta
      index := hag0.index }
  obtain ⟨_, hmc⟩ := modelChecksTensor_of_verifyWithTensor M.toFieldModel sys.fri shape
    (M.wellFormed sys.fri shape htwo) (hasherOf fFS₁) hfsU hagU hvtUnp₁
  exact (P.run_verifyWithTensor W Mopen (tensorCoord sys.fri shape)
    (Cryptix.CertiFRI.Sponge.projHashFun f₁) _ _ _ _ _).trans hmc

omit [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer `verifyWithTensor` across two pruned MMCS hasher pairs. -/
private theorem verifyWithTensor_transfer
    (inH₁ inH₂ : MerkleHasher F D_dig) (friH₁ friH₂ : MerkleHasher EF D_dig)
    (params : FriParams) (shape : ClaimShape) (commitments : Array D_dig)
    (points values : Array EF)
    (proof : FriProof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (ch : TensorChallenges EF)
    (hvt₁ : verifyWithTensor (prunedMmcs inH₁) (prunedMmcs friH₁) params shape commitments
      points values proof ch = true)
    (hin : inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices =
      true →
      inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices = true)
    (hcom : (∀ k : Fin params.numQueries,
        (queryResultTensor (F := F) params shape points values proof ch k.val).ok = true) →
      commitChecks (prunedMmcs friH₁) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows)) = true →
      commitChecks (prunedMmcs friH₂) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows)) = true) :
    verifyWithTensor (prunedMmcs inH₂) (prunedMmcs friH₂) params shape commitments points values
      proof ch = true := by
  have hsplit : (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₁) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensor (F := F) params shape points values proof ch k.val).all (·.ok)
      && commitChecks (prunedMmcs friH₁) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows))) =
      true := hvt₁
  simp only [Bool.and_eq_true] at hsplit
  obtain ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin₁⟩, hqOk⟩, hcom₁⟩ := hsplit
  have hok_all : ∀ k : Fin params.numQueries,
      (queryResultTensor (F := F) params shape points values proof ch k.val).ok = true := fun k => by
    have h := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    rwa [Array.getElem_ofFn] at h
  show (ch.powOk && ch.indices.size == params.numQueries
      && (List.range params.numQueries).all (fun k =>
        decide (ch.indices.getD k 0 < 2 ^ logMaxHeight params.logBlowup shape))
      && inputChecks (prunedMmcs inH₂) params shape commitments proof.inputOpenings ch.indices
      && (Array.ofFn fun k : Fin params.numQueries =>
        queryResultTensor (F := F) params shape points values proof ch k.val).all (·.ok)
      && commitChecks (prunedMmcs friH₂) params.numQueries (logMaxHeight params.logBlowup shape)
        (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin params.numQueries =>
          queryResultTensor (F := F) params shape points values proof ch k.val).map (·.rows))) =
      true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpowB, hidxSzB⟩, hidxLtB⟩, hin hin₁⟩, hqOk⟩, hcom hok_all hcom₁⟩

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Extract the per-round commit-path restoration list from `restorePinnedPathsHashM`. -/
private theorem restorePinnedPathsHashM_com
    (M : StarkModel F EF K) (sys : System F D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width)
      (5 + ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2)))
    (ζ z0 : EF) (hζ_t : rep M (tFieldAt (chalsOf t) 4) = ζ)
    (hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x)
    (inPaths comPaths : Array (Array (List D_dig)))
    (h : (restorePinnedPathsHashM M sys pproof pins htwo t).run g = some (inPaths, comPaths)) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
    let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
    let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
    ∃ comL, comL.toArray = comPaths ∧
      (comRestoreListBin M sys shape pproof htwo (pinnedMsgBin M sys pproof ζ z0 pins 0) rT βM
        idxM g).mapM id = some comL := by
  subst hζ_t; subst hz0_t
  rw [restorePinnedPathsHashM, run_bind, run_bind] at h
  split at h
  · next _ comL _ hcomM =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [run_mapM_oc] at hcomM
    exact ⟨comL, h.2, hcomM⟩
  · rw [run_pure] at h
    exact absurd h (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer binary `inputChecks` from `f₁` to `f₂` via `restorePinnedPathsHashM` and
`P.verifyWithTensor`. -/
private theorem restore_hin_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgBin M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      (∀ k, idxM k = ch.indices.getD k.val 0) →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true →
      (restorePinnedPathsHashM M sys pproof pins htwo t).run (Cryptix.CertiFRI.Sponge.projHashFun f₂) =
        some (inPaths, comPaths) →
      verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      inputChecks (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri shape (claims.map (·.commitment)) pproof.openingProof.inputOpenings ch.indices =
          true := by
  intro shape P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hidxM hinPruned₁ hrestRun₂ hverRun₂
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf (spongeToFS s₀ f₂) :=
    (hasherOf_spongeToFS s₀ f₂).symm
  rw [restorePinnedPathsHashM, run_bind, run_bind] at hrestRun₂
  split at hrestRun₂
  · next inL _ hinM _ =>
    rw [run_pure, Option.some.injEq, Prod.mk.injEq] at hrestRun₂
    rw [run_mapM_oc] at hinM
    unfold verBinRun at hverRun₂
    have hverIn₂ := verifyWithTensor_bin_input_of_run hverRun₂
    exact inputChecks_congr_bin s₀ M sys pproof pins htwo ζ z0 ch inPaths comPaths inL idxM msgM
      rfl hidxM hinPruned₁ hrestRun₂.1 hinM (fun b => by rw [← hhash₂]; exact hverIn₂ b)
  · rw [run_pure] at hrestRun₂
    exact absurd hrestRun₂ (by simp)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer binary `commitChecks` from `f₁` to `f₂` via `restorePinnedPathsHashM` and
`P.verifyWithTensor`. -/
private theorem restore_hcom_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgBin M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      (∀ k : Fin sys.fri.numQueries,
        (queryResultTensor (F := F) sys.fri shape (claimPoints claims) (claimValues claims)
          pproof.openingProof ch k.val).ok = true) →
      commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensor (F := F) sys.fri shape (claimPoints claims) (claimValues claims)
            pproof.openingProof ch k.val).map (·.rows)) = true →
      (restorePinnedPathsHashM M sys pproof pins htwo t).run (Cryptix.CertiFRI.Sponge.projHashFun f₂) =
        some (inPaths, comPaths) →
      verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      commitChecks (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        sys.fri.numQueries (logMaxHeight sys.fri.logBlowup shape) (numRounds sys.fri shape)
        pproof.openingProof.commitPhaseCommits pproof.openingProof.commitPhaseOpenings ch.indices
        ((Array.ofFn fun k : Fin sys.fri.numQueries =>
          queryResultTensor (F := F) sys.fri shape (claimPoints claims) (claimValues claims)
            pproof.openingProof ch k.val).map (·.rows)) = true := by
  intro shape P W Mopen claims msgM t inPaths comPaths rT βM idxM
    hζ_t hz0_t hfs hag0 hok hcomPruned₁ hrestRun₂ hverRun₂
  obtain ⟨comL, hcomArr, hcomM⟩ := restorePinnedPathsHashM_com M sys pproof pins htwo t ζ z0
    hζ_t hz0_t (Cryptix.CertiFRI.Sponge.projHashFun f₂) inPaths comPaths hrestRun₂
  have f0 := commitChecks_congr_bin s₀ M sys shape (f₁ := f₁) (f₂ := f₂) pproof htwo
    (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) ch inPaths comPaths comL
    rT βM idxM msgM
  have f1 := f0 (fun _ => rfl) hfs hag0
    (fun k => by rw [withPaths_queryResultTensor]; exact hok k)
  exact f1 hcomPruned₁ hcomArr hcomM hverRun₂

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper: transfer binary `verifyWithTensor` from `f₁` to `f₂` given matching restored paths and
compiled verifier acceptance on `f₂`. -/
private theorem verifyWithTensor_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (ζ z0 : EF) (ch : TensorChallenges EF) :
    let shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaimsPinned sys pproof ζ z0 pins
    let msgM := pinnedMsgBin M sys pproof ζ z0 pins
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (5 + (P.rounds + 2)))
      (inPaths comPaths : Array (Array (List D_dig))),
      let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5)
      let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0
      let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
      rep M (tFieldAt (chalsOf t) 4) = ζ →
      rep M (tFieldAt (chalsOf t) 0) = z0 →
      Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true →
      AgreesTensor M.toFieldModel sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims)
        (pproof.withPaths #[] #[]).openingProof ch msgM rT βM idxM →
      verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁)))) sys.fri shape
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true →
      (restorePinnedPathsHashM M sys pproof pins htwo t).run (Cryptix.CertiFRI.Sponge.projHashFun f₂) =
        some (inPaths, comPaths) →
      verBinRun M sys shape pproof htwo inPaths comPaths msgM rT βM idxM
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂)))) sys.fri shape
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof ch = true :=
  fun t inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁ hrestRun₂ hverRun₂ =>
    verifyWithTensor_transfer _ _ _ _ sys.fri _ _ _ _ _ ch hvt₁
      (fun hin₁ => restore_hin_congr_bin s₀ M sys pproof pins htwo ζ z0 ch t inPaths comPaths
        (fun k => hag0.index k) hin₁ hrestRun₂ hverRun₂)
      (fun hok hcom₁ => restore_hcom_congr_bin s₀ M sys pproof pins htwo ζ z0 ch t inPaths comPaths
        hζ_t hz0_t hfs hag0 hok hcom₁ hrestRun₂ hverRun₂)

/-- Helper: binary-arity `checkAfterChallengesPinned` congruence from `shardCompPinnedBinSponge`
outcome. -/
theorem checkAfterChallengesPinned_congr_bin
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (hfixed : sys.FixedOk)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hpm : digestsIn pm = [])
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D_dig K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompPinnedBinSponge s₀ M sys B pproof m0 pm mid pins) l₀ b l₁)
    (hf₁ : ∀ x y, l₁.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l₁.dlookup x = some y → f₂ x = y)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hz0 : z0 = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) 2).field)
    (hs : UAtTensor
      (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
        (fsTranscriptA (spongeToFS s₀ f₁)
          (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j))
      s 3 (.ext γ :: mid) false 0 0)
    (hcheck₁ : checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      (uChallengerTensor (spongeToFS s₀ f₁) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    (∀ j < 5,
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₁)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₁)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j =
      Cryptix.CertiFRI.Exec.Transcript.answer (spongeToFS s₀ f₂)
        (fun j => nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins j
          (fsTranscriptA (spongeToFS s₀ f₂)
            (nextMsgPinned false M sys (pproof.withPaths #[] #[]) m0 pm mid pins) j)) j) ∧
    checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      (uChallengerTensor (spongeToFS s₀ f₂) M.toFieldModel) sys pproof s β γ acc z0 pins = true := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) false
    M sys (pproof.withPaths #[] #[]) m0 pm mid pins
  set ms₁ := fun j => next j (fsTranscriptA fFS₁ next j)
  obtain ⟨htwo, inPaths, comPaths, hrestRun₁, hcheckUnp₁⟩ :=
    unprune_checkPinned M sys hfixed fFS₁ pproof m0 pm mid pins hshape hpins β γ acc z0 s hz0 hγ hs
      hcheck₁
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  set P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  set rMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  unfold shardCompPinnedBinSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f₁ hder hf₁
      (fun j _ => digestsIn_nextMsgPinned_le false M sys B _ m0 pm mid pins hm0 hpm hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hf₁' : ∀ x y, l'.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₂' : ∀ x y, l'.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h (hrestOut.prefix.trans hver.prefix))
    have hf₁'' : ∀ x y, l''.dlookup x = some y → f₁ x = y :=
      fun x y h => hf₁ x y (dlookup_of_prefix h hver.prefix)
    have hf₂'' : ∀ x y, l''.dlookup x = some y → f₂ x = y :=
      fun x y h => hf₂ x y (dlookup_of_prefix h hver.prefix)
    obtain ⟨_, _, htl₁, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₁ hder hf₁' hr_le
    obtain ⟨_, _, htl₂, _, _⟩ := outcome_deriveSpongeA (l_fin := l₁) (r := rMax) f₂ hder hf₂' hr_le
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hf₁''
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge, htl₁, hrestRun₁ _ (hasherOf_spongeToFS s₀ f₁).symm] at h1
      exact h1.symm
    subst hoptEq
    dsimp only at hver
    obtain ⟨_, hans_eq, hans_ms1⟩ := answer_congr_of_fsTranscript_eq next htl₁ htl₂
    refine ⟨fun j hj => hans_eq j (by omega), ?_⟩
    obtain ⟨hmc_eq, hζ_val, ha5⟩ := mainChallenges_congr_pinned false s₀ M sys pproof m0 pm mid
      pins hshape γ z0 s hz0 hγ hs (fun j hj => hans_ms1 j (by omega))
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte]
      at hcheck₁ hcheckUnp₁ ⊢
    change (((zetaOk pproof (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true ∧
          pinningPointOk sys.fri.logBlowup pproof z0 = true) ∧
        tensorCapOk sys.fri (claimShape (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)) = true) ∧
      verifyClaimsFromTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel)
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).state sys.fri
        (openingClaimsPinned sys pproof
          (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta z0 pins)
        pproof.openingProof = true) ∧
      constraintsOk sys pproof β γ acc
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).alpha
        (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) s pproof).zeta = true
    rw [← hmc_eq]
    set mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) s pproof
    set claims := openingClaimsPinned sys pproof mc.zeta z0 pins
    obtain ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, hv₁⟩, hconstr⟩ := hcheck₁
    refine ⟨⟨⟨⟨hzetaOk, hpinOk⟩, hcapOk⟩, ?_⟩, hconstr⟩
    have hsh : claimShape claims = shape := by
      rw [claimShape_openingClaimsPinned sys pproof hshape hfixed mc.zeta z0 pins hpins,
        ← M.degree_eq]
    have hact_ne : ¬ (activeIndices pproof.active).isEmpty := by
      have h := hshape
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
    have hpos : 0 < tensorNumChallenges W + tensorNumChallenges Mopen :=
      pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne pproof.logDegrees
    simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at hv₁ ⊢
    obtain ⟨hwu, hfs_c, hvt₁⟩ := hv₁
    refine ⟨hwu, hfs_c, ?_⟩
    have hfs : Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true :=
      hsh ▸ (hfs_c : Fri.shapeOk (F := F) sys.fri (claimShape claims) (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true)
    have hfinal : pproof.openingProof.finalPoly.size ≠ 0 := by
      have h := hfs
      simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.2]
      exact (Nat.two_pow_pos _).ne'
    have hmC : ∀ i < numRounds sys.fri shape,
        ms₁ (5 + 1 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
      rw [show 5 + 1 + i = i + 6 by omega]
      show messages sys.fri shape #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
      rw [messages, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
        Nat.add_sub_cancel]
      rfl
    have hmF : ms₁ (5 + 1 + numRounds sys.fri shape) =
        finalMessage (numRounds sys.fri shape) pproof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
      rw [show 5 + 1 + numRounds sys.fri shape = numRounds sys.fri shape + 6 by omega]
      show messages sys.fri shape #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
        (numRounds sys.fri shape + 1) = _
      rw [messages, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
      rfl
    have hPr : P.rounds = numRounds sys.fri shape := rfl
    have htail_eq :
        transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          (claimValues claims) pproof.openingProof =
        transcriptFromTensor (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri shape
          (claimValues claims) pproof.openingProof :=
      uChallengerTensor_transcriptTail_congr M.toFieldModel sys.fri shape pproof.openingProof
        5 ha5 hpos hmC hmF hfinal (fun j hj => hans_ms1 (5 + j) (by rw [hPr]; omega))
    have hans_t : ∀ j < 5 + (P.rounds + 2), tAnsAt (chalsOf t) j =
        Cryptix.CertiFRI.Exec.Transcript.answer fFS₁ ms₁ j := fun j hj => by
      rw [htl₁]; exact tAnsAt_chalsOf_fsTranscriptA_S fFS₁ next hj
    have hag0 := agreesTensor_of_transcript_bin s₀ M sys f₁ pproof pins htwo mc.zeta z0 mc.state
      ms₁ t ha5 hpos hmC hmF hfinal hans_t
    have hζ_t : rep M (tFieldAt (chalsOf t) 4) = mc.zeta := by
      show rep M (tAnsAt (chalsOf t) 4).field = _
      rw [hans_t 4 (by omega), hζ_val]
    have hz0_t : rep M (tFieldAt (chalsOf t) 0) = z0 := by
      show rep M (tAnsAt (chalsOf t) 0).field = _
      rw [hans_t 0 (by omega), hz0]; rfl
    have hrestRun₂ : (restorePinnedPathsHashM M sys pproof pins htwo t).run
        (Cryptix.CertiFRI.Sponge.projHashFun f₂) = some (inPaths, comPaths) := by
      have h := hrestOut.run_eq hf₂''
      rwa [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h
    have hverRun₁ := verRun_of_unprune_bin s₀ M sys f₁ pproof pins htwo mc.zeta z0 mc.state
      inPaths comPaths _ _ _ hsh hfs hag0 hcheckUnp₁.1.2
    have hverRun₂ :
        verBinRun M sys shape pproof htwo inPaths comPaths
          (pinnedMsgBin M sys pproof mc.zeta z0 pins)
          (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 5))
          (fun i => if i < P.rounds then tFieldAt (chalsOf t) (6 + i) else 0)
          (fun k => (tAnsAt (chalsOf t) (6 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)
          (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true := by
      unfold verBinRun pinnedMsgBin
      have h1 := hver.run_eq hf₁
      have h2 := hver.run_eq hf₂
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h1 h2
      have hmsg_eq : (fun j => view M.toFieldModel sys.fri shape
          (messages sys.fri shape
            ((openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins).map
              (·.commitment))
            (claimPoints (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (claimValues (openingClaimsPinned sys (pproof.withPaths inPaths comPaths)
              (rep M (tFieldAt (chalsOf t) 4)) (rep M (tFieldAt (chalsOf t) 0)) pins))
            (pproof.withPaths inPaths comPaths).openingProof j)) =
          (fun j => view M.toFieldModel sys.fri shape
            (messages sys.fri shape (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) pproof.openingProof j)) := by
        funext j; rw [hζ_t, hz0_t]; rfl
      rw [hmsg_eq] at h1 h2
      have hb : b = true := Eq.trans h1.symm hverRun₁
      exact Eq.trans h2 hb
    have hvt₁' : verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
        (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
          (claimValues claims) pproof.openingProof) = true := by
      exact (show ∀ sh, sh = shape →
          verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri sh
              (claimValues claims) pproof.openingProof) = true →
          verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensor (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri shape
              (claimValues claims) pproof.openingProof) = true by
        rintro _ rfl h; exact h) (claimShape claims) hsh hvt₁
    have hvt₂ := verifyWithTensor_congr_bin s₀ M sys pproof pins htwo mc.zeta z0 _ t
      inPaths comPaths hζ_t hz0_t hfs hag0 hvt₁' hrestRun₂ hverRun₂
    suffices ∀ (sh : ClaimShape), sh = shape →
        verifyWithTensor (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) pproof.openingProof
          (transcriptFromTensor (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri sh
            (claimValues claims) pproof.openingProof) = true from
      this (claimShape claims) hsh
    rintro sh rfl
    rw [← htail_eq]
    exact hvt₂

end AcceptCongrBin

end Cryptix.CertiFRI.Qrom
