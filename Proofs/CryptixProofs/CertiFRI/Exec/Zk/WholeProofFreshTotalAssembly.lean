import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTotal
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTranscript
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshGuarded

/-!
# The counted freshness of the memoized prover, assembled

The phase theorems of `WholeProofFreshGuarded.lean` at the invariant `GoodS`: the state is
anchored in the log (`Anch`), not exhausted, and its input has at least `32` bytes. Commitments
and observations keep it (`goodS_carries`); each transcript draw ends outside it with a small
probability:

* `prob_not_goodS_lookup`, `prob_not_goodS_ext3`: from a state that hashes next with a fresh
  query, at `epsD m + epsD (m + extQ)` and `epsD m` (a bad answer, or exhaustion);
* `prob_not_goodS_scheduleO`: the schedule, at `qBnd N m` plus its exhaustion;
* `prob_not_goodS_powCheckMO`: a proof of work, at `qBnd (8 fuel + 8) m` (it never exhausts);
* `prob_not_goodS_beta`: a folding challenge after a proof of work, at `qBnd extQ m` plus
  `3 · rejectProb 253 + N₃ (m + N₃) / 2^256` (its start holds words of an answer).

The input lengths are tracked deterministically: a draw leaves its input or the bytes of an
answer (`InpFrom`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.DigestWords
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Input lengths -/

section Len

/-- The input of `s` has at least `32` bytes. -/
def Len32 (s : ChallengerState) : Prop := 32 ≤ (bl s.input).length

theorem len_observe3 (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (bl s.input).length ≤ (bl (s.observe3 o).input).length := by
  cases o <;>
  · show (bl s.input).length ≤ (bl (s.input ++ _)).length
    rw [bl_append, List.length_append]
    omega

theorem Len32.observe3 {s : ChallengerState} (h : Len32 s)
    (o : Observation Goldilocks GoldilocksExt3 Digest) : Len32 (s.observe3 o) :=
  h.trans (len_observe3 s o)

theorem Len32.obs3 : ∀ (os : List (Observation Goldilocks Ext Digest)) {s : ChallengerState},
    Len32 s → Len32 (obs3 s os)
  | [], _, h => h
  | o :: os, _, h => Len32.obs3 os (h.observe3 o)

theorem len32_obs3_of_mem {d : Digest} :
    ∀ (os : List (Observation Goldilocks Ext Digest)) (s : ChallengerState),
      Observation.digest d ∈ os → Len32 (obs3 s os)
  | [], _, h => absurd h List.not_mem_nil
  | o :: os, s, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Len32.obs3 os (len_observe_digest s d)
    · exact len32_obs3_of_mem os (s.observe3 o) h

/-- The input of `s'` is that of `s`, or the bytes of a digest. -/
def InpFrom (s s' : ChallengerState) : Prop :=
  s'.input = s.input ∨ ∃ d : Digest, s'.input = d.toBytes

theorem InpFrom.refl (s : ChallengerState) : InpFrom s s := Or.inl rfl

theorem InpFrom.trans {s₀ s₁ s₂ : ChallengerState} (h₁ : InpFrom s₀ s₁) (h₂ : InpFrom s₁ s₂) :
    InpFrom s₀ s₂ := by
  rcases h₂ with h₂ | h₂
  · rw [InpFrom, h₂]
    exact h₁
  · exact Or.inr h₂

theorem InpFrom.len32 {s s' : ChallengerState} (h : InpFrom s s') (hs : Len32 s) : Len32 s' := by
  rcases h with h | ⟨d, h⟩
  · unfold Len32
    rw [h]
    exact hs
  · unfold Len32
    rw [h, ByteZk.bl_digest_length]

theorem outcome_of_withCount {α : Type} {c : OracleComp ByteAns α} {l l' : Log ByteAns}
    {a : α × ℕ} (h : Outcome (withCount c) l a l') : Outcome c l a.1 l' := by
  rw [← withCount_map_fst c]
  exact outcome_bind.mpr ⟨a, l', h, rfl, rfl⟩

variable (sep : DomainSep)

theorem inp_sampleByteO {s : ChallengerState} {l l' : Log ByteAns} {r : UInt8 × ChallengerState}
    (h : Outcome (sampleByteO sep s) l r l') : InpFrom s r.2 := by
  obtain ⟨input, output, ex⟩ := s
  cases output with
  | cons b o =>
    obtain ⟨rfl, -⟩ := h
    exact Or.inl rfl
  | nil =>
    have key : ∀ y : Digest,
        InpFrom ⟨input, [], ex⟩
          (ChallengerState.sampleByte (fun _ => y.toBytes) ⟨input, [], ex⟩).2 :=
      fun y => Or.inr ⟨y, sampleByte_input_of_nil (fun _ => y.toBytes) rfl⟩
    cases hx : l.dlookup (sep.transcriptInput input) with
    | some y =>
      have h' : Outcome (.queryBind (sep.transcriptInput input) fun d : Digest =>
          .pure (ChallengerState.sampleByte (fun _ => d.toBytes) ⟨input, [], ex⟩)) l r l' := h
      rw [outcome_queryBind_of_lookup hx] at h'
      obtain ⟨rfl, -⟩ := h'
      exact key y
    | none =>
      have h' : Outcome (.queryBind (sep.transcriptInput input) fun d : Digest =>
          .pure (ChallengerState.sampleByte (fun _ => d.toBytes) ⟨input, [], ex⟩)) l r l' := h
      rw [outcome_queryBind_of_fresh hx] at h'
      obtain ⟨y, rfl, -⟩ := h'
      exact key y

theorem inp_sampleBytesO : ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState)
    (l l' : Log ByteAns) (r : UInt64 × ChallengerState),
    Outcome (sampleBytesO sep count shift acc s) l r l' → InpFrom s r.2
  | 0, _, _, _, _, _, _, h => by
    obtain ⟨rfl, -⟩ := h
    exact InpFrom.refl _
  | count + 1, shift, acc, s, l, l', r, h => by
    obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h
    exact (inp_sampleByteO sep h₁).trans (inp_sampleBytesO count _ _ p.2 l₁ l' r h₂)

theorem inp_sampleBaseWithO : ∀ (n : ℕ) (s : ChallengerState) (l l' : Log ByteAns)
    (r : Option (Goldilocks × ChallengerState)),
    Outcome (sampleBaseWithO sep n s) l r l' → ∀ a s', r = some (a, s') → InpFrom s s'
  | 0, _, _, _, _, h, a, s', he => by
    obtain ⟨rfl, -⟩ := h
    cases he
  | n + 1, s, l, l', r, h, a, s', he => by
    cases hex : s.exhausted
    · have e : sampleBaseWithO sep (n + 1) s = (sampleBytesO sep 8 0 0 s).bind fun p =>
          match Goldilocks.ofCanonical? p.1 with
          | some a => .pure (some (a, p.2))
          | none => sampleBaseWithO sep n p.2 := by
        simp only [sampleBaseWithO, hex, Bool.false_eq_true, ↓reduceIte]
        try rfl
      have h' := h
      rw [e] at h'
      obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h'
      have hp := inp_sampleBytesO sep 8 0 0 s l l₁ p h₁
      cases hc : Goldilocks.ofCanonical? p.1 with
      | some b =>
        rw [hc] at h₂
        obtain ⟨rfl, -⟩ := h₂
        cases he
        exact hp
      | none =>
        rw [hc] at h₂
        exact hp.trans (inp_sampleBaseWithO n p.2 l₁ l' r h₂ a s' he)
    · have e : sampleBaseWithO sep (n + 1) s = .pure none := by
        simp only [sampleBaseWithO, hex, ↓reduceIte]
      have h' := h
      rw [e] at h'
      obtain ⟨rfl, -⟩ := h'
      cases he

theorem inp_sampleExt3O {s : ChallengerState} {l l' : Log ByteAns}
    {r : GoldilocksExt3 × ChallengerState} (h : Outcome (sampleExt3O sep s) l r l') :
    InpFrom s r.2 := by
  unfold sampleExt3O at h
  obtain ⟨r₀, l₀, h₀, h₁⟩ := outcome_bind.mp h
  rcases r₀ with _ | ⟨c0, s₁⟩
  · obtain ⟨rfl, -⟩ := h₁
    exact Or.inl rfl
  have i₁ := inp_sampleBaseWithO sep _ s l l₀ _ h₀ c0 s₁ rfl
  obtain ⟨r₁, l₁', h₂, h₃⟩ := outcome_bind.mp h₁
  rcases r₁ with _ | ⟨c1, s₂⟩
  · obtain ⟨rfl, -⟩ := h₃
    exact Or.inl rfl
  have i₂ := inp_sampleBaseWithO sep _ s₁ l₀ l₁' _ h₂ c1 s₂ rfl
  obtain ⟨r₂, l₂', h₄, h₅⟩ := outcome_bind.mp h₃
  rcases r₂ with _ | ⟨c2, s₃⟩
  · obtain ⟨rfl, -⟩ := h₅
    exact Or.inl rfl
  have i₃ := inp_sampleBaseWithO sep _ s₂ l₁' l₂' _ h₄ c2 s₃ rfl
  obtain ⟨rfl, -⟩ := h₅
  exact i₁.trans (i₂.trans i₃)

theorem inp_sampleExtManyO : ∀ (k : ℕ) (s : ChallengerState) (l l' : Log ByteAns)
    (r : List GoldilocksExt3 × ChallengerState),
    Outcome (sampleExtManyO sep k s) l r l' → InpFrom s r.2
  | 0, _, _, _, _, h => by
    obtain ⟨rfl, -⟩ := h
    exact InpFrom.refl _
  | k + 1, s, l, l', r, h => by
    obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨q, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
    obtain ⟨rfl, -⟩ := h₄
    exact (inp_sampleExt3O sep h₁).trans (inp_sampleExtManyO k p.2 l₁ l₂ q h₃)

theorem inp_scheduleO {s : ChallengerState} {mw mo : ℕ} {l l' : Log ByteAns}
    {r : TensorSchedule GoldilocksExt3 × ChallengerState}
    (h : Outcome (scheduleO sep s mw mo) l r l') : InpFrom s r.2 := by
  unfold scheduleO at h
  obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨q, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := h₄
  exact (inp_sampleExtManyO sep _ s l l₁ p h₁).trans (inp_sampleExtManyO sep _ p.2 l₁ l₂ q h₃)

theorem len32_lookup {s : ChallengerState} {l l' : Log ByteAns}
    {r : GoldilocksExt3 × GoldilocksExt3 × ChallengerState} (hs : Len32 s)
    (h : Outcome (lookupChallengesO sep s) l r l') : Len32 r.2.2 := by
  unfold lookupChallengesO at h
  obtain ⟨b, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨g, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := h₄
  exact (((inp_sampleExt3O sep h₃).len32
    (((inp_sampleExt3O sep h₁).len32 hs).observe3 _)).observe3 _)

theorem inp_powCheckMO {bits fuel : ℕ} {s : ChallengerState} {l l' : Log ByteAns}
    {r : Goldilocks × Bool × ChallengerState} (h : Outcome (powCheckMO sep bits fuel s) l r l') :
    InpFrom s r.2.2 := by
  rcases powCheckMO_state sep h with h' | ⟨d, h'⟩
  · rw [InpFrom, h']
    exact Or.inl rfl
  · exact Or.inr ⟨d, by rw [h', wordsState_input]⟩

theorem powCheckMO_not_exhausted {bits fuel : ℕ} {s : ChallengerState} {l l' : Log ByteAns}
    {r : Goldilocks × Bool × ChallengerState} (hs : s.exhausted = false)
    (h : Outcome (powCheckMO sep bits fuel s) l r l') : r.2.2.exhausted = false := by
  rcases powCheckMO_state sep h with h' | ⟨d, h'⟩
  · rw [h']
    exact hs
  · rw [h']
    rfl

end Len

/-! ## The invariant -/

section Inv

/-- **The invariant of the honest run**: anchored, not exhausted, an input of at least `32`
bytes. -/
def GoodS (s : ChallengerState) (l : Log ByteAns) : Prop :=
  Anch .v6ZkSingle s l ∧ s.exhausted = false ∧ Len32 s

theorem goodS_carries : InvCarries GoodS :=
  ⟨fun h hc ho => ⟨h.1.of_commit hc ho, h.2.1, h.2.2⟩,
    fun os _ _ h => ⟨h.1.obs3 os, (obs3_exhausted _ _).trans h.2.1, h.2.2.obs3 os⟩⟩

theorem GoodS.ae {s : ChallengerState} {l : Log ByteAns} (h : GoodS s l) : AE .v6ZkSingle s l :=
  Or.inl h.1

theorem GoodS.he {s : ChallengerState} {l : Log ByteAns} (h : GoodS s l) : HE .v6ZkSingle s l :=
  Or.inl (Or.inl h.1)

end Inv

/-! ## The draws, ending outside the invariant -/

section Draws

open ChallengerUniform

variable {s : ChallengerState} {l : Log ByteAns}

/-- **The lookup challenges end outside the invariant** with probability at most
`epsD m + epsD (m + extQ)`. -/
theorem prob_not_goodS_lookup (hout : s.output = []) (hex : s.exhausted = false)
    (hK : l.dlookup (DomainSep.v6ZkSingle.transcriptInput s.input) = none) (hs : Len32 s) :
    prob (fun r l' => ¬ GoodS r.1.2.2 l') (withCount (lookupChallengesO .v6ZkSingle s)) l ≤
      epsD l.length + epsD (l.length + extQ) := by
  refine le_trans ?_ (prob_not_good_lookup hout hex hK)
  exact prob_mono_of_outcome fun r l' ho hn h => hn ⟨h.1, h.2,
    len32_lookup .v6ZkSingle hs (outcome_of_withCount ho)⟩

/-- **A draw from a state that hashes next ends outside the invariant** with probability at most
`epsD m`. -/
theorem prob_not_goodS_ext3 (hout : s.output = []) (hex : s.exhausted = false)
    (hK : l.dlookup (DomainSep.v6ZkSingle.transcriptInput s.input) = none) (hs : Len32 s) :
    prob (fun r l' => ¬ GoodS r.1.2 l') (withCount (sampleExt3O .v6ZkSingle s)) l ≤
      epsD l.length := by
  refine le_trans ?_ (prob_not_good_sampleExt3O hout hex hK)
  exact prob_mono_of_outcome fun r l' ho hn h => hn ⟨h.1, h.2,
    (inp_sampleExt3O .v6ZkSingle (outcome_of_withCount ho)).len32 hs⟩

/-- **A proof of work ends outside the invariant** with probability at most `qBnd (8 fuel + 8) m`:
it never exhausts. -/
theorem prob_not_goodS_powCheckMO (bits fuel : ℕ) (hs : GoodS s l)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    prob (fun r l' => ¬ GoodS r.1.2.2 l') (withCount (powCheckMO .v6ZkSingle bits fuel s)) l ≤
      qBnd (8 * fuel + 8) l.length := by
  refine le_trans ?_ (prob_not_AE_powCheckMO bits fuel hs.ae hs.2.2 hdist)
  refine prob_mono_of_outcome fun r l' ho hn h => hn ?_
  have ho' := outcome_of_withCount ho
  exact ⟨Or.resolve_right h (by rw [powCheckMO_not_exhausted .v6ZkSingle hs.2.1 ho']; decide),
    powCheckMO_not_exhausted .v6ZkSingle hs.2.1 ho', (inp_powCheckMO .v6ZkSingle ho').len32 hs.2.2⟩

/-- **The query indices' invariant after a proof of work**: `Hs` fails with probability at most
`qBnd (8 fuel + 8) m`. -/
theorem prob_not_hs_powCheckMO (bits fuel : ℕ) (hs : GoodS s l)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    prob (fun r l' => ¬ Hs .v6ZkSingle r.1.2.2 l')
      (withCount (powCheckMO .v6ZkSingle bits fuel s)) l ≤ qBnd (8 * fuel + 8) l.length := by
  refine le_trans ?_ (prob_not_goodS_powCheckMO bits fuel hs hdist)
  exact prob_mono_of_outcome fun _ _ _ hn h => hn (Or.inl h.1)

/-- The exhaustion term of a folding challenge after a proof of work. -/
noncomputable def epsX (m : ℕ) : ℝ :=
  3 * rejectProb (ChallengerState.rejectionFuel - 3) + (N3 : ℝ) * (m + N3) / 2 ^ 256

set_option maxRecDepth 4000 in
/-- **A folding challenge after a proof of work ends outside the invariant** with probability at
most `qBnd extQ m + epsX m`. -/
theorem prob_not_goodS_beta (hs : GoodS s l)
    (hshape : s.output = [] ∨ ∃ d k, 1 ≤ k ∧ k ≤ 4 ∧ s = wordsState d k) :
    prob (fun r l' => ¬ GoodS r.1.2 l') (withCount (sampleExt3O .v6ZkSingle s)) l ≤
      qBnd extQ l.length + epsX l.length := by
  refine (prob_le_add_of_outcome (E₁ := fun r l' => ¬ AE .v6ZkSingle r.1.2 l')
    (E₂ := fun r _ => r.1.2.exhausted = true) fun r l' ho hn => ?_).trans
    (add_le_add (prob_not_AE_sampleExt3O hs.he) ?_)
  · by_cases hx : r.1.2.exhausted = true
    · exact Or.inr hx
    · exact Or.inl fun hA => hn ⟨Or.resolve_right hA hx, by simpa using hx,
        (inp_sampleExt3O .v6ZkSingle (outcome_of_withCount ho)).len32 hs.2.2⟩
  · exact (prob_withCount_fst (fun (r : GoldilocksExt3 × ChallengerState) _ =>
      r.2.exhausted = true) _ _).trans_le
      (prob_ext3_exhausted_le' .v6ZkSingle hshape hs.2.1 hs.1.fresh)

end Draws


/-! ## Monotonicity of the bounds -/

section Mono

open ChallengerUniform

theorem qBnd_mono2 {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') : qBnd N m ≤ qBnd N' m' := by
  unfold qBnd
  have h1 : ((m + N + 1 : ℕ) : ℝ) ≤ ((m' + N' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h2 : (N : ℝ) ≤ N' := by exact_mod_cast hN
  have h3 : (0 : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) / 2 ^ 256 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  calc (N : ℝ) * (((m + N + 1 : ℕ) : ℝ) / 2 ^ 256)
      ≤ (N' : ℝ) * (((m + N + 1 : ℕ) : ℝ) / 2 ^ 256) := mul_le_mul_of_nonneg_right h2 h3
    _ ≤ (N' : ℝ) * (((m' + N' + 1 : ℕ) : ℝ) / 2 ^ 256) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) (Nat.cast_nonneg _)

theorem epsX_nonneg (m : ℕ) : 0 ≤ epsX m := by
  unfold epsX
  have := rejectProb_nonneg (ChallengerState.rejectionFuel - 3)
  have : (0 : ℝ) ≤ (N3 : ℝ) * (m + N3) / 2 ^ 256 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  linarith

theorem epsX_mono {m m' : ℕ} (h : m ≤ m') : epsX m ≤ epsX m' := by
  unfold epsX
  have h2 : (m : ℝ) ≤ m' := by exact_mod_cast h
  have : (N3 : ℝ) * (m + N3) / 2 ^ 256 ≤ (N3 : ℝ) * (m' + N3) / 2 ^ 256 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      (by norm_num)
  linarith

/-- The exhaustion term of a schedule of at most `T` draws, from a log of `m` entries. -/
noncomputable def schedEx (T m : ℕ) : ℝ :=
  3 * (T : ℝ) * rejectProb ChallengerState.rejectionFuel +
    ((T * N3 : ℕ) : ℝ) * (m + ((T * N3 : ℕ) : ℝ)) / 2 ^ 256

theorem schedEx_nonneg (T m : ℕ) : 0 ≤ schedEx T m := by
  unfold schedEx
  have := rejectProb_nonneg ChallengerState.rejectionFuel
  have h1 : (0 : ℝ) ≤ 3 * (T : ℝ) * rejectProb ChallengerState.rejectionFuel :=
    mul_nonneg (by positivity) this
  have h2 : (0 : ℝ) ≤ ((T * N3 : ℕ) : ℝ) * (m + ((T * N3 : ℕ) : ℝ)) / 2 ^ 256 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  linarith

set_option maxRecDepth 4000 in
theorem schedEx_mono {K T m m' : ℕ} (hK : K ≤ T) (hm : m ≤ m') :
    3 * (K : ℝ) * rejectProb ChallengerState.rejectionFuel +
        ((K * N3 : ℕ) : ℝ) * (m + ((K * N3 : ℕ) : ℝ)) / 2 ^ 256 ≤ schedEx T m' := by
  unfold schedEx
  have hR := rejectProb_nonneg ChallengerState.rejectionFuel
  have hK' : (K : ℝ) ≤ T := by exact_mod_cast hK
  have hKN : ((K * N3 : ℕ) : ℝ) ≤ ((T * N3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hK
  have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ ((K * N3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : 3 * (K : ℝ) * rejectProb ChallengerState.rejectionFuel ≤
      3 * (T : ℝ) * rejectProb ChallengerState.rejectionFuel := by nlinarith
  have h2 : ((K * N3 : ℕ) : ℝ) * (m + ((K * N3 : ℕ) : ℝ)) ≤
      ((T * N3 : ℕ) : ℝ) * (m' + ((T * N3 : ℕ) : ℝ)) := by
    exact mul_le_mul hKN (by linarith) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 ^ 256 by norm_num)
  linarith

end Mono

/-! ## The STARK part -/

section Stark

variable {nF H L : ℕ} (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (l₀ : Log ByteAns)

theorem anch_of_noTranscript {l : Log ByteAns} (hl : NoTranscript l) (s : ChallengerState) :
    Anch .v6ZkSingle s l :=
  ⟨bl s.input, List.prefix_rfl, fun e he P hP => absurd hP (hl e he P)⟩

theorem firstMsg_ne_nil (c : Digest) : firstMsg pk.pub c claims ≠ [] := by
  simp [firstMsg]

theorem digest_mem_firstMsg (c : Digest) : Observation.digest c ∈ firstMsg pk.pub c claims := by
  simp [firstMsg]

variable {h LS NN : ℕ}

theorem stark_hinvL (hT : StarkTreesOk alg H L h LS NN) (hl₀ : NoTranscript l₀) :
    ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      prob (fun q l' => ¬ GoodS q.1.2.2 l') (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ ≤
        epsD (l₀.length + treeQ h) + epsD (l₀.length + treeQ h + extQ) := by
  intro σ0 p l₁ hp
  have hl₁ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
      hT.stage1.height) hp
  have hN : NoTranscript l₁ :=
    hl₀.of_onlyKeys (onlyKeys_saltedCommitTO _ _ _ _).withCount hp
  refine (prob_not_goodS_lookup (obs3_output_ne_nil (firstMsg_ne_nil pk claims _) _)
    ((obs3_exhausted _ _).trans (v6ZkSingleInit_exhausted _)) (anch_of_noTranscript hN _).fresh
    (len32_obs3_of_mem _ _ (digest_mem_firstMsg pk claims _))).trans ?_
  exact add_le_add (epsD_mono hl₁) (epsD_mono (by omega))

theorem stark_hinvα (hT : StarkTreesOk alg H L h LS NN) :
    ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      GoodS (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)) l₃ →
      prob (fun a l' => ¬ GoodS a.1.2 l') (withCount (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)))) l₃ ≤
        epsD (l₀.length + (2 * treeQ h + 2 * extQ)) := by
  intro σ0 p l₁ hp q l₂ hq σ1 r l₃ hr hI
  have hl₁ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
      hT.stage1.height) hp
  have hl₂ := length_le_of_outcome_withCount (qb_lookupChallengesO .v6ZkSingle _) hq
  have hl₃ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ1).stage2
      (hT.stage2 q.1.1 q.1.2.1).height) hr
  exact (prob_not_goodS_ext3 (obs3_output_ne_nil (List.cons_ne_nil _ _) _) hI.2.1 hI.1.fresh
    hI.2.2).trans (epsD_mono (by omega))

theorem stark_hinvζ (hT : StarkTreesOk alg H L h LS NN) :
    ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      ∀ a l₄, Outcome (withCount (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)))) l₃ a l₄ →
      ∀ (σ2 : SaltRnd nF H L) s l₅,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.quotient q.1.1 q.1.2.1 a.1.1) (saltsOf σ2).quotient)) l₄ s l₅ →
      GoodS (a.1.2.observe3 (.digest s.1.1)) l₅ →
      prob (fun z l' => ¬ GoodS z.1.2 l')
        (withCount (sampleExt3O .v6ZkSingle (a.1.2.observe3 (.digest s.1.1)))) l₅ ≤
        epsD (l₀.length + (3 * treeQ h + 3 * extQ)) := by
  intro σ0 p l₁ hp q l₂ hq σ1 r l₃ hr a l₄ ha σ2 s l₅ hs hI
  have hl₁ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
      hT.stage1.height) hp
  have hl₂ := length_le_of_outcome_withCount (qb_lookupChallengesO .v6ZkSingle _) hq
  have hl₃ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ1).stage2
      (hT.stage2 q.1.1 q.1.2.1).height) hr
  have hl₄ := length_le_of_outcome_withCount (qb_sampleExt3O .v6ZkSingle _) ha
  have hl₅ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ2).quotient
      (hT.quotient q.1.1 q.1.2.1 a.1.1).height) hs
  exact (prob_not_goodS_ext3 (observe3_output _ _) hI.2.1 hI.1.fresh hI.2.2).trans
    (epsD_mono (by omega))

/-- The error of the STARK part from a log of `m` entries. -/
noncomputable def epsStark (m h LS NN : ℕ) : ℝ :=
  3 * ((LS : ℝ) * (((m + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) / Fintype.card Wire.Salt) +
      (NN : ℝ) * (((m + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) / Fintype.card Digest)) +
    qBnd (2 * extQ) (m + treeQ h) + (epsD (m + treeQ h) + epsD (m + treeQ h + extQ)) +
    (qBnd extQ (m + (2 * treeQ h + 2 * extQ)) + epsD (m + (2 * treeQ h + 2 * extQ))) +
    qBnd extQ (m + (3 * treeQ h + 3 * extQ))

/-- **The STARK part is fresh** from a log with no single-proof transcript query. -/
theorem starkPhaseFresh_total (hH : 0 < H) (hL : 0 < L) (hT : StarkTreesOk alg H L h LS NN)
    (hl₀ : NoTranscript l₀) :
    StarkPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims l₀
      (epsStark l₀.length h LS NN) := by
  refine starkPhaseFresh_of' pk alg claims l₀ GoodS hH hL hT goodS_carries
    (qBnd_nonneg _ _) (qBnd_nonneg _ _) (epsD_nonneg _) (hβγ_holds pk alg claims l₀ hT hl₀)
    (stark_hinvL pk alg claims l₀ hT hl₀) ?_ (stark_hinvα pk alg claims l₀ hT) ?_
  · intro σ0 p l₁ hp q l₂ hq σ1 r l₃ hr hI
    have hl₁ := length_le_of_outcome_withCount
      (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
        hT.stage1.height) hp
    have hl₂ := length_le_of_outcome_withCount (qb_lookupChallengesO .v6ZkSingle _) hq
    have hl₃ := length_le_of_outcome_withCount
      (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ1).stage2
        (hT.stage2 q.1.1 q.1.2.1).height) hr
    exact (nfP_sampleExt3O_le hI.he).trans (qBnd_mono2 le_rfl (by omega))
  · intro σ0 p l₁ hp q l₂ hq σ1 r l₃ hr a l₄ ha σ2 s l₅ hs hI
    have hl₁ := length_le_of_outcome_withCount
      (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
        hT.stage1.height) hp
    have hl₂ := length_le_of_outcome_withCount (qb_lookupChallengesO .v6ZkSingle _) hq
    have hl₃ := length_le_of_outcome_withCount
      (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ1).stage2
        (hT.stage2 q.1.1 q.1.2.1).height) hr
    have hl₄ := length_le_of_outcome_withCount (qb_sampleExt3O .v6ZkSingle _) ha
    have hl₅ := length_le_of_outcome_withCount
      (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ2).quotient
        (hT.quotient q.1.1 q.1.2.1 a.1.1).height) hs
    exact (nfP_sampleExt3O_le hI.he).trans (qBnd_mono2 le_rfl (by omega))

/-- **The STARK part ends in the invariant**, except with probability `βS`. -/
noncomputable def betaS (m h : ℕ) : ℝ :=
  epsD (m + treeQ h) + epsD (m + treeQ h + extQ) + epsD (m + (2 * treeQ h + 2 * extQ)) +
    epsD (m + (3 * treeQ h + 3 * extQ))

theorem prob_not_goodS_starkRunMO (hT : StarkTreesOk alg H L h LS NN) (hl₀ : NoTranscript l₀)
    (σ : SaltRnd nF H L) :
    prob (fun a l' => ¬ GoodS a.1.1.state l')
      (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀ ≤ betaS l₀.length h :=
  prob_not_inv_starkRunMO_le pk alg claims l₀ GoodS goodS_carries
    (add_nonneg (epsD_nonneg _) (epsD_nonneg _)) (epsD_nonneg _) (epsD_nonneg _)
    (stark_hinvL pk alg claims l₀ hT hl₀) (stark_hinvα pk alg claims l₀ hT)
    (stark_hinvζ pk alg claims l₀ hT) σ

end Stark

/-! ## The FRI part -/

section Fri

variable {nF H L : ℕ} (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)
  (l₀ : Log ByteAns)

set_option maxRecDepth 4000 in
/-- The schedule after a STARK run in the invariant: fresh at `qBnd (TS extQ) m`, ending outside
the invariant with probability at most `qBnd (TS extQ) m + schedEx TS m`. -/
theorem fri_hsched {h LS NN TS : ℕ} (hT : StarkTreesOk alg H L h LS NN)
    (hts : ∀ st : StarkRun,
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS)
    (hsh : ∀ st : StarkRun, 2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) ∧
      (claimValues (friClaims pk alg st)).toList ≠ []) :
    ∀ (σ0 : SaltRnd nF H L) a l₁,
      Outcome (withCount (starkRunMO pk alg (saltsOf σ0) claims)) l₀ a l₁ →
      GoodS (friSchedState pk alg a.1.1) l₁ →
      nfP (friSchedO pk alg a.1.1) l₁ ≤ qBnd (TS * extQ) (l₀.length + (3 * treeQ h + 4 * extQ)) ∧
      prob (fun sch l' => ¬ GoodS sch.1.2 l') (withCount (friSchedO pk alg a.1.1)) l₁ ≤
        qBnd (TS * extQ) (l₀.length + (3 * treeQ h + 4 * extQ)) +
          schedEx TS (l₀.length + (3 * treeQ h + 4 * extQ)) := by
  intro σ0 a l₁ ha hI
  have hl₁ := length_le_of_outcome_withCount (qb_starkRunMO' hT (saltsOf σ0) claims) ha
  have hT' := hts a.1.1
  obtain ⟨h2, hne⟩ := hsh a.1.1
  have hN : (tensorNumChallenges (maxWidth (claimShape (friClaims pk alg a.1.1))) +
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
        (claimShape (friClaims pk alg a.1.1)))) * extQ ≤ TS * extQ := Nat.mul_le_mul_right _ hT'
  refine ⟨(nfP_scheduleO_le _ _ hI.he).trans (qBnd_mono2 hN hl₁), ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, tensorNumChallenges (maxWidth (claimShape (friClaims pk alg a.1.1))) =
      k + 2 := ⟨tensorNumChallenges (maxWidth (claimShape (friClaims pk alg a.1.1))) - 2, by omega⟩
  have hout : (friSchedState pk alg a.1.1).output = [] :=
    obs3_output_ne_nil (by simpa using hne) _
  have hb1 : prob (fun r l' => ¬ AE .v6ZkSingle r.1.2 l') (withCount (friSchedO pk alg a.1.1)) l₁ ≤
      qBnd (TS * extQ) (l₀.length + (3 * treeQ h + 4 * extQ)) :=
    (prob_not_AE_scheduleO _ (by omega) hI.he).trans (qBnd_mono2 hN hl₁)
  have hb2 : prob (fun r _ => r.1.2.exhausted = true) (withCount (friSchedO pk alg a.1.1)) l₁ ≤
      schedEx TS (l₀.length + (3 * treeQ h + 4 * extQ)) := by
    refine (prob_withCount_fst (fun (r : TensorSchedule Ext × ChallengerState) _ =>
      r.2.exhausted = true) _ _).trans_le ?_
    exact (prob_scheduleO_exhausted_le _ _ k hk hout hI.2.1 hI.1.fresh).trans
      (schedEx_mono (by omega) hl₁)
  have hstep : ∀ {α : Type} {c : OracleComp ByteAns α} {E E₁ E₂ : α → Log ByteAns → Prop},
      (∀ r l', Outcome c l₁ r l' → E r l' → E₁ r l' ∨ E₂ r l') →
      prob E c l₁ ≤ prob E₁ c l₁ + prob E₂ c l₁ := fun h => prob_le_add_of_outcome h
  have hcov : prob (fun sch l' => ¬ GoodS sch.1.2 l') (withCount (friSchedO pk alg a.1.1)) l₁ ≤
      prob (fun r l' => ¬ AE .v6ZkSingle r.1.2 l') (withCount (friSchedO pk alg a.1.1)) l₁ +
      prob (fun r _ => r.1.2.exhausted = true) (withCount (friSchedO pk alg a.1.1)) l₁ := by
    refine hstep fun r l' ho hn => ?_
    by_cases hx : r.1.2.exhausted = true
    · exact Or.inr hx
    · exact Or.inl fun hA => hn ⟨Or.resolve_right hA hx, by simpa using hx,
        (inp_scheduleO .v6ZkSingle (outcome_of_withCount ho)).len32 hI.2.2⟩
  exact hcov.trans (add_le_add hb1 hb2)

/-- The total log budget of the FRI part. -/
def friM (m h hF TS nR fuel : ℕ) : ℕ :=
  m + (3 * treeQ h + 4 * extQ) + TS * extQ + nR * stepQ hF fuel

theorem fri_hrounds {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order)
    (hT : StarkTreesOk alg H L h LS NN) (hTF : FriTreesOk alg H L hF LSF NNF)
    (hshape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS) :
    ∀ (σ0 : SaltRnd nF H L) a l₁,
      Outcome (withCount (starkRunMO pk alg (saltsOf σ0) claims)) l₀ a l₁ →
      GoodS (friSchedState pk alg a.1.1) l₁ →
      ∀ sch l₂, Outcome (withCount (friSchedO pk alg a.1.1)) l₁ sch l₂ →
      GoodS sch.1.2 l₂ →
      RoundsGuarded (nF := nF) (H := H) (L := L) alg a.1.1.ch sch.1.1
        pk.pub.sys.fri.commitPowBits fuel sch.1.2 l₂ (friRounds pk alg a.1.1) GoodS
        (qBnd (8 * fuel + 8) (friM l₀.length h hF TS nR fuel))
        (qBnd (8 * fuel + 8) (friM l₀.length h hF TS nR fuel))
        (qBnd extQ (friM l₀.length h hF TS nR fuel))
        (qBnd extQ (friM l₀.length h hF TS nR fuel) + epsX (friM l₀.length h hF TS nR fuel)) := by
  intro σ0 a l₁ ha _ sch l₂ hsch _ i hi σr r l₃ hr σ1 c l₄ hc hI
  have hfri : ∀ ch sched betas j,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas j]).toList ≤ hF :=
    fun ch sched betas j => (hTF ch sched betas j).height
  have hdist := pow_hdist fuel hfuel
  obtain ⟨hn, hts⟩ := hshape a.1.1
  have hl₁ := length_le_of_outcome_withCount (qb_starkRunMO' hT (saltsOf σ0) claims) ha
  have hl₂ := length_le_of_outcome_withCount (qb_scheduleO .v6ZkSingle _ _ _) hsch
  have hl₃ := length_le_of_outcome_withCount (qb_friRunMO hfri (saltsOf σr) _ _ _ _ _ i) hr
  have hl₄ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes _ ((saltsOf σ1).fri i)
      (hfri _ _ _ _)) hc
  have e1 : (tensorNumChallenges (maxWidth (claimShape (friClaims pk alg a.1.1))) +
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
        (claimShape (friClaims pk alg a.1.1)))) * extQ ≤ TS * extQ := Nat.mul_le_mul_right _ hts
  have e2 : i * stepQ hF fuel + stepQ hF fuel ≤ nR * stepQ hF fuel := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul (by simp only [friRounds] at hn hi; omega) le_rfl
  have e3 : treeQ hF + (8 * fuel + 8) + extQ = stepQ hF fuel := rfl
  simp only [friRounds, friClaims] at hl₂ e1 e2 hi
  have hm4 : l₄.length + (8 * fuel + 8) ≤ friM l₀.length h hF TS nR fuel := by
    unfold friM
    omega
  refine ⟨(nfP_powCheckMO_le _ fuel hI.ae hI.2.2 hdist).trans (qBnd_mono2 le_rfl (by omega)),
    (prob_not_goodS_powCheckMO _ fuel hI hdist).trans (qBnd_mono2 le_rfl (by omega)),
    fun w l₅ hw hIw => ?_⟩
  have hl₅ := length_le_of_outcome_withCount (qb_powCheckMO_fresh .v6ZkSingle _ fuel _) hw
  have hshape' : w.1.2.2.output = [] ∨ ∃ d k, 1 ≤ k ∧ k ≤ 4 ∧ w.1.2.2 = wordsState d k := by
    rcases powCheckMO_state .v6ZkSingle (outcome_of_withCount hw) with h' | ⟨d, h'⟩
    · exact Or.inl (by rw [h']; exact observe3_output _ _)
    · exact Or.inr ⟨d, 1, le_rfl, by norm_num, h'⟩
  refine ⟨(nfP_sampleExt3O_le hIw.he).trans (qBnd_mono2 le_rfl (by omega)), ?_⟩
  exact (prob_not_goodS_beta hIw hshape').trans
    (add_le_add (qBnd_mono2 le_rfl (by omega)) (epsX_mono (by omega)))

theorem fri_hpowF {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order)
    (hT : StarkTreesOk alg H L h LS NN) (hTF : FriTreesOk alg H L hF LSF NNF)
    (hshape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS) :
    ∀ (σ0 : SaltRnd nF H L) a l₁,
      Outcome (withCount (starkRunMO pk alg (saltsOf σ0) claims)) l₀ a l₁ →
      GoodS (friSchedState pk alg a.1.1) l₁ →
      ∀ sch l₂, Outcome (withCount (friSchedO pk alg a.1.1)) l₁ sch l₂ →
      ∀ (σr : SaltRnd nF H L) rr l₃,
        Outcome (withCount (friRunMO alg (saltsOf σr) a.1.1.ch sch.1.1
          pk.pub.sys.fri.commitPowBits fuel sch.1.2 (friRounds pk alg a.1.1))) l₂ rr l₃ →
      GoodS (friFinalState pk alg a.1.1 sch.1.1 rr.1.1) l₃ →
      nfP (powCheckMO .v6ZkSingle pk.pub.sys.fri.queryPowBits fuel
        (friFinalState pk alg a.1.1 sch.1.1 rr.1.1)) l₃ ≤
          qBnd (8 * fuel + 8) (friM l₀.length h hF TS nR fuel) ∧
      prob (fun pq l' => ¬ Hs .v6ZkSingle pq.1.2.2 l') (withCount (powCheckMO .v6ZkSingle
        pk.pub.sys.fri.queryPowBits fuel (friFinalState pk alg a.1.1 sch.1.1 rr.1.1))) l₃ ≤
          qBnd (8 * fuel + 8) (friM l₀.length h hF TS nR fuel) ∧
      ∀ pq l₄, Outcome (withCount (powCheckMO .v6ZkSingle pk.pub.sys.fri.queryPowBits fuel
          (friFinalState pk alg a.1.1 sch.1.1 rr.1.1))) l₃ pq l₄ →
        Hs .v6ZkSingle pq.1.2.2 l₄ →
        nfP (sampleIndicesO .v6ZkSingle
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (friClaims pk alg a.1.1)))
          pk.pub.sys.fri.numQueries pq.1.2.2) l₄ ≤
          qBnd (8 * pk.pub.sys.fri.numQueries)
            (friM l₀.length h hF TS nR fuel + (8 * fuel + 8)) := by
  intro σ0 a l₁ ha _ sch l₂ hsch σr rr l₃ hrr hI
  have hfri : ∀ ch sched betas j,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas j]).toList ≤ hF :=
    fun ch sched betas j => (hTF ch sched betas j).height
  have hdist := pow_hdist fuel hfuel
  obtain ⟨hn, hts⟩ := hshape a.1.1
  have hl₁ := length_le_of_outcome_withCount (qb_starkRunMO' hT (saltsOf σ0) claims) ha
  have hl₂ := length_le_of_outcome_withCount (qb_scheduleO .v6ZkSingle _ _ _) hsch
  have hl₃ := length_le_of_outcome_withCount (qb_friRunMO hfri (saltsOf σr) _ _ _ _ _ _) hrr
  have e1 : (tensorNumChallenges (maxWidth (claimShape (friClaims pk alg a.1.1))) +
      tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
        (claimShape (friClaims pk alg a.1.1)))) * extQ ≤ TS * extQ := Nat.mul_le_mul_right _ hts
  have e2 : friRounds pk alg a.1.1 * stepQ hF fuel ≤ nR * stepQ hF fuel :=
    Nat.mul_le_mul hn le_rfl
  simp only [friRounds, friClaims] at hl₂ hl₃ e1 e2
  have hm3 : l₃.length ≤ friM l₀.length h hF TS nR fuel := by
    unfold friM
    omega
  refine ⟨(nfP_powCheckMO_le _ fuel hI.ae hI.2.2 hdist).trans (qBnd_mono2 le_rfl hm3),
    (prob_not_hs_powCheckMO _ fuel hI hdist).trans (qBnd_mono2 le_rfl hm3),
    fun pq l₄ hpq hIq => ?_⟩
  have hl₄ := length_le_of_outcome_withCount (qb_powCheckMO_fresh .v6ZkSingle _ fuel _) hpq
  exact (nfP_sampleIndicesO_le _ _ hIq).trans (qBnd_mono2 le_rfl (by omega))

end Fri

/-! ## The whole prover -/

section Total

variable {nF H L : ℕ} (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)

/-- The error of the FRI part. -/
noncomputable def epsFri (m h LSF NNF hF nR TS fuel q : ℕ) : ℝ :=
  betaS m h + (qBnd (TS * extQ) (m + (3 * treeQ h + 4 * extQ)) +
    ((qBnd (TS * extQ) (m + (3 * treeQ h + 4 * extQ)) +
        schedEx TS (m + (3 * treeQ h + 4 * extQ))) +
      (nR * ((LSF : ℝ) * ((friM m h hF TS nR fuel : ℕ) / Fintype.card Wire.Salt) +
        (NNF : ℝ) * ((friM m h hF TS nR fuel : ℕ) / Fintype.card Digest) +
        ((qBnd (8 * fuel + 8) (friM m h hF TS nR fuel) +
            qBnd (8 * fuel + 8) (friM m h hF TS nR fuel)) +
          (qBnd extQ (friM m h hF TS nR fuel) +
            (qBnd extQ (friM m h hF TS nR fuel) + epsX (friM m h hF TS nR fuel))))) +
      (qBnd (8 * fuel + 8) (friM m h hF TS nR fuel) +
        (qBnd (8 * fuel + 8) (friM m h hF TS nR fuel) +
          qBnd (8 * q) (friM m h hF TS nR fuel + (8 * fuel + 8)))))))

/-- **The FRI part is fresh** after a STARK part run from a log with no single-proof transcript
query. -/
theorem friPhaseFresh_total {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order)
    (l₀ : Log ByteAns) (hH : 0 < H) (hL : 0 < L) (hT : StarkTreesOk alg H L h LS NN)
    (hTF : FriTreesOk alg H L hF LSF NNF) (hnR : nR ≤ nF)
    (hshape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS)
    (hsh : ∀ st : StarkRun,
      2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) ∧
        (claimValues (friClaims pk alg st)).toList ≠ [])
    (hl₀ : NoTranscript l₀) :
    FriPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel l₀
      (epsFri l₀.length h LSF NNF hF nR TS fuel pk.pub.sys.fri.numQueries) :=
  friPhaseFresh_of' pk alg claims fuel l₀ GoodS (Hs .v6ZkSingle) hH hL hT hTF hnR hshape
    goodS_carries (qBnd_nonneg _ _) (qBnd_nonneg _ _) (qBnd_nonneg _ _) (qBnd_nonneg _ _)
    (qBnd_nonneg _ _) (add_nonneg (qBnd_nonneg _ _) (schedEx_nonneg _ _)) (qBnd_nonneg _ _)
    (add_nonneg (qBnd_nonneg _ _) (epsX_nonneg _)) (qBnd_nonneg _ _)
    (prob_not_goodS_starkRunMO pk alg claims l₀ hT hl₀)
    (fri_hsched pk alg claims l₀ hT (fun st => (hshape st).2) hsh)
    (fri_hrounds pk alg claims fuel l₀ hfuel hT hTF hshape)
    (fri_hpowF pk alg claims fuel l₀ hfuel hT hTF hshape)

/-- **The memoized prover on a generated key is fresh**, averaged over the salts: every query of
its run from the key-generation log `l₀` is fresh except with probability
`epsStark |l₀| h LS NN + epsFri |l₀| …`, under the shape hypotheses of the honest run. -/
theorem avg_nfP_hidingSingleProveMOWith_total_keygen
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {dt : Digest × NodeTable}
    {l₀ : Log ByteAns} (hkey : Outcome (HidingProverKeyed.keygenTableOf ms) [] dt l₀)
    (fx : NodeTable) {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order)
    (hH : 0 < H) (hL : 0 < L) (hT : StarkTreesOk alg H L h LS NN)
    (hTF : FriTreesOk alg H L hF LSF NNF) (hnR : nR ≤ nF)
    (hshape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS)
    (hsh : ∀ st : StarkRun,
      2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) ∧
        (claimValues (friClaims pk alg st)).toList ≠ [])
    (hin : InputHeightsOk pk alg) (hrd : RoundHeightsOk pk alg)
    (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) fx) :
    avg (fun σ : SaltRnd nF H L =>
      nfP (HidingProverKeyed.hidingSingleProveMOWith pk alg (saltsOf σ) claims fuel fx) l₀) ≤
      epsStark l₀.length h LS NN +
        epsFri l₀.length h LSF NNF hF nR TS fuel pk.pub.sys.fri.numQueries := by
  have hl₀ := keygenTableOf_nonT_nil ms hkey
  exact avg_nfP_hidingSingleProveMOWith_total pk alg claims fuel fx l₀
    (starkPhaseFresh_total pk alg claims l₀ hH hL hT hl₀)
    (friPhaseFresh_total pk alg claims fuel hfuel l₀ hH hL hT hTF hnR hshape hsh hl₀) hin hrd hfx

end Total

end Cryptix.CertiFRI.Zk.WholeProof
