import CryptixProofs.CertiFRI.P3.ChainCoupling

/-!
# The rounds of the simulated transcript carry the field-level challenges

`couplingFacts_of_reach`: in every state the transcript simulator (`P3/TranscriptSim.lean`)
reaches, when the byte-level log has no `HybridBad` entry and a field-level log `L` that carries
the coordinate log has no `SpongeBad` entry, the rounds of the byte-level log carry the
challenges of every field-level oracle `f` that agrees with `L` (`ChainCoupling.CouplingFacts`).
The grammar must hold a digest in the bytes before the first hash, read every message from one
byte string only, and admit no empty round after the first.

## The invariant

`Inv f sep G s₀ σ l st` describes the registry of the simulator by the rounds it has answered:

* every registered digest is an answer of the log, of a round whose record is that of its
  messages under `f` (`rrOf`: the squeeze query `lastQ` of the sponge run of the messages, its
  state, the requests of its samples), every sponge query of which the coordinate log holds;
  the round was started by a transcript hash of the log (`start`);
* the four words of a registered digest `d` match the requests they supply, from `σ d` supplied
  on (`WsMatch`), and `d` is terminal exactly when the requests are all supplied after it;
* the first hash of a round whose base (`Base`: the bytes before the first hash, or the
  terminal digest of the previous round) and message parse is registered with that round, from
  no request supplied (`first`); the rehash of a non-terminal digest is the next digest of its
  round (`next`); the last digest of a round, not yet rehashed, gives the frontier (`pending`);
* the coordinates of a squeeze query in the coordinate log are those of a registered round
  (`sqReg`), and those other than its state are the coordinates of the requests supplied so far
  (`asked`), so the simulator asks each of them fresh.

It holds initially and every step of the simulator keeps it (`Inv.step`, `inv_of_reach`), the
bad events used only on the new entry: a fresh answer is no earlier answer, no prefix of an
earlier query, and not the first 32 bytes of the bytes before the first hash (`FreshAns`); and
the squeeze query of a round is fresh when the simulator starts it, since two runs of the sponge
that reach the same squeeze query in a field-level log without `SpongeBad` have the same steps
(`stepQs_unique`, `hist_unique`), so their rounds have the same messages and the same first
transcript hash (`Inv.round_fresh`).

## The walk

From the invariant, the log-strict challenger reads the words of the registered digests of a
round in order (`Pos`, `read_word`): the first word of a digest from its hash
(`DigestWords.sampleWord_of_hash`), the next ones from the same digest, then the rehash of the
digest, which is the next digest of the round. A base request accepts exactly the words below
the order, which are field coordinates of the squeeze answer (`read_base`), and the round ends
at its terminal digest, the base of the next round (`base_of_baseAfter`).
-/

namespace Cryptix.CertiFRI.P3.SimCoupling

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteTranscript IdealCoords TranscriptSim ByteFaithful ChainCoupling

/-! ## Bytes -/

theorem toBytes_append_inj {d d' : Digest} {r r' : ByteArray}
    (h : d.toBytes ++ r = d'.toBytes ++ r') : d = d' ∧ r = r' := by
  obtain ⟨h₁, h₂⟩ := byteArray_append_inj h (by rw [digest_toBytes_size, digest_toBytes_size])
  exact ⟨DomainSep.digest_toBytes_injective h₁, h₂⟩

theorem append_right_inj {a r r' : ByteArray} (h : a ++ r = a ++ r') : r = r' :=
  (byteArray_append_inj h rfl).2

theorem toList_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp only [ByteArray.data_append, Array.toList_append]

/-- A buffer of at least 32 bytes that shares a prefix with `d ++ r` starts with `d`. -/
theorem prefixDigest_eq {b r r' : ByteArray} {d : Digest} (hb : 32 ≤ b.size)
    (h : d.toBytes ++ r = b ++ r') : prefixDigest b = d := by
  have hl := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [toList_append] at hl
  have hd : d.toBytes.data.toList.length = 32 := by
    rw [Array.length_toList]; exact digest_toBytes_size d
  have hb' : 32 ≤ b.data.toList.length := by rw [Array.length_toList]; exact hb
  have ht := congrArg (List.take 32) hl
  rw [List.take_left' hd, List.take_append_of_le_length hb'] at ht
  let t : ByteArray := ⟨(b.data.toList.drop 32).toArray⟩
  have hbt : b = d.toBytes ++ t := by
    apply bytes_eq_of_toList
    rw [toList_append, ht]
    simp only [t, List.take_append_drop]
  unfold prefixDigest
  have hex : ∃ (d' : Digest) (rest : ByteArray), b = d'.toBytes ++ rest := ⟨d, t, hbt⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨rest, hr⟩ := Classical.choose_spec hex
  exact (toBytes_append_inj (hr.symm.trans hbt)).1

theorem eq_empty_of_size {b : ByteArray} (h : b.size = 0) : b = ByteArray.empty := by
  apply bytes_eq_of_toList
  have : b.data.toList.length = 0 := by rw [Array.length_toList]; exact h
  rw [List.eq_nil_of_length_eq_zero this]
  rfl

theorem size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp only [ByteArray.size, ByteArray.data_append, Array.size_append]

/-! ## The log-strict challenger on the words of a digest -/

section Read

variable {sep : DomainSep} {l : Log ByteAns}

theorem hashL_of_sampleWordL {s : ChallengerState} (hs : s.output = [])
    {r : UInt64 × ChallengerState} (h : sampleWordL sep l s = some r) :
    ∃ d, hashL sep l s.input = some d := by
  cases hd : hashL sep l s.input with
  | some d => exact ⟨d, rfl⟩
  | none =>
    have hb : sampleByteL sep l s = none := by
      unfold sampleByteL
      rw [hs]
      simp only [hd]
    unfold sampleWordL at h
    rw [sampleBytesL, hb] at h
    cases h

theorem sampleWordL_hash {s : ChallengerState} (hs : s.output = []) {d : Digest}
    (hd : hashL sep l s.input = some d) {r : UInt64 × ChallengerState}
    (h : sampleWordL sep l s = some r) :
    r = (DigestWords.readWords d 0, DigestWords.wordsState d 1) := by
  obtain ⟨G, hG⟩ := exists_agrees l
  rw [← sampleWordL_agree hG h]
  exact DigestWords.sampleWord_of_hash _ s d hs (by unfold transcriptOf; rw [hG _ _ hd])

theorem sampleWordL_words {d : Digest} {k : ℕ} (hk₁ : 1 ≤ k) (hk : k < 4)
    {r : UInt64 × ChallengerState} (h : sampleWordL sep l (DigestWords.wordsState d k) = some r) :
    r = (DigestWords.readWords d ⟨k, hk⟩, DigestWords.wordsState d (k + 1)) := by
  obtain ⟨G, hG⟩ := exists_agrees l
  rw [← sampleWordL_agree hG h]
  exact DigestWords.sampleWord_wordsState _ d ⟨k, hk⟩ hk₁

end Read

/-! ## Requests -/

/-- Whether the word `w` supplies the request `r`: a base request takes only a word below the
order. -/
def accepts : Req → UInt64 → Bool
  | .base _ _, w => decide (w < P64)
  | .bits _, _ => true

/-- How many requests of `reqs` are supplied after the word `w`, from `fr` supplied. -/
def adv (reqs : List Req) (fr : ℕ) (w : UInt64) : ℕ :=
  match reqs[fr]? with
  | some r => if accepts r w then fr + 1 else fr
  | none => fr

/-- How many requests of `reqs` are supplied after the words `ws`, from `fr` supplied. -/
def advs (reqs : List Req) (fr : ℕ) (ws : List UInt64) : ℕ :=
  ws.foldl (adv reqs) fr

theorem le_adv (reqs : List Req) (fr : ℕ) (w : UInt64) : fr ≤ adv reqs fr w := by
  unfold adv
  split
  · split_ifs <;> omega
  · exact le_rfl

theorem le_advs (reqs : List Req) : ∀ (fr : ℕ) (ws : List UInt64), fr ≤ advs reqs fr ws
  | _, [] => le_rfl
  | fr, w :: ws => (le_adv reqs fr w).trans (le_advs reqs _ ws)

theorem advs_append (reqs : List Req) (fr : ℕ) (ws ws' : List UInt64) :
    advs reqs fr (ws ++ ws') = advs reqs (advs reqs fr ws) ws' :=
  List.foldl_append

theorem advs_le_advs_take (reqs : List Req) (fr : ℕ) (ws : List UInt64) (k : ℕ) :
    advs reqs fr (ws.take k) ≤ advs reqs fr ws := by
  conv_rhs => rw [← List.take_append_drop k ws]
  rw [advs_append]
  exact le_advs _ _ _

variable {fslots slots : ℕ}

/-- The words `ws`, from `fr` requests supplied, each match the request it supplies. -/
def WsMatch (a : UTensorAns Fp3Model fslots slots 64) (reqs : List Req) :
    ℕ → List UInt64 → Prop
  | _, [] => True
  | fr, w :: ws => (∀ r, reqs[fr]? = some r → accepts r w = true → ReqMatches a r w) ∧
      WsMatch a reqs (adv reqs fr w) ws

theorem wsMatch_get {a : UTensorAns Fp3Model fslots slots 64} {reqs : List Req} :
    ∀ {fr : ℕ} {ws : List UInt64}, WsMatch a reqs fr ws → ∀ (k : ℕ) (hk : k < ws.length) (r : Req),
      reqs[advs reqs fr (ws.take k)]? = some r → accepts r ws[k] = true → ReqMatches a r ws[k]
  | _, [], _, k, hk, _, _, _ => absurd hk (Nat.not_lt_zero k)
  | _, _ :: _, h, 0, _, r, hr, hacc => h.1 r hr hacc
  | _, _ :: _, h, k + 1, hk, r, hr, hacc =>
    wsMatch_get h.2 k (by simp only [List.length_cons] at hk; omega) r hr hacc

/-- The coordinate a request names, if it exists. -/
def reqJ : Req → Option (ChalIdx fslots slots)
  | .base k c => if hk : k < fslots then some (fieldJ ⟨k, hk⟩ c) else none
  | .bits t => if ht : t < slots then some (bitsJ ⟨t, ht⟩) else none

theorem reqJ_inj {r r' : Req} {j : ChalIdx fslots slots} (h : reqJ r = some j)
    (h' : reqJ r' = some j) : r = r' := by
  cases r <;> cases r' <;> simp only [reqJ] at h h' <;> split_ifs at h h' <;> cases h <;>
    simp_all [fieldJ, bitsJ]

theorem reqJ_ne_stateJ {r : Req} : reqJ r ≠ some (stateJ (fslots := fslots) (slots := slots)) := by
  cases r <;> simp only [reqJ] <;> split_ifs <;> simp [fieldJ, bitsJ, stateJ]

/-- The bounds of the requests of `reqsAux nf nb s`. -/
def ReqAbove (nf nb : ℕ) : Req → Prop
  | .base k _ => nf ≤ k
  | .bits t => nb ≤ t

theorem reqAbove_reqsAux : ∀ (nf nb : ℕ) (s : List Bool), ∀ r ∈ reqsAux nf nb s, ReqAbove nf nb r
  | _, _, [], _, h => by simp [reqsAux] at h
  | nf, nb, true :: s, r, h => by
    simp only [reqsAux, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · have := reqAbove_reqsAux (nf + 1) nb s r h
      cases r with
      | base k c => exact Nat.le_of_succ_le this
      | bits t => exact this
  | nf, nb, false :: s, r, h => by
    simp only [reqsAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := reqAbove_reqsAux nf (nb + 1) s r h
      cases r with
      | base k c => exact this
      | bits t => exact Nat.le_of_succ_le this

theorem nodup_reqsAux : ∀ (nf nb : ℕ) (s : List Bool), (reqsAux nf nb s).Nodup
  | _, _, [] => List.nodup_nil
  | nf, nb, true :: s => by
    have hr := reqAbove_reqsAux (nf + 1) nb s
    have hn : ∀ c : Fin 3, Req.base nf c ∉ reqsAux (nf + 1) nb s := fun c h => by
      have := hr _ h
      simp only [ReqAbove] at this
      omega
    simp only [reqsAux, List.nodup_cons, List.mem_cons, Req.base.injEq, true_and, not_or]
    exact ⟨⟨by decide, by decide, hn 0⟩, ⟨by decide, hn 1⟩, hn 2, nodup_reqsAux (nf + 1) nb s⟩
  | nf, nb, false :: s => by
    have hr := reqAbove_reqsAux nf (nb + 1) s
    have hn : Req.bits nb ∉ reqsAux nf (nb + 1) s := fun h => by
      have := hr _ h
      simp only [ReqAbove] at this
      omega
    simp only [reqsAux, List.nodup_cons]
    exact ⟨hn, nodup_reqsAux nf (nb + 1) s⟩

theorem nodup_reqsOf (s : List Bool) : (reqsOf s).Nodup :=
  nodup_reqsAux 0 0 s

theorem reqsOf_ne_nil {s : List Bool} (h : s ≠ []) : reqsOf s ≠ [] := by
  cases s with
  | nil => exact absurd rfl h
  | cons b s => cases b <;> simp [reqsOf, reqsAux]

/-! ## The sponge chains of the field-level oracle -/

/-- The sponge step of a squeeze. -/
def IsSqz (q : Sq) : Prop :=
  ∃ c, q.2.2 = .squeeze c

theorem tagSpongeChunks_eq :
    ∀ (cs : List RawMsg) (h : cs ≠ []), tagSpongeChunks cs =
      cs.dropLast.map SpongeStarkMsg.absorb ++ [SpongeStarkMsg.squeeze (cs.getLast h)]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | c :: c' :: r, _ => by
    rw [tagSpongeChunks, tagSpongeChunks_eq (c' :: r) (List.cons_ne_nil _ _)]
    simp

theorem map_chunk_tagSpongeChunks :
    ∀ cs : List RawMsg, (tagSpongeChunks cs).map SpongeStarkMsg.chunk = cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: r => by
    rw [tagSpongeChunks, List.map_cons, map_chunk_tagSpongeChunks (c' :: r)]
    rfl

theorem splitToSponge_injective {m m' : RawMsg} (h : splitToSponge m = splitToSponge m') :
    m = m' := by
  have h₁ := congrArg (fun cs => ((cs.map SpongeStarkMsg.chunk).flatten : RawMsg)) h
  simp only [splitToSponge, map_chunk_tagSpongeChunks, flatten_splitRawByDigest] at h₁
  exact h₁

theorem splitToSponge_eq (m : RawMsg) :
    ∃ (A : List RawMsg) (c : RawMsg),
      splitToSponge m = A.map SpongeStarkMsg.absorb ++ [SpongeStarkMsg.squeeze c] :=
  ⟨_, _, tagSpongeChunks_eq _ (splitRawByDigest_ne_nil m)⟩

theorem absorb_squeeze_cancel :
    ∀ {A₁ A₂ : List RawMsg} {c₁ c₂ : RawMsg} {X₁ X₂ : List SMsg},
      A₁.map SpongeStarkMsg.absorb ++ SpongeStarkMsg.squeeze c₁ :: X₁ =
        A₂.map SpongeStarkMsg.absorb ++ SpongeStarkMsg.squeeze c₂ :: X₂ →
      A₁ = A₂ ∧ c₁ = c₂ ∧ X₁ = X₂
  | [], [], _, _, _, _, h => by
    simp only [List.map_nil, List.nil_append, List.cons.injEq, SpongeStarkMsg.squeeze.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | a₁ :: A₁, a₂ :: A₂, _, _, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq,
      SpongeStarkMsg.absorb.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := absorb_squeeze_cancel h.2
    exact ⟨by rw [h.1, h₁], h₂, h₃⟩

/-- The sponge steps of the messages `hs`. -/
def chunksOf (hs : List RawMsg) : List SMsg :=
  hs.flatMap splitToSponge

theorem chunksOf_ne_nil {hs : List RawMsg} (h : hs ≠ []) : chunksOf hs ≠ [] := by
  cases hs with
  | nil => exact absurd rfl h
  | cons m hs =>
    simp only [chunksOf, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h' => absurd h' (splitToSponge_ne_nil m)

theorem chunksOf_injective : ∀ {hs₁ hs₂ : List RawMsg}, chunksOf hs₁ = chunksOf hs₂ → hs₁ = hs₂
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (chunksOf_ne_nil (List.cons_ne_nil _ _))
  | _ :: _, [], h => absurd h (chunksOf_ne_nil (List.cons_ne_nil _ _))
  | m₁ :: hs₁, m₂ :: hs₂, h => by
    simp only [chunksOf, List.flatMap_cons] at h
    obtain ⟨A₁, c₁, e₁⟩ := splitToSponge_eq m₁
    obtain ⟨A₂, c₂, e₂⟩ := splitToSponge_eq m₂
    rw [e₁, e₂, List.append_assoc, List.append_assoc, List.singleton_append,
      List.singleton_append] at h
    obtain ⟨hA, hc, hX⟩ := absorb_squeeze_cancel h
    have hm : m₁ = m₂ := splitToSponge_injective (by rw [e₁, e₂, hA, hc])
    rw [hm, chunksOf_injective (hs₁ := hs₁) (hs₂ := hs₂) hX]

section Chain

variable (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

/-- The sponge queries of the steps `cs` from step `i` and state `s`. -/
def stepQs : ℕ → Digest → List SMsg → List Sq
  | _, _, [] => []
  | i, s, c :: cs => (i, s, c) :: stepQs (i + 1) (f (.chal i s c)).1 cs

/-- The step and state after the steps `cs` from step `i` and state `s`. -/
def endOf : ℕ → Digest → List SMsg → ℕ × Digest
  | i, s, [] => (i, s)
  | i, s, c :: cs => endOf (i + 1) (f (.chal i s c)).1 cs

theorem endOf_append :
    ∀ (i : ℕ) (s : Digest) (cs ds : List SMsg),
      endOf f i s (cs ++ ds) = endOf f (endOf f i s cs).1 (endOf f i s cs).2 ds
  | _, _, [], _ => rfl
  | i, _, _ :: cs, ds => endOf_append (i + 1) _ cs ds

theorem stepQs_append :
    ∀ (i : ℕ) (s : Digest) (cs ds : List SMsg),
      stepQs f i s (cs ++ ds) =
        stepQs f i s cs ++ stepQs f (endOf f i s cs).1 (endOf f i s cs).2 ds
  | _, _, [], _ => rfl
  | i, s, c :: cs, ds => by
    simp only [List.cons_append, stepQs, endOf]
    rw [stepQs_append (i + 1) _ cs ds]

/-- The last query of a nonempty run, the step and state after it, and the run of
`spongeRunSteps`. -/
theorem stepQs_last :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg), cs ≠ [] →
      ∃ q : Sq, (stepQs f i s cs).getLast? = some q ∧
        endOf f i s cs = (q.1 + 1, (f (.chal q.1 q.2.1 q.2.2)).1) ∧
        spongeRunSteps f i s cs =
          (q.1 + 1, (f (.chal q.1 q.2.1 q.2.2)).1, (f (.chal q.1 q.2.1 q.2.2)).2)
  | _, _, [], h => absurd rfl h
  | i, s, [c], _ => ⟨(i, s, c), rfl, rfl, rfl⟩
  | i, s, c :: c' :: r, _ => by
    obtain ⟨q, h₁, h₂, h₃⟩ := stepQs_last (i + 1) (f (.chal i s c)).1 (c' :: r)
      (List.cons_ne_nil _ _)
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [stepQs, List.getLast?_cons]
      rw [h₁]
      rfl
    · rw [endOf]; exact h₂
    · rw [spongeRunSteps]; exact h₃

theorem stepQs_last_fst :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg) (q : Sq), (stepQs f i s cs).getLast? = some q →
      q.1 + 1 = i + cs.length
  | _, _, [], _, h => by simp [stepQs] at h
  | i, s, [c], q, h => by
    simp only [stepQs, List.getLast?_singleton, Option.some.injEq] at h
    subst h
    rfl
  | i, s, c :: c' :: r, q, h => by
    rw [stepQs, stepQs, List.getLast?_cons_cons, ← stepQs] at h
    have := stepQs_last_fst (i + 1) _ (c' :: r) q h
    simp only [List.length_cons] at this ⊢
    omega

theorem spongeRunMsgs_foldl (s₀ : Digest) :
    ∀ (p : ℕ × Digest) (hs : List RawMsg),
      hs.foldl (fun p m => let r := spongeRunMsg f p.1 p.2 m; (r.1, r.2.1)) p =
        endOf f p.1 p.2 (chunksOf hs)
  | _, [] => rfl
  | p, m :: hs => by
    rw [List.foldl_cons, spongeRunMsgs_foldl s₀ _ hs]
    simp only [chunksOf, List.flatMap_cons]
    rw [endOf_append]
    obtain ⟨q, -, h₂, h₃⟩ := stepQs_last f p.1 p.2 (splitToSponge m) (splitToSponge_ne_nil m)
    simp only [spongeRunMsg, h₃, h₂]

theorem spongeRunMsgs_eq (s₀ : Digest) (hs : List RawMsg) :
    spongeRunMsgs f s₀ hs = endOf f 0 s₀ (chunksOf hs) :=
  spongeRunMsgs_foldl f s₀ (0, s₀) hs

/-- The squeeze query of the last of the rounds `hs`. -/
def lastQ (s₀ : Digest) (hs : List RawMsg) : Sq :=
  ((stepQs f 0 s₀ (chunksOf hs)).getLast?).getD (0, default, .squeeze [])

theorem getLast?_lastQ (s₀ : Digest) {hs : List RawMsg} (h : hs ≠ []) :
    (stepQs f 0 s₀ (chunksOf hs)).getLast? = some (lastQ f s₀ hs) := by
  obtain ⟨q, hq, -⟩ := stepQs_last f 0 s₀ _ (chunksOf_ne_nil h)
  rw [lastQ, hq]
  rfl

theorem endOf_chunksOf (s₀ : Digest) {hs : List RawMsg} (h : hs ≠ []) :
    endOf f 0 s₀ (chunksOf hs) =
      ((lastQ f s₀ hs).1 + 1, (f (.chal (lastQ f s₀ hs).1 (lastQ f s₀ hs).2.1
        (lastQ f s₀ hs).2.2)).1) := by
  obtain ⟨q, hq, h₂, -⟩ := stepQs_last f 0 s₀ _ (chunksOf_ne_nil h)
  rw [h₂, Option.some.inj ((getLast?_lastQ f s₀ h).symm.trans hq)]

theorem stepQs_snoc (s₀ : Digest) (hs : List RawMsg) (m : RawMsg) :
    stepQs f 0 s₀ (chunksOf (hs ++ [m])) = stepQs f 0 s₀ (chunksOf hs) ++
      stepQs f (endOf f 0 s₀ (chunksOf hs)).1 (endOf f 0 s₀ (chunksOf hs)).2 (splitToSponge m) := by
  rw [chunksOf, List.flatMap_append, ← chunksOf, stepQs_append]
  simp [chunksOf]

theorem lastQ_snoc (s₀ : Digest) (hs : List RawMsg) (m : RawMsg) :
    (stepQs f (endOf f 0 s₀ (chunksOf hs)).1 (endOf f 0 s₀ (chunksOf hs)).2
      (splitToSponge m)).getLast? = some (lastQ f s₀ (hs ++ [m])) := by
  rw [← getLast?_lastQ f s₀ (by simp), stepQs_snoc, List.getLast?_append]
  obtain ⟨q, hq, -⟩ := stepQs_last f (endOf f 0 s₀ (chunksOf hs)).1
    (endOf f 0 s₀ (chunksOf hs)).2 (splitToSponge m) (splitToSponge_ne_nil m)
  rw [hq]
  rfl

/-- **The answer of the field-level oracle to a round** is its answer to the squeeze query of
the round. -/
theorem idealAnswer_eq (s₀ : Digest) (hist : List RawMsg) (m : RawMsg) :
    idealAnswer f s₀ hist m = (f (.chal (lastQ f s₀ (hist ++ [m])).1
      (lastQ f s₀ (hist ++ [m])).2.1 (lastQ f s₀ (hist ++ [m])).2.2)).2 := by
  unfold idealAnswer spongeRunMsg
  rw [spongeRunMsgs_eq]
  obtain ⟨q, hq, -, h₃⟩ := stepQs_last f (endOf f 0 s₀ (chunksOf hist)).1
    (endOf f 0 s₀ (chunksOf hist)).2 (splitToSponge m) (splitToSponge_ne_nil m)
  rw [h₃, Option.some.inj (hq.symm.trans (lastQ_snoc f s₀ hist m))]

theorem isSqz_last (i : ℕ) (s : Digest) (m : RawMsg) {q : Sq}
    (h : (stepQs f i s (splitToSponge m)).getLast? = some q) : IsSqz q := by
  obtain ⟨A, c, e⟩ := splitToSponge_eq m
  rw [e, stepQs_append] at h
  rw [List.getLast?_append] at h
  simp only [stepQs, List.getLast?_singleton, Option.some_or, Option.some.injEq] at h
  exact ⟨c, by rw [← h]⟩

theorem isSqz_lastQ (s₀ : Digest) (hs : List RawMsg) (m : RawMsg) :
    IsSqz (lastQ f s₀ (hs ++ [m])) :=
  isSqz_last f _ _ m (lastQ_snoc f s₀ hs m)

/-- The field-level log `L` holds the answer of `f` to the sponge query `q`. -/
def InL (L : Log (ByteLinkHybrid.IdealAns fslots slots 64)) (q : Sq) : Prop :=
  L.dlookup (.chal q.1 q.2.1 q.2.2) = some (f (.chal q.1 q.2.1 q.2.2))

theorem eq_of_state {s₀ : Digest} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L) {q q' : Sq} (h : InL f L q) (h' : InL f L q')
    (hs : (f (.chal q.1 q.2.1 q.2.2)).1 = (f (.chal q'.1 q'.2.1 q'.2.2)).1) : q = q' := by
  have hc : ¬ LogCollision ByteLinkHybrid.spongeDigestObs L := fun hc => by
    apply hbad
    obtain ⟨l₁, e, l₂, rfl, he⟩ := hasBad_iff.mp (logCollision_iff_hasBad.mp hc)
    exact hasBad_iff.mpr ⟨l₁, e, l₂, rfl, .inl he⟩
  have := eq_of_not_logCollision hc (List.of_mem_dlookup h) (List.of_mem_dlookup h')
    (z := (f (.chal q.1 q.2.1 q.2.2)).1) rfl (by rw [hs]; rfl)
  simp only [SpongeQuery.chal.injEq] at this
  exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)

/-- **Sponge runs are unique** in a field-level log without a bad entry: two runs of the same
length from the same step, every query of which the log holds, with the same last query, have
the same steps. -/
theorem stepQs_unique {s₀ : Digest} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L) :
    ∀ (cs₁ cs₂ : List SMsg) (i : ℕ) (s₁ s₂ : Digest), cs₁ ≠ [] → cs₁.length = cs₂.length →
      (∀ q ∈ stepQs f i s₁ cs₁, InL f L q) → (∀ q ∈ stepQs f i s₂ cs₂, InL f L q) →
      (stepQs f i s₁ cs₁).getLast? = (stepQs f i s₂ cs₂).getLast? → s₁ = s₂ ∧ cs₁ = cs₂
  | [], _, _, _, _, h, _, _, _, _ => absurd rfl h
  | [_], [], _, _, _, _, hl, _, _, _ => by simp at hl
  | [c₁], [c₂], i, s₁, s₂, _, _, _, _, he => by
    simp only [stepQs, List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq, true_and] at he
    exact ⟨he.1, by rw [he.2]⟩
  | [_], _ :: _ :: _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, _, _, _, hl, _, _, _ => by simp at hl
  | c₁ :: c₁' :: r₁, c₂ :: c₂' :: r₂, i, s₁, s₂, _, hl, h₁, h₂, he => by
    have he' : (stepQs f (i + 1) (f (.chal i s₁ c₁)).1 (c₁' :: r₁)).getLast? =
        (stepQs f (i + 1) (f (.chal i s₂ c₂)).1 (c₂' :: r₂)).getLast? := he
    obtain ⟨hs, hr⟩ := stepQs_unique hbad (c₁' :: r₁) (c₂' :: r₂) (i + 1) _ _
      (List.cons_ne_nil _ _) (by simpa using hl)
      (fun q hq => h₁ q (List.mem_cons_of_mem _ hq)) (fun q hq => h₂ q (List.mem_cons_of_mem _ hq))
      he'
    have hq := eq_of_state f hbad (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) hs
    simp only [Prod.mk.injEq, true_and] at hq
    rw [hq.1, hq.2, hr]
    exact ⟨rfl, rfl⟩

/-- **Rounds with the same squeeze query are the same rounds**, when the field-level log holds
every query of both runs and has no bad entry. -/
theorem hist_unique {s₀ : Digest} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L) {hs₁ hs₂ : List RawMsg} (h₁ : hs₁ ≠ [])
    (h₂ : hs₂ ≠ []) (hq₁ : ∀ q ∈ stepQs f 0 s₀ (chunksOf hs₁), InL f L q)
    (hq₂ : ∀ q ∈ stepQs f 0 s₀ (chunksOf hs₂), InL f L q)
    (he : lastQ f s₀ hs₁ = lastQ f s₀ hs₂) : hs₁ = hs₂ := by
  have e₁ := getLast?_lastQ f s₀ h₁
  have e₂ := getLast?_lastQ f s₀ h₂
  have l₁ := stepQs_last_fst f 0 s₀ _ _ e₁
  have l₂ := stepQs_last_fst f 0 s₀ _ _ e₂
  rw [he] at l₁
  exact chunksOf_injective (stepQs_unique f hbad _ _ 0 s₀ s₀ (chunksOf_ne_nil h₁) (by omega)
    hq₁ hq₂ (by rw [e₁, e₂, he])).2

end Chain

/-! ## The coordinate log of the simulator -/

section Coords

variable (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

/-- Every answer of the coordinate log `cl` is the coordinate of the answer of `f`. -/
def FAgree (cl : CLog fslots slots) : Prop :=
  ∀ (q : Sq) (j : ChalIdx fslots slots) (a : CA fslots slots (coordQ q j)),
    cl.dlookup (coordQ q j) = some a →
      readCoord (i := q.1) (prev := q.2.1) (m := q.2.2) j a =
        chalEquiv fslots slots 64 (f (.chal q.1 q.2.1 q.2.2)) j

variable {f}

theorem fAgree_of {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)} {cl : CLog fslots slots}
    (hco : CoordsOf (idealCoords fslots slots 64) L cl)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) : FAgree f cl := by
  intro q j a h
  obtain ⟨y, hy, he⟩ := hco (.chal q.1 q.2.1 q.2.2) (chalPos fslots slots j) a h
  rw [← he, hf _ _ hy]
  exact readCoord_idealCoords j y

theorem inL_of {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)} {cl : CLog fslots slots}
    (hco : CoordsOf (idealCoords fslots slots 64) L cl)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) {q : Sq} {j : ChalIdx fslots slots}
    (h : cl.dlookup (coordQ q j) ≠ none) : InL f L q := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨y, hy, -⟩ := hco (.chal q.1 q.2.1 q.2.2) (chalPos fslots slots j) a ha
  rw [InL, hy, hf _ _ hy]

theorem fAgree_val {cl clF : CLog fslots slots} (hF : FAgree f clF) (hpre : cl <+: clF)
    {q : Sq} {j : ChalIdx fslots slots} {a : CA fslots slots (coordQ q j)}
    (h : cl.dlookup (coordQ q j) = some a) :
    readCoord (i := q.1) (prev := q.2.1) (m := q.2.2) j a =
      chalEquiv fslots slots 64 (f (.chal q.1 q.2.1 q.2.2)) j :=
  hF q j a (dlookup_of_prefix h hpre)

theorem coordQ_inj {q q' : Sq} {j j' : ChalIdx fslots slots} (h : coordQ q j = coordQ q' j') :
    q = q' ∧ j = j' := by
  unfold coordQ chalCoord at h
  have h₁ := (Sigma.mk.inj h).1
  simp only [SpongeQuery.chal.injEq] at h₁
  obtain ⟨a, b, c⟩ := q
  obtain ⟨a', b', c'⟩ := q'
  obtain ⟨rfl, rfl, rfl⟩ := h₁
  exact ⟨rfl, (chalPos fslots slots).injective (eq_of_heq (Sigma.mk.inj h).2)⟩

theorem not_isSqz_spare (n : ℕ) : ¬ IsSqz (spareSq n) := by
  rintro ⟨c, h⟩
  cases h

/-- The coordinate logs `cl` and `cl'` agree on every coordinate of a squeeze query, but
possibly the coordinates other than the state of the squeeze query `q₀`. -/
def SqFrameAt (cl cl' : CLog fslots slots) (q₀ : Sq) : Prop :=
  ∀ q j, IsSqz q → (q ≠ q₀ ∨ j = stateJ) → cl'.dlookup (coordQ q j) = cl.dlookup (coordQ q j)

/-- The coordinate logs `cl` and `cl'` agree on every coordinate of a squeeze query. -/
def SqFrame (cl cl' : CLog fslots slots) : Prop :=
  ∀ q j, IsSqz q → cl'.dlookup (coordQ q j) = cl.dlookup (coordQ q j)

theorem SqFrame.at {cl cl' : CLog fslots slots} (h : SqFrame cl cl') (q₀ : Sq) :
    SqFrameAt cl cl' q₀ :=
  fun q j hq _ => h q j hq

theorem SqFrame.trans {cl cl' cl'' : CLog fslots slots} (h : SqFrame cl cl')
    (h' : SqFrame cl' cl'') : SqFrame cl cl'' :=
  fun q j hq => (h' q j hq).trans (h q j hq)

theorem SqFrameAt.trans {cl cl' cl'' : CLog fslots slots} {q₀ : Sq} (h : SqFrameAt cl cl' q₀)
    (h' : SqFrameAt cl' cl'' q₀) : SqFrameAt cl cl'' q₀ :=
  fun q j hq hj => (h' q j hq hj).trans (h q j hq hj)

theorem qryC_spec {cl cl' : CLog fslots slots} {q : Sq} {j : ChalIdx fslots slots}
    {p : ChalB 64 j × CLog fslots slots} (h : Outcome (qryC cl q j) cl p cl') :
    p.2 = cl' ∧ (∃ a, cl'.dlookup (coordQ q j) = some a ∧
      p.1 = readCoord (i := q.1) (prev := q.2.1) (m := q.2.2) j a) ∧
      ∀ z, z ≠ coordQ q j → cl'.dlookup z = cl.dlookup z := by
  have hp := qryC_outcome h rfl
  unfold qryC at h
  obtain ⟨a, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  refine ⟨hp, ⟨a, Outcome.dlookup_query h₁, rfl⟩, fun z hz => ?_⟩
  rcases outcome_query.mp h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact dlookup_append_single_ne _ hz

theorem sqFrame_qryC {cl cl' : CLog fslots slots} {q : Sq} {j : ChalIdx fslots slots}
    {p : ChalB 64 j × CLog fslots slots} (hq : ¬ IsSqz q) (h : Outcome (qryC cl q j) cl p cl') :
    SqFrame cl cl' :=
  fun _ _ hq' => (qryC_spec h).2.2 _ fun he => hq ((coordQ_inj he).1 ▸ hq')

theorem qryC_val {cl cl' clF : CLog fslots slots} (hF : FAgree f clF) (hpre : cl' <+: clF)
    {q : Sq} {j : ChalIdx fslots slots} {p : ChalB 64 j × CLog fslots slots}
    (h : Outcome (qryC cl q j) cl p cl') :
    p.1 = chalEquiv fslots slots 64 (f (.chal q.1 q.2.1 q.2.2)) j := by
  obtain ⟨-, ⟨a, ha, he⟩, -⟩ := qryC_spec h
  rw [he]
  exact fAgree_val hF hpre ha

/-- A fresh spare coordinate is no coordinate of a squeeze query. -/
theorem sqFrame_spareC {cl cl' : CLog fslots slots} {j : ChalIdx fslots slots}
    {p : ChalB 64 j × CLog fslots slots} (h : Outcome (spareC cl j) cl p cl') : SqFrame cl cl' :=
  sqFrame_qryC (not_isSqz_spare _) h

theorem spareWord_spec [NeZero slots] {cl cl' : CLog fslots slots} {p : UInt64 × CLog fslots slots}
    (h : Outcome (spareWord cl) cl p cl') : p.2 = cl' ∧ SqFrame cl cl' := by
  refine ⟨spareWord_outcome h rfl, ?_⟩
  unfold spareWord at h
  obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨-, rfl⟩ := outcome_pure.mp h₂
  exact sqFrame_qryC (not_isSqz_spare _) h₁

/-- A step of the simulator that changes only the coordinate log, and no coordinate of a
squeeze query. -/
structure Plain (st : St fslots slots) (p : Digest × St fslots slots) (cl' : CLog fslots slots) :
    Prop where
  clog : p.2.clog = cl'
  digs : p.2.digs = st.digs
  front : p.2.front = st.front
  frame : SqFrame st.clog cl'

theorem plain_junk {st : St fslots slots} {p : Digest × St fslots slots} {cl' : CLog fslots slots}
    (h : Outcome (junkDigest st) st.clog p cl') : Plain st p cl' := by
  unfold junkDigest at h
  obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  exact ⟨spareC_outcome h₁ rfl, rfl, rfl, sqFrame_spareC h₁⟩

theorem plain_merkle {q : HashQuery Fp3Model Digest} {st : St fslots slots}
    {p : Digest × St fslots slots} {cl' : CLog fslots slots}
    (h : Outcome (merkleDigest q st) st.clog p cl') : Plain st p cl' := by
  unfold merkleDigest at h
  split_ifs at h with hq
  · obtain ⟨a, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
    rcases outcome_query.mp h₁ with ⟨hx, -⟩ | ⟨-, rfl⟩
    · rw [hq] at hx
      cases hx
    · refine ⟨rfl, rfl, rfl, fun q' j _ => dlookup_append_single_ne _ ?_⟩
      exact fun he => coordQ_ne_otherQ q' j q he.symm
  · exact plain_junk h

/-- The state after the sponge steps of `absorbSteps` differs only in its coordinate log. -/
theorem absorbSteps_st :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg) {st : St fslots slots} {p : Sq × St fslots slots}
      {cl' : CLog fslots slots}, Outcome (absorbSteps i s cs st) st.clog p cl' →
        p.2.clog = cl' ∧ p.2.digs = st.digs ∧ p.2.front = st.front
  | _, _, [], _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨rfl, rfl, rfl⟩
  | _, _, [_], _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨rfl, rfl, rfl⟩
  | i, _, _ :: c' :: r, st, p, cl', h => by
    obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
    have hq := qryC_outcome h₁ rfl
    have := absorbSteps_st (i + 1) q.1 (c' :: r) (st := { st with clog := q.2 })
      (by rw [← hq] at h₂; exact h₂)
    exact this

theorem absorbSteps_frame :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg), (∀ c ∈ cs.dropLast, ∃ c', c = .absorb c') →
      ∀ {st : St fslots slots} {p : Sq × St fslots slots} {cl' : CLog fslots slots},
        Outcome (absorbSteps i s cs st) st.clog p cl' → SqFrame st.clog cl'
  | _, _, [], _, _, _, _, h => by
    obtain ⟨-, rfl⟩ := outcome_pure.mp h
    exact fun _ _ _ => rfl
  | _, _, [_], _, _, _, _, h => by
    obtain ⟨-, rfl⟩ := outcome_pure.mp h
    exact fun _ _ _ => rfl
  | i, s, c :: c' :: r, ha, st, p, cl', h => by
    obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
    have hq := qryC_outcome h₁ rfl
    obtain ⟨c₀, hc₀⟩ := ha c (by simp)
    have hfr : SqFrame st.clog l₁ :=
      sqFrame_qryC (by rintro ⟨c₁, hc₁⟩; rw [hc₀] at hc₁; cases hc₁) h₁
    have ha' : ∀ c ∈ (c' :: r).dropLast, ∃ c', c = .absorb c' := fun x hx =>
      ha x (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx)
    have ih := absorbSteps_frame (i + 1) q.1 (c' :: r) ha' (st := { st with clog := q.2 })
      (by rw [← hq] at h₂; exact h₂)
    rw [hq] at ih
    exact hfr.trans ih

theorem absorbSteps_run {clF : CLog fslots slots} (hF : FAgree f clF) :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg), cs ≠ [] →
      ∀ {st : St fslots slots} {p : Sq × St fslots slots} {cl' : CLog fslots slots},
        Outcome (absorbSteps i s cs st) st.clog p cl' → cl' <+: clF →
          (stepQs f i s cs).getLast? = some p.1 ∧
            ∀ q ∈ (stepQs f i s cs).dropLast, cl'.dlookup (coordQ q stateJ) ≠ none
  | _, _, [], h, _, _, _, _, _ => absurd rfl h
  | i, s, [c], _, _, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨rfl, by simp [stepQs]⟩
  | i, s, c :: c' :: r, _, st, p, cl', h, hpre => by
    obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
    have hq := qryC_outcome h₁ rfl
    have h₂' : Outcome (absorbSteps (i + 1) q.1 (c' :: r) { st with clog := q.2 })
        { st with clog := q.2 }.clog p cl' := by rw [← hq] at h₂; exact h₂
    have hpre₁ : l₁ <+: cl' := h₂.prefix
    have hv : q.1 = (f (.chal i s c)).1 := qryC_val hF (hpre₁.trans hpre) h₁
    obtain ⟨e₁, e₂⟩ := absorbSteps_run hF (i + 1) q.1 (c' :: r) (List.cons_ne_nil _ _) h₂' hpre
    rw [hv] at e₁ e₂
    refine ⟨e₁, ?_⟩
    have hs : stepQs f i s (c :: c' :: r) = (i, s, c) :: stepQs f (i + 1) (f (.chal i s c)).1
        (c' :: r) := rfl
    rw [hs, List.dropLast_cons_of_ne_nil (by simp [stepQs])]
    intro q' hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · obtain ⟨-, ⟨a, ha, -⟩, -⟩ := qryC_spec h₁
      rw [dlookup_of_prefix ha hpre₁]
      simp
    · exact e₂ q' hq'

end Coords

/-! ## The words of a digest of a round -/

section Words

variable {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

/-- The four words the challenger samples from the digest `d`. -/
noncomputable def words (d : Digest) : List UInt64 :=
  List.ofFn (DigestWords.digestWords d)

theorem length_words (d : Digest) : (words d).length = 4 :=
  List.length_ofFn

theorem words_get (d : Digest) (k : ℕ) (hk : k < 4) :
    (words d)[k]'(by rw [length_words]; exact hk) = DigestWords.readWords d ⟨k, hk⟩ := by
  simp only [words, List.getElem_ofFn]
  rfl

theorem frontOf_setFront (st : St fslots slots) (q q' : Sq) (n : ℕ) :
    frontOf (setFront st q n) q' = if q' = q then n else frontOf st q' := by
  by_cases h : q' = q
  · subst h
    simp [frontOf, setFront]
  · have hb : (q' == q) = false := by simp [h]
    simp only [frontOf, setFront, List.lookup, hb, h, ↓reduceIte]

theorem frame_ne_of_ne {cl cl' : CLog fslots slots} {q₀ : Sq} {j₀ : ChalIdx fslots slots}
    (hj₀ : j₀ ≠ stateJ) (h : ∀ z, z ≠ coordQ q₀ j₀ → cl'.dlookup z = cl.dlookup z) :
    ∀ q j, (q ≠ q₀ ∨ j = stateJ) → cl'.dlookup (coordQ q j) = cl.dlookup (coordQ q j) :=
  fun q j hqj => h _ fun he => by
    obtain ⟨rfl, rfl⟩ := coordQ_inj he
    rcases hqj with hq | hj
    · exact hq rfl
    · exact hj₀ hj

/-- The coordinates of the squeeze query of `rr` other than its state that the coordinate log
`cl` holds are coordinates of the first `fr` requests of `rr`. -/
def Asked (cl : CLog fslots slots) (rr : RoundRec) (fr : ℕ) : Prop :=
  ∀ j : ChalIdx fslots slots, j ≠ stateJ → cl.dlookup (coordQ rr.sq j) ≠ none →
    ∃ p < fr, ∃ r, rr.reqs[p]? = some r ∧ reqJ r = some j

theorem Asked.mono {cl cl' : CLog fslots slots} {rr : RoundRec} {fr fr' : ℕ}
    (h : Asked cl rr fr) (hfr : fr ≤ fr') (hcl : ∀ j, j ≠ stateJ →
      cl'.dlookup (coordQ rr.sq j) = cl.dlookup (coordQ rr.sq j)) : Asked cl' rr fr' := by
  intro j hj hne
  rw [hcl j hj] at hne
  obtain ⟨p, hp, r, h₁, h₂⟩ := h j hj hne
  exact ⟨p, by omega, r, h₁, h₂⟩

theorem fresh_of_asked {cl : CLog fslots slots} {rr : RoundRec} {fr : ℕ} (hnd : rr.reqs.Nodup)
    (hJ : Asked cl rr fr) {r : Req} (hr : rr.reqs[fr]? = some r) {j : ChalIdx fslots slots}
    (hj : reqJ r = some j) : cl.dlookup (coordQ rr.sq j) = none := by
  by_contra hne
  obtain ⟨p, hp, r', hr', hj'⟩ := hJ j (fun he => reqJ_ne_stateJ (he ▸ hj)) hne
  obtain rfl := reqJ_inj hj' hj
  have hpl : p < rr.reqs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hr'
    cases hr'
  have := (List.Nodup.getElem?_inj hpl hnd).mp (hr'.trans hr.symm)
  omega

theorem asked_new {cl cl' : CLog fslots slots} {rr : RoundRec} {fr : ℕ} (h : Asked cl rr fr)
    {r : Req} (hr : rr.reqs[fr]? = some r) {j₀ : ChalIdx fslots slots} (hj₀ : reqJ r = some j₀)
    (hcl : ∀ j, j ≠ j₀ → cl'.dlookup (coordQ rr.sq j) = cl.dlookup (coordQ rr.sq j)) :
    Asked cl' rr (fr + 1) := by
  intro j hj hne
  by_cases hjj : j = j₀
  · subst hjj
    exact ⟨fr, by omega, r, hr, hj₀⟩
  · rw [hcl j hjj] at hne
    obtain ⟨p, hp, r', h₁, h₂⟩ := h j hj hne
    exact ⟨p, by omega, r', h₁, h₂⟩

variable [NeZero fslots] [NeZero slots]

/-- A word of a digest of the round `rr`, from the state `st` to `st'`: it matches the request
it supplies, the frontier of `rr` advances by it, and the only coordinates of a squeeze query it
asks are coordinates of the squeeze query of `rr`, of the request it supplies. -/
structure WordOK (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) (rr : RoundRec)
    (st : St fslots slots) (w : UInt64) (st' : St fslots slots) (cl' : CLog fslots slots) :
    Prop where
  clog : st'.clog = cl'
  digs : st'.digs = st.digs
  front_ne : ∀ q, q ≠ rr.sq → frontOf st' q = frontOf st q
  front : frontOf st' rr.sq = adv rr.reqs (frontOf st rr.sq) w
  match_ : ∀ r, rr.reqs[frontOf st rr.sq]? = some r → accepts r w = true →
    ReqMatches (f (.chal rr.sq.1 rr.sq.2.1 rr.sq.2.2)).2 r w
  asked : Asked cl' rr (frontOf st' rr.sq)
  frame : SqFrameAt st.clog cl' rr.sq

theorem fieldWord_toNat (x : GoldilocksField) : (fieldWord x).toNat = x.val := by
  rw [fieldWord, UInt64.toNat_ofNat_of_lt' (val_lt_size x)]

theorem uint64EquivFin_symm_toNat (v : Fin (2 ^ 64)) : (uint64EquivFin.symm v).toNat = v.val :=
  congrArg Fin.val (uint64EquivFin.apply_symm_apply v)

theorem wordStep_spec {rr : RoundRec} (hsq : IsSqz rr.sq) (hnd : rr.reqs.Nodup)
    {st : St fslots slots} {p : UInt64 × St fslots slots} {cl' clF : CLog fslots slots}
    (h : Outcome (wordStep rr st) st.clog p cl') (hpre : cl' <+: clF) (hF : FAgree f clF)
    (hJ : Asked st.clog rr (frontOf st rr.sq)) : WordOK f rr st p.1 p.2 cl' := by
  have hclog := wordStep_outcome h rfl
  unfold wordStep at h
  split at h
  next k c hr =>
    obtain ⟨u, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨hu₁, hfr₁⟩ := spareWord_spec h₁
    split_ifs at h₂ with hu
    · obtain ⟨r', l₂, h₃, h₄⟩ := outcome_bind.mp h₂
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
      have hadv : adv rr.reqs (frontOf st rr.sq) (fieldWord r'.1) = frontOf st rr.sq + 1 := by
        unfold adv
        rw [hr]
        simp [accepts, fieldWord_lt]
      rw [hu₁] at h₃
      unfold fieldCoord at h₃
      by_cases hk : k < fslots
      · simp only [hk, ↓reduceDIte] at h₃
        have hfresh : l₁.dlookup (coordQ rr.sq (fieldJ ⟨k, hk⟩ c)) = none := by
          rw [hfr₁ _ _ hsq]
          exact fresh_of_asked hnd hJ hr (by simp [reqJ, hk])
        simp only [hfresh, ↓reduceIte] at h₃
        obtain ⟨-, ⟨a, ha, hr'1⟩, hoth⟩ := qryC_spec (cl := l₁) (j := fieldJ ⟨k, hk⟩ c) h₃
        have hv := fAgree_val hF hpre ha
        have hfrm := frame_ne_of_ne (by simp [fieldJ, stateJ]) hoth
        refine ⟨hclog, rfl, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
        · simp only [frontOf_setFront, hq, ↓reduceIte]
          rfl
        · simp only [frontOf_setFront, ↓reduceIte, hadv]
        · intro r hr₂ _
          rw [hr] at hr₂
          cases hr₂
          simp only [ReqMatches]
          intro hk'
          rw [fieldWord_toNat, hr'1, hv]
          rfl
        · simp only [frontOf_setFront, ↓reduceIte]
          exact asked_new hJ hr (j₀ := fieldJ ⟨k, hk⟩ c) (by simp [reqJ, hk]) fun j hj => by
            rw [hoth _ fun he => hj (coordQ_inj he).2, hfr₁ _ _ hsq]
        · intro q j hq hqj
          rw [hfrm q j hqj, hfr₁ q j hq]
      · simp only [hk, ↓reduceDIte] at h₃
        have hfr₂ := sqFrame_qryC (not_isSqz_spare _) h₃
        have hfr := hfr₁.trans hfr₂
        refine ⟨hclog, rfl, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
        · simp only [frontOf_setFront, hq, ↓reduceIte]
          rfl
        · simp only [frontOf_setFront, ↓reduceIte, hadv]
        · intro r hr₂ _
          rw [hr] at hr₂
          cases hr₂
          simp only [ReqMatches]
          intro hk'
          exact absurd hk' hk
        · simp only [frontOf_setFront, ↓reduceIte]
          exact hJ.mono (by omega) fun j _ => hfr _ j hsq
        · exact hfr.at _
    · obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
      have hadv : adv rr.reqs (frontOf st rr.sq) u.1 = frontOf st rr.sq := by
        unfold adv
        rw [hr]
        simp [accepts, hu]
      refine ⟨hclog, rfl, fun q _ => rfl, hadv.symm, ?_, ?_, hfr₁.at _⟩
      · intro r hr₂ hacc
        rw [hr] at hr₂
        cases hr₂
        simp [accepts, hu] at hacc
      · exact hJ.mono le_rfl fun j _ => hfr₁ _ j hsq
  next t hr =>
    obtain ⟨r', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
    have hadv : adv rr.reqs (frontOf st rr.sq) r'.1 = frontOf st rr.sq + 1 := by
      unfold adv
      rw [hr]
      simp [accepts]
    unfold bitsCoord at h₁
    by_cases ht : t < slots
    · simp only [ht, ↓reduceDIte] at h₁
      have hfresh : st.clog.dlookup (coordQ rr.sq (bitsJ ⟨t, ht⟩)) = none :=
        fresh_of_asked hnd hJ hr (by simp [reqJ, ht])
      simp only [hfresh, ↓reduceIte] at h₁
      obtain ⟨b, l₀, h₃, h₄⟩ := outcome_bind.mp h₁
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
      obtain ⟨-, ⟨a, ha, hb1⟩, hoth⟩ := qryC_spec (j := bitsJ ⟨t, ht⟩) h₃
      have hv := fAgree_val hF hpre ha
      have hfrm := frame_ne_of_ne (by simp [bitsJ, stateJ]) hoth
      refine ⟨hclog, rfl, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
      · simp only [frontOf_setFront, hq, ↓reduceIte]
        rfl
      · simp only [frontOf_setFront, ↓reduceIte, hadv]
      · intro r hr₂ _
        rw [hr] at hr₂
        cases hr₂
        simp only [ReqMatches]
        intro ht'
        rw [uint64EquivFin_symm_toNat, hb1, hv]
        rfl
      · simp only [frontOf_setFront, ↓reduceIte]
        exact asked_new hJ hr (j₀ := bitsJ ⟨t, ht⟩) (by simp [reqJ, ht])
          fun j hj => hoth _ fun he => hj (coordQ_inj he).2
      · intro q j _ hqj
        exact hfrm q j hqj
    · simp only [ht, ↓reduceDIte] at h₁
      obtain ⟨-, hfr⟩ := spareWord_spec h₁
      refine ⟨hclog, rfl, fun q hq => ?_, ?_, ?_, ?_, hfr.at _⟩
      · simp only [frontOf_setFront, hq, ↓reduceIte]
        rfl
      · simp only [frontOf_setFront, ↓reduceIte, hadv]
      · intro r hr₂ _
        rw [hr] at hr₂
        cases hr₂
        simp only [ReqMatches]
        intro ht'
        exact absurd ht' ht
      · simp only [frontOf_setFront, ↓reduceIte]
        exact hJ.mono (by omega) fun j _ => hfr _ j hsq
  next hr =>
    obtain ⟨u, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
    obtain ⟨-, hfr⟩ := spareWord_spec h₁
    have hadv : adv rr.reqs (frontOf st rr.sq) u.1 = frontOf st rr.sq := by
      unfold adv
      rw [hr]
    refine ⟨hclog, rfl, fun q _ => rfl, hadv.symm, ?_, ?_, hfr.at _⟩
    · intro r hr₂
      rw [hr] at hr₂
      cases hr₂
    · exact hJ.mono le_rfl fun j _ => hfr _ j hsq

/-- The words of a digest of the round `rr`, from the state `st` to `st'`. -/
structure WordsOK (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) (rr : RoundRec)
    (st : St fslots slots) (ws : List UInt64) (st' : St fslots slots) (cl' : CLog fslots slots) :
    Prop where
  clog : st'.clog = cl'
  digs : st'.digs = st.digs
  front_ne : ∀ q, q ≠ rr.sq → frontOf st' q = frontOf st q
  front : frontOf st' rr.sq = advs rr.reqs (frontOf st rr.sq) ws
  match_ : WsMatch (f (.chal rr.sq.1 rr.sq.2.1 rr.sq.2.2)).2 rr.reqs (frontOf st rr.sq) ws
  asked : Asked cl' rr (frontOf st' rr.sq)
  frame : SqFrameAt st.clog cl' rr.sq

theorem genWords_spec {rr : RoundRec} (hsq : IsSqz rr.sq) (hnd : rr.reqs.Nodup)
    {clF : CLog fslots slots} (hF : FAgree f clF) :
    ∀ (n : ℕ) {st : St fslots slots} {p : (Fin n → UInt64) × St fslots slots}
      {cl' : CLog fslots slots}, Outcome (genWords rr n st) st.clog p cl' → cl' <+: clF →
        Asked st.clog rr (frontOf st rr.sq) → WordsOK f rr st (List.ofFn p.1) p.2 cl'
  | 0, st, p, cl', h, _, hJ => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact ⟨rfl, rfl, fun _ _ => rfl, rfl, trivial, hJ, fun _ _ _ _ => rfl⟩
  | n + 1, st, p, cl', h, hpre, hJ => by
    obtain ⟨w, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨r, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
    have W₁ := wordStep_spec hsq hnd h₁ (h₃.prefix.trans hpre) hF hJ
    rw [← W₁.clog] at h₃
    have W₂ := genWords_spec hsq hnd hF n h₃ hpre (by rw [W₁.clog]; exact W₁.asked)
    have hofn : List.ofFn (Fin.cons w.1 r.1 : Fin (n + 1) → UInt64) = w.1 :: List.ofFn r.1 := by
      rw [List.ofFn_succ]
      simp
    rw [hofn]
    refine ⟨W₂.clog, W₂.digs.trans W₁.digs, fun q hq => (W₂.front_ne q hq).trans (W₁.front_ne q hq),
      ?_, ⟨W₁.match_, ?_⟩, W₂.asked, W₁.frame.trans (W₁.clog ▸ W₂.frame)⟩
    · rw [W₂.front, W₁.front]
      rfl
    · rw [← W₁.front]
      exact W₂.match_

theorem genDigest_spec {rr : RoundRec} (hsq : IsSqz rr.sq) (hnd : rr.reqs.Nodup)
    {clF : CLog fslots slots} (hF : FAgree f clF) {st : St fslots slots}
    {p : Digest × St fslots slots} {cl' : CLog fslots slots}
    (h : Outcome (genDigest DigestWords.digestWords rr st) st.clog p cl') (hpre : cl' <+: clF)
    (hJ : Asked st.clog rr (frontOf st rr.sq)) :
    ∃ st₁, WordsOK f rr st (words p.1) st₁ cl' ∧
      p.2 = { st₁ with digs := st₁.digs ++
        [(p.1, ⟨rr, decide (rr.reqs.length ≤ frontOf st₁ rr.sq)⟩)] } := by
  unfold genDigest at h
  obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
  refine ⟨r.2, ?_, rfl⟩
  have hw : words (DigestWords.digestWords.symm r.1) = List.ofFn r.1 := by
    rw [words, Equiv.apply_symm_apply]
  rw [hw]
  exact genWords_spec hsq hnd hF 4 h₁ hpre hJ

end Words

/-! ## The branches of the simulator -/

section Branches

variable [NeZero fslots] [NeZero slots] {sep : DomainSep} {G : Grammar} {s₀ : Digest}

theorem merkleQ_tInput (sep : DomainSep) (P : ByteArray) : merkleQ sep (tInput sep P) = none := by
  cases h : merkleQ sep (tInput sep P) with
  | none => rfl
  | some q =>
    rcases merkleQ_eq_some h with ⟨r, hr, -⟩ | ⟨a, b, hr, -⟩ <;>
      cases HashCall.input_injective sep hr

theorem transcriptP_tInput (sep : DomainSep) (P : ByteArray) :
    transcriptP sep (tInput sep P) = some P := by
  unfold transcriptP
  have h : ∃ b, tInput sep P = (HashCall.transcript b).input sep := ⟨P, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have := HashCall.input_injective sep (Classical.choose_spec h)
  simp only [HashCall.transcript.injEq] at this
  rw [← this]

theorem eq_of_transcriptP {x : DomainSep.KeyedInput} {P : ByteArray}
    (h : transcriptP sep x = some P) : x = tInput sep P := by
  unfold transcriptP at h
  split_ifs at h with hx
  cases h
  exact Classical.choose_spec hx

theorem simStep_tInput (st : St fslots slots) (P : ByteArray) :
    simStep DigestWords.digestWords sep G s₀ st (tInput sep P) =
      transcriptStep DigestWords.digestWords G s₀ P st := by
  simp only [simStep, merkleQ_tInput, transcriptP_tInput]

theorem ts_init {P rest : ByteArray} (hP : P = G.initBytes ++ rest) (st : St fslots slots) :
    transcriptStep DigestWords.digestWords G s₀ P st =
      match G.parse [] rest with
      | some m => roundStep DigestWords.digestWords G [] 0 s₀ m st
      | none => junkDigest st := by
  have hI : ∃ rest, P = G.initBytes ++ rest := ⟨rest, hP⟩
  unfold transcriptStep
  rw [dite_eq_left_of_eq_true (eq_true hI)]
  have hc : Classical.choose hI = rest :=
    append_right_inj ((Classical.choose_spec hI).symm.trans hP)
  rw [hc]
  rfl

theorem ts_digest {P rest : ByteArray} {d : Digest} (hI : ¬ ∃ rest, P = G.initBytes ++ rest)
    (hP : P = d.toBytes ++ rest) (st : St fslots slots) :
    transcriptStep DigestWords.digestWords G s₀ P st =
      match st.digs.lookup d with
      | none => junkDigest st
      | some info =>
        if rest.size = 0 then
          if info.terminal then junkDigest st else genDigest DigestWords.digestWords info.rr st
        else if info.terminal then
          match G.parse info.rr.hist rest with
          | some m => roundStep DigestWords.digestWords G info.rr.hist info.rr.stepAfter
              info.rr.state m st
          | none => junkDigest st
        else junkDigest st := by
  have hD : ∃ (d : Digest) (rest : ByteArray), P = d.toBytes ++ rest := ⟨d, rest, hP⟩
  unfold transcriptStep
  rw [dite_eq_right_of_eq_false (eq_false hI), dite_eq_left_of_eq_true (eq_true hD)]
  obtain ⟨hd, hr⟩ :=
    toBytes_append_inj ((Classical.choose_spec (Classical.choose_spec hD)).symm.trans hP)
  rw [hr, hd]
  rfl

theorem ts_other {P : ByteArray} (hI : ¬ ∃ rest, P = G.initBytes ++ rest)
    (hD : ¬ ∃ (d : Digest) (rest : ByteArray), P = d.toBytes ++ rest) (st : St fslots slots) :
    transcriptStep DigestWords.digestWords G s₀ P st = junkDigest st := by
  unfold transcriptStep
  rw [dite_eq_right_of_eq_false (eq_false hI), dite_eq_right_of_eq_false (eq_false hD)]

theorem dropLast_splitToSponge (m : RawMsg) :
    ∀ c ∈ (splitToSponge m).dropLast, ∃ c', c = .absorb c' := by
  obtain ⟨A, c, e⟩ := splitToSponge_eq m
  rw [e, List.dropLast_concat]
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨a, rfl⟩

/-- A round the simulator starts: the sponge steps of its message from step `i` and state `s`
end in a squeeze query `q.1` whose state is fresh, which it asks, and it answers with the first
digest of the round. -/
def FreshRound (G : Grammar) (hist : List RawMsg) (m : RawMsg) (i : ℕ) (s : Digest)
    (st : St fslots slots) (p : Digest × St fslots slots) (cl' : CLog fslots slots) : Prop :=
  ∃ (q : Sq × St fslots slots) (l₁ : CLog fslots slots)
    (a : ChalB 64 (stateJ (fslots := fslots) (slots := slots)) × CLog fslots slots)
    (l₂ : CLog fslots slots),
    (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests ∧
    Outcome (absorbSteps i s (splitToSponge m) st) st.clog q l₁ ∧
    l₁.dlookup (coordQ q.1 stateJ) = none ∧ Outcome (qryC l₁ q.1 stateJ) l₁ a l₂ ∧ a.2 = l₂ ∧
    Outcome (genDigest DigestWords.digestWords
      ⟨hist ++ [m], q.1.1 + 1, q.1, a.1, reqsOf (G.sched (hist ++ [m]))⟩
      { q.2 with clog := a.2 }) l₂ p cl'

theorem roundStep_cases {hist : List RawMsg} {i : ℕ} {s : Digest} {m : RawMsg}
    {st : St fslots slots} {p : Digest × St fslots slots} {cl' : CLog fslots slots}
    (h : Outcome (roundStep DigestWords.digestWords G hist i s m st) st.clog p cl') :
    (Plain st p cl' ∧ (G.maxDigests < (Cryptix.CertiFRI.Exec.digestsIn m).length ∨
      ∃ (q : Sq × St fslots slots) (l₁ : CLog fslots slots),
        Outcome (absorbSteps i s (splitToSponge m) st) st.clog q l₁ ∧
        l₁.dlookup (coordQ q.1 stateJ) ≠ none ∧ l₁ <+: cl')) ∨
    FreshRound G hist m i s st p cl' := by
  unfold roundStep at h
  split_ifs at h with hm
  · obtain ⟨q, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨hq₁, hq₂, hq₃⟩ := absorbSteps_st _ _ _ h₁
    have hfr₁ := absorbSteps_frame _ _ _ (dropLast_splitToSponge m) h₁
    split_ifs at h₂ with hf
    · obtain ⟨a, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
      have ha := qryC_outcome h₃ (hq₁ ▸ rfl)
      right
      rw [hq₁] at hf h₃
      exact ⟨q, l₁, a, l₂, hm, h₁, hf, h₃, ha, h₄⟩
    · left
      rw [← hq₁] at h₂
      have := plain_junk h₂
      refine ⟨⟨this.clog, this.digs.trans hq₂, this.front.trans hq₃,
        hfr₁.trans (hq₁ ▸ this.frame)⟩, .inr ⟨q, l₁, h₁, by rw [← hq₁]; exact hf, hq₁ ▸ h₂.prefix⟩⟩
  · exact .inl ⟨plain_junk h, .inl (by omega)⟩

/-- The base of a round the simulator starts: the bytes before the first hash for the first
round, the last digest of the previous round otherwise; with the step and state it starts
from. -/
def BaseS (G : Grammar) (s₀ : Digest) (st : St fslots slots) (hist : List RawMsg) (b : ByteArray)
    (i : ℕ) (s : Digest) : Prop :=
  (hist = [] ∧ b = G.initBytes ∧ i = 0 ∧ s = s₀) ∨
  ∃ d info, st.digs.lookup d = some info ∧ info.terminal = true ∧ hist = info.rr.hist ∧
    b = d.toBytes ∧ i = info.rr.stepAfter ∧ s = info.rr.state

/-- **The branches of the simulator**: a step that changes only the coordinate log, a new round,
or the next digest of a round. -/
theorem simStep_cases {st : St fslots slots} {x : DomainSep.KeyedInput}
    {p : Digest × St fslots slots} {cl' : CLog fslots slots}
    (h : Outcome (simStep DigestWords.digestWords sep G s₀ st x) st.clog p cl') :
    Plain st p cl' ∨
    (∃ hist b rest m i s, x = tInput sep (b ++ rest) ∧ BaseS G s₀ st hist b i s ∧
      G.parse hist rest = some m ∧ FreshRound G hist m i s st p cl') ∨
    (∃ d info, x = tInput sep d.toBytes ∧ st.digs.lookup d = some info ∧
      info.terminal = false ∧
      Outcome (genDigest DigestWords.digestWords info.rr st) st.clog p cl') := by
  unfold simStep at h
  split at h
  · exact .inl (plain_merkle h)
  · split at h
    · next P hP =>
      have hx := eq_of_transcriptP hP
      by_cases hI : ∃ rest, P = G.initBytes ++ rest
      · obtain ⟨rest, hr⟩ := hI
        rw [ts_init hr] at h
        split at h
        · next m hm =>
          rcases roundStep_cases h with hp | hp
          · exact .inl hp.1
          · exact .inr (.inl ⟨[], G.initBytes, rest, m, 0, s₀, hr ▸ hx,
              .inl ⟨rfl, rfl, rfl, rfl⟩, hm, hp⟩)
        · exact .inl (plain_junk h)
      · by_cases hD : ∃ (d : Digest) (rest : ByteArray), P = d.toBytes ++ rest
        · obtain ⟨d, rest, hr⟩ := hD
          rw [ts_digest hI hr] at h
          split at h
          · exact .inl (plain_junk h)
          · next info hinfo =>
            split_ifs at h with hsz ht ht
            · exact .inl (plain_junk h)
            · refine .inr (.inr ⟨d, info, ?_, hinfo, by simpa using ht, h⟩)
              rw [hx, hr, eq_empty_of_size hsz, ByteArray.append_empty]
            · split at h
              · next m hm =>
                rcases roundStep_cases h with hp | hp
                · exact .inl hp.1
                · exact .inr (.inl ⟨info.rr.hist, d.toBytes, rest, m, _, _, hr ▸ hx,
                    .inr ⟨d, info, hinfo, ht, rfl, rfl, rfl, rfl⟩, hm, hp⟩)
              · exact .inl (plain_junk h)
            · exact .inl (plain_junk h)
        · rw [ts_other hI hD] at h
          exact .inl (plain_junk h)
    · exact .inl (plain_junk h)

end Branches

/-! ## The invariant of the simulator -/

section Inv

variable (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) (sep : DomainSep) (G : Grammar)
  (s₀ : Digest)

/-- The round record of the rounds `hs` under the field-level oracle `f`. -/
def rrOf (hs : List RawMsg) : RoundRec where
  hist := hs
  stepAfter := (lastQ f s₀ hs).1 + 1
  sq := lastQ f s₀ hs
  state := (f (.chal (lastQ f s₀ hs).1 (lastQ f s₀ hs).2.1 (lastQ f s₀ hs).2.2)).1
  reqs := reqsOf (G.sched hs)

/-- The input buffer `b` from which the round after the rounds `hist` starts, in the registry of
`st`: the bytes before the first hash, or a registered digest that ends the rounds `hist`. -/
def Base (st : St fslots slots) (hist : List RawMsg) (b : ByteArray) : Prop :=
  (hist = [] ∧ b = G.initBytes) ∨
  ∃ d info, (d, info) ∈ st.digs ∧ info.terminal = true ∧ info.rr.hist = hist ∧ b = d.toBytes

/-- **The invariant of the simulator** between the byte-level log `l` and the state `st`, under
the field-level oracle `f` (every coordinate answer of the final coordinate log is read off `f`).
`σ d` is the number of requests of its round supplied before the registered digest `d`. -/
structure Inv (σ : Digest → ℕ) (l : Log ByteAns) (st : St fslots slots) : Prop where
  /-- Registered digests are distinct. -/
  nodup : (st.digs.map Prod.fst).Nodup
  /-- Registered digests are answers of the log. -/
  answer : ∀ d info, (d, info) ∈ st.digs → ∃ e ∈ l, e.2 = d
  /-- The words of a registered digest match the requests they supply. -/
  wordsOK : ∀ d info, (d, info) ∈ st.digs →
    WsMatch (f (.chal info.rr.sq.1 info.rr.sq.2.1 info.rr.sq.2.2)).2 info.rr.reqs (σ d) (words d) ∧
    info.terminal = decide (info.rr.reqs.length ≤ advs info.rr.reqs (σ d) (words d))
  /-- The round of a registered digest is the round of its messages under `f`, every sponge
  query of which the coordinate log holds. -/
  round : ∀ d info, (d, info) ∈ st.digs → info.rr.hist ≠ [] ∧ info.rr = rrOf f G s₀ info.rr.hist ∧
    ∀ q ∈ stepQs f 0 s₀ (chunksOf info.rr.hist), st.clog.dlookup (coordQ q stateJ) ≠ none
  /-- The round of a registered digest was started by a transcript hash of the log. -/
  start : ∀ d info, (d, info) ∈ st.digs → ∃ hist m b rest, info.rr.hist = hist ++ [m] ∧
    Base G st hist b ∧ G.parse hist rest = some m ∧ l.dlookup (tInput sep (b ++ rest)) ≠ none
  /-- The first hash of a round with a base and a parsing message is registered with the round. -/
  first : ∀ hist b m y, Base G st hist b → G.parse hist (obs3ListBytes m) = some m →
    (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests →
    l.dlookup (tInput sep (b ++ obs3ListBytes m)) = some y →
    ∃ info, (y, info) ∈ st.digs ∧ info.rr = rrOf f G s₀ (hist ++ [m]) ∧ σ y = 0
  /-- The rehash of a registered digest that does not end its round is the next digest of the
  round. -/
  next : ∀ d info, (d, info) ∈ st.digs → info.terminal = false → ∀ y,
    l.dlookup (tInput sep d.toBytes) = some y →
    ∃ info', (y, info') ∈ st.digs ∧ info'.rr = info.rr ∧
      σ y = advs info.rr.reqs (σ d) (words d)
  /-- A registered digest not yet rehashed is the last of its round. -/
  pending : ∀ d info, (d, info) ∈ st.digs → l.dlookup (tInput sep d.toBytes) = none →
    frontOf st info.rr.sq = advs info.rr.reqs (σ d) (words d) ∧
    ∀ d' info', (d', info') ∈ st.digs → info'.rr.sq = info.rr.sq → d' ≠ d →
      info'.terminal = false ∧ l.dlookup (tInput sep d'.toBytes) ≠ none
  /-- A round has at most one terminal digest. -/
  terminal : ∀ d info d' info', (d, info) ∈ st.digs → (d', info') ∈ st.digs →
    info.rr.sq = info'.rr.sq → info.terminal = true → info'.terminal = true → d = d'
  /-- Registered digests with the same squeeze query have the same round. -/
  sameRound : ∀ d info d' info', (d, info) ∈ st.digs → (d', info') ∈ st.digs →
    info.rr.sq = info'.rr.sq → info.rr = info'.rr
  /-- A coordinate of a squeeze query in the coordinate log belongs to a registered round. -/
  sqReg : ∀ q j, IsSqz q → st.clog.dlookup (coordQ q j) ≠ none →
    ∃ d info, (d, info) ∈ st.digs ∧ info.rr.sq = q
  /-- The coordinates of the squeeze query of a registered round asked so far are those of the
  requests supplied so far. -/
  asked : ∀ d info, (d, info) ∈ st.digs → Asked st.clog info.rr (frontOf st info.rr.sq)
  /-- A squeeze query of no registered round has supplied nothing. -/
  front0 : ∀ q, (∀ d info, (d, info) ∈ st.digs → info.rr.sq ≠ q) → frontOf st q = 0

variable {f sep G s₀}

theorem isSqz_rrOf {hs : List RawMsg} (h : hs ≠ []) : IsSqz (rrOf f G s₀ hs).sq := by
  obtain ⟨hs', m, rfl⟩ := List.eq_nil_or_concat hs |>.resolve_left h
  rw [List.concat_eq_append]
  exact isSqz_lastQ f s₀ hs' m

theorem Inv.isSqz {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {d : Digest} {info : DigInfo} (h : (d, info) ∈ st.digs) :
    IsSqz info.rr.sq := by
  obtain ⟨hne, hrr, -⟩ := hI.round d info h
  rw [hrr]
  exact isSqz_rrOf hne

theorem Inv.nodup_reqs {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {d : Digest} {info : DigInfo} (h : (d, info) ∈ st.digs) :
    info.rr.reqs.Nodup := by
  obtain ⟨-, hrr, -⟩ := hI.round d info h
  rw [hrr]
  exact nodup_reqsOf _

/-- The registered digest `d` holds the state coordinate of its squeeze query. -/
theorem Inv.sq_state {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {d : Digest} {info : DigInfo} (h : (d, info) ∈ st.digs) :
    st.clog.dlookup (coordQ info.rr.sq stateJ) ≠ none := by
  obtain ⟨hne, hrr, hq⟩ := hI.round d info h
  apply hq
  have hl := getLast?_lastQ f s₀ hne
  rw [hrr]
  exact List.mem_of_getLast? hl

theorem mem_of_lookup : ∀ {digs : List (Digest × DigInfo)} {d : Digest} {info : DigInfo},
    digs.lookup d = some info → (d, info) ∈ digs
  | [], _, _, h => by simp at h
  | (d', i') :: digs, d, info, h => by
    by_cases hd : d = d'
    · subst hd
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hb : (d == d') = false := by simp [hd]
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_of_mem : ∀ {digs : List (Digest × DigInfo)} {d : Digest} {info : DigInfo},
    (digs.map Prod.fst).Nodup → (d, info) ∈ digs → digs.lookup d = some info
  | [], _, _, _, h => by simp at h
  | (d', i') :: digs, d, info, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h with he | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [List.lookup]
    · have hd : d ≠ d' := fun hd => hn.1 ⟨(d, info), h, hd⟩
      have hb : (d == d') = false := by simp [hd]
      simp only [List.lookup, hb]
      exact lookup_of_mem hn.2 h

theorem info_unique {digs : List (Digest × DigInfo)} (hn : (digs.map Prod.fst).Nodup)
    {d : Digest} {info info' : DigInfo} (h : (d, info) ∈ digs) (h' : (d, info') ∈ digs) :
    info = info' :=
  Option.some.inj ((lookup_of_mem hn h).symm.trans (lookup_of_mem hn h'))

theorem ne_of_mem_fresh {l : Log ByteAns} {x : DomainSep.KeyedInput} (hx : l.dlookup x = none)
    {e : Sigma ByteAns} (he : e ∈ l) : e.1 ≠ x := by
  intro h
  have := List.dlookup_isSome.mpr (h ▸ List.mem_keys_of_mem he)
  rw [hx] at this
  cases this

theorem dlookup_snoc {l : Log ByteAns} {x z : DomainSep.KeyedInput} {y w : Digest}
    (h : (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup z = some w) :
    (z = x ∧ w = y) ∨ l.dlookup z = some w := by
  rw [List.dlookup_append] at h
  cases hl : l.dlookup z with
  | some v =>
    rw [hl, Option.some_or] at h
    exact .inr h
  | none =>
    rw [hl, Option.none_or] at h
    by_cases hz : z = x
    · subst hz
      rw [List.dlookup_cons_eq] at h
      exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [List.dlookup_cons_ne _ _ hz] at h
      cases h

theorem dlookup_snoc_ne_none {l : Log ByteAns} {x z : DomainSep.KeyedInput} {y : Digest}
    (h : l.dlookup z ≠ none) : (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup z ≠ none := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h
  rw [List.dlookup_append, hw]
  simp

theorem dlookup_snoc_self {l : Log ByteAns} {x : DomainSep.KeyedInput} {y : Digest}
    (hx : l.dlookup x = none) : (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup x = some y :=
  dlookup_append_single (W := ByteAns) y hx

theorem dlookup_ne_none_mono {cl cl' : CLog fslots slots} (hpre : cl <+: cl') {z}
    (h : cl.dlookup z ≠ none) : cl'.dlookup z ≠ none := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h
  rw [dlookup_of_prefix hw hpre]
  simp

/-- The facts a fresh answer `y` to `x` gives about the log `l`, when the extended log has no bad
entry. -/
structure FreshAns (z₀ : Digest) (l : Log ByteAns) (x : DomainSep.KeyedInput) (y : Digest) :
    Prop where
  fresh : l.dlookup x = none
  ne_answer : ∀ e ∈ l, e.2 ≠ y
  not_prefix : ∀ e ∈ l, ∀ r, e.1.payload ≠ y.toBytes ++ r
  ne_z₀ : ∀ e ∈ l ++ [(⟨x, y⟩ : Sigma ByteAns)], e.2 ≠ z₀

theorem freshAns_of {z₀ : Digest} {l : Log ByteAns} {x : DomainSep.KeyedInput} {y : Digest}
    (hx : l.dlookup x = none)
    (hb : ¬ ByteLinkHybrid.HybridBad z₀ (l ++ [(⟨x, y⟩ : Sigma ByteAns)])) :
    FreshAns z₀ l x y := by
  refine ⟨hx, fun e he hey => ?_, fun e he r hr => ?_, fun e he hez => hb (.inr ⟨e, he, hez⟩)⟩
  · exact hb (.inl (hasBad_iff.mpr ⟨l, (⟨x, y⟩ : Sigma ByteAns), [], rfl,
      .inl ⟨e, he, ne_of_mem_fresh hx he, y, by rw [← hey], rfl⟩⟩))
  · exact hb (.inl (hasBad_iff.mpr ⟨l, (⟨x, y⟩ : Sigma ByteAns), [], rfl, .inr ⟨e, he, r, hr⟩⟩))

theorem hybridBad_mono {z₀ : Digest} {l l' : Log ByteAns} (hl : l <+: l')
    (hb : ¬ ByteLinkHybrid.HybridBad z₀ l') : ¬ ByteLinkHybrid.HybridBad z₀ l := by
  obtain ⟨t, rfl⟩ := hl
  rintro (h | ⟨e, he, hez⟩)
  · obtain ⟨l₁, e, l₂, rfl, he⟩ := hasBad_iff.mp h
    exact hb (.inl (hasBad_iff.mpr ⟨l₁, e, l₂ ++ t, by simp, he⟩))
  · exact hb (.inr ⟨e, List.mem_append_left _ he, hez⟩)

theorem Inv.ne_answer {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {z₀ : Digest} {x : DomainSep.KeyedInput} {y : Digest}
    (hfa : FreshAns z₀ l x y) {d : Digest} {info : DigInfo} (h : (d, info) ∈ st.digs) : d ≠ y := by
  obtain ⟨e, he, rfl⟩ := hI.answer d info h
  exact hfa.ne_answer e he

theorem Inv.ne_z₀ {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {z₀ : Digest} {x : DomainSep.KeyedInput} {y : Digest}
    (hfa : FreshAns z₀ l x y) {d : Digest} {info : DigInfo} (h : (d, info) ∈ st.digs) :
    d ≠ z₀ := by
  obtain ⟨e, he, rfl⟩ := hI.answer d info h
  exact hfa.ne_z₀ e (List.mem_append_left _ he)

theorem Base.mono {st st' : St fslots slots} (hs : ∀ e ∈ st.digs, e ∈ st'.digs)
    {hist : List RawMsg} {b : ByteArray} (h : Base G st hist b) : Base G st' hist b := by
  rcases h with h | ⟨d, info, hm, h⟩
  · exact .inl h
  · exact .inr ⟨d, info, hs _ hm, h⟩

/-- A base in a registry that adds only the digest `y` is a base in the old registry, or `y`. -/
theorem Base.snoc {st st' : St fslots slots} {y : Digest}
    (hs : ∀ e ∈ st'.digs, e ∈ st.digs ∨ e.1 = y) {hist : List RawMsg} {b : ByteArray}
    (h : Base G st' hist b) : Base G st hist b ∨ b = y.toBytes := by
  rcases h with h | ⟨d, info, hm, h⟩
  · exact .inl (.inl h)
  · rcases hs _ hm with hm | hm
    · exact .inl (.inr ⟨d, info, hm, h⟩)
    · exact .inr (hm ▸ h.2.2)

theorem frontOf_congr {st st' : St fslots slots} (h : st'.front = st.front) (q : Sq) :
    frontOf st' q = frontOf st q := by
  unfold frontOf
  rw [h]

/-- **A step that changes only the coordinate log keeps the invariant**, when the new query is
neither the first hash of a round nor the rehash of a digest that does not end its round. -/
theorem inv_plain {σ : Digest → ℕ} {l : Log ByteAns} {st st' : St fslots slots}
    {x : DomainSep.KeyedInput} {y : Digest} {cl' : CLog fslots slots}
    (hI : Inv f sep G s₀ σ l st) (hp : Plain st (y, st') cl') (hpre : st.clog <+: cl')
    (h2 : ¬ ∃ hist b m, x = tInput sep (b ++ obs3ListBytes m) ∧ Base G st hist b ∧
      G.parse hist (obs3ListBytes m) = some m ∧ (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests)
    (h3 : ¬ ∃ d info, (d, info) ∈ st.digs ∧ info.terminal = false ∧ x = tInput sep d.toBytes) :
    Inv f sep G s₀ σ (l ++ [(⟨x, y⟩ : Sigma ByteAns)]) st' := by
  have hd : st'.digs = st.digs := hp.digs
  have hfr : ∀ q, frontOf st' q = frontOf st q := frontOf_congr hp.front
  have hcl : st'.clog = cl' := hp.clog
  have hbase : ∀ hist b, Base G st' hist b ↔ Base G st hist b := fun hist b => by
    unfold Base
    rw [hd]
  refine ⟨hd ▸ hI.nodup, fun d info h => ?_, fun d info h => ?_, fun d info h => ?_,
    fun d info h => ?_, fun hist b m y' hb hm hdg hy => ?_, fun d info h ht y' hy => ?_,
    fun d info h hy => ?_, fun d info d' info' h h' => ?_, fun d info d' info' h h' => ?_,
    fun q j hq h => ?_, fun d info h => ?_, fun q h => ?_⟩
  · rw [hd] at h
    obtain ⟨e, he, rfl⟩ := hI.answer d info h
    exact ⟨e, List.mem_append_left _ he, rfl⟩
  · rw [hd] at h
    exact hI.wordsOK d info h
  · rw [hd] at h
    obtain ⟨h₁, h₂, h₃⟩ := hI.round d info h
    exact ⟨h₁, h₂, fun q hq => hcl ▸ dlookup_ne_none_mono hpre (h₃ q hq)⟩
  · rw [hd] at h
    obtain ⟨hist, m, b, rest, h₁, h₂, h₃, h₄⟩ := hI.start d info h
    exact ⟨hist, m, b, rest, h₁, (hbase _ _).mpr h₂, h₃, dlookup_snoc_ne_none h₄⟩
  · rw [hbase] at hb
    rcases dlookup_snoc hy with ⟨hx, -⟩ | hy
    · exact absurd ⟨hist, b, m, hx.symm, hb, hm, hdg⟩ h2
    · rw [hd]
      exact hI.first hist b m y' hb hm hdg hy
  · rw [hd] at h ⊢
    rcases dlookup_snoc hy with ⟨hx, -⟩ | hy
    · exact absurd ⟨d, info, h, ht, hx.symm⟩ h3
    · exact hI.next d info h ht y' hy
  · rw [hd] at h
    have hy' : l.dlookup (tInput sep d.toBytes) = none := by
      by_contra hne
      exact (dlookup_snoc_ne_none (x := x) (y := y) hne) hy
    obtain ⟨h₁, h₂⟩ := hI.pending d info h hy'
    refine ⟨(hfr _).trans h₁, fun d' info' h' hs hne => ?_⟩
    rw [hd] at h'
    obtain ⟨h₃, h₄⟩ := h₂ d' info' h' hs hne
    exact ⟨h₃, dlookup_snoc_ne_none h₄⟩
  · rw [hd] at h h'
    exact hI.terminal d info d' info' h h'
  · rw [hd] at h h'
    exact hI.sameRound d info d' info' h h'
  · rw [hcl, hp.frame q j hq] at h
    rw [hd]
    exact hI.sqReg q j hq h
  · rw [hd] at h
    rw [hcl, hfr]
    exact (hI.asked d info h).mono le_rfl fun j _ => hp.frame _ j (hI.isSqz h)
  · rw [hd] at h
    rw [hfr]
    exact hI.front0 q h

/-- **A step that registers a digest `y` of the round `rr` keeps the invariant**, with `y`
supplying from `a` requests on. The digest is generated from a state `st₂` that differs from
`st` only on the coordinate log, and not on the coordinates of another squeeze query. -/
theorem inv_register [NeZero fslots] [NeZero slots] {σ : Digest → ℕ} {l : Log ByteAns}
    {st st₂ st' : St fslots slots} {x : DomainSep.KeyedInput} {y : Digest}
    {cl' clF : CLog fslots slots} {z₀ : Digest} {rr : RoundRec} {a : ℕ}
    (hI : Inv f sep G s₀ σ l st) (hfa : FreshAns z₀ l x y)
    (hF : FAgree f clF) (hpre : cl' <+: clF)
    (h₂digs : st₂.digs = st.digs) (h₂front : st₂.front = st.front) (h₂pre : st.clog <+: st₂.clog)
    (h₂frame : ∀ q j, IsSqz q → q ≠ rr.sq →
      st₂.clog.dlookup (coordQ q j) = st.clog.dlookup (coordQ q j))
    (hgen : Outcome (genDigest DigestWords.digestWords rr st₂) st₂.clog (y, st') cl')
    (hne : rr.hist ≠ []) (hrr : rr = rrOf f G s₀ rr.hist)
    (hchain : ∀ q ∈ stepQs f 0 s₀ (chunksOf rr.hist), st₂.clog.dlookup (coordQ q stateJ) ≠ none)
    (hstart : ∃ hist m b rest, rr.hist = hist ++ [m] ∧ Base G st hist b ∧
      G.parse hist rest = some m ∧
      (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup (tInput sep (b ++ rest)) ≠ none)
    (hasked : Asked st₂.clog rr a) (ha : frontOf st rr.sq = a)
    (hmem : ∀ d info, (d, info) ∈ st.digs → info.rr.sq = rr.sq → info.rr = rr ∧
      info.terminal = false ∧
      (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup (tInput sep d.toBytes) ≠ none)
    (hself : ∀ r, x.payload ≠ y.toBytes ++ r)
    (hfirstX : ∀ hist b m, x = tInput sep (b ++ obs3ListBytes m) → Base G st hist b →
      G.parse hist (obs3ListBytes m) = some m →
      (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests → rr = rrOf f G s₀ (hist ++ [m]) ∧ a = 0)
    (hnextX : ∀ d info, (d, info) ∈ st.digs → info.terminal = false → x = tInput sep d.toBytes →
      info.rr = rr ∧ a = advs info.rr.reqs (σ d) (words d)) :
    Inv f sep G s₀ (Function.update σ y a) (l ++ [(⟨x, y⟩ : Sigma ByteAns)]) st' := by
  have hsq : IsSqz rr.sq := by rw [hrr]; exact isSqz_rrOf hne
  have hnd : rr.reqs.Nodup := by rw [hrr]; exact nodup_reqsOf _
  have hfa₂ : frontOf st₂ rr.sq = a := (frontOf_congr h₂front _).trans ha
  have hJ : Asked st₂.clog rr (frontOf st₂ rr.sq) := by rw [hfa₂]; exact hasked
  obtain ⟨st₁, W, hst'⟩ := genDigest_spec hsq hnd hF hgen hpre hJ
  simp only at hst'
  subst hst'
  set iy : DigInfo := ⟨rr, decide (rr.reqs.length ≤ frontOf st₁ rr.sq)⟩ with hiy
  have hdigs : (∀ d info, (d, info) ∈ st₁.digs ++ [(y, iy)] ↔
      (d, info) ∈ st.digs ∨ (d = y ∧ info = iy)) := fun d info => by
    rw [W.digs, h₂digs, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  have hyn : ∀ d info, (d, info) ∈ st.digs → d ≠ y := fun d info h => hI.ne_answer hfa h
  have hσ : ∀ d info, (d, info) ∈ st.digs → Function.update σ y a d = σ d :=
    fun d info h => Function.update_of_ne (hyn d info h) _ _
  have hσy : Function.update σ y a y = a := by simp
  have hfr_ne : ∀ q, q ≠ rr.sq → frontOf st₁ q = frontOf st q :=
    fun q hq => (W.front_ne q hq).trans (frontOf_congr h₂front q)
  have hfr_sq : frontOf st₁ rr.sq = advs rr.reqs a (words y) := by rw [W.front, hfa₂]
  have hpre₂ : st₂.clog <+: cl' := hgen.prefix
  have hpre₁ : st.clog <+: cl' := h₂pre.trans hpre₂
  have hcl_ne : ∀ q j, IsSqz q → q ≠ rr.sq →
      cl'.dlookup (coordQ q j) = st.clog.dlookup (coordQ q j) :=
    fun q j hq hne' => (W.frame q j hq (.inl hne')).trans (h₂frame q j hq hne')
  have hsub : ∀ e ∈ st.digs, e ∈ st₁.digs ++ [(y, iy)] := fun e he => by
    rw [W.digs, h₂digs]; exact List.mem_append_left _ he
  have hsnoc : ∀ e ∈ ({ st₁ with digs := st₁.digs ++ [(y, iy)] } : St fslots slots).digs,
      e ∈ st.digs ∨ e.1 = y := fun e he => by
    obtain ⟨d, info⟩ := e
    rcases (hdigs d info).mp he with h | ⟨rfl, -⟩
    · exact .inl h
    · exact .inr rfl
  have hold : ∀ e ∈ l, e ∈ l ++ [(⟨x, y⟩ : Sigma ByteAns)] := fun e he => List.mem_append_left _ he
  refine ⟨?_, fun d info h0 => ?_, fun d info h0 => ?_, fun d info h0 => ?_, fun d info h0 => ?_,
    fun hist b m y' hb hm hdg hy => ?_, fun d info h0 ht y' hy => ?_, fun d info h0 hy => ?_,
    fun d info d' info' h0 h0' hs ht ht' => ?_, fun d info d' info' h0 h0' hs => ?_,
    fun q j hq h => ?_, fun d info h0 => ?_, fun q h => ?_⟩
  · -- nodup
    show ((st₁.digs ++ [(y, iy)]).map Prod.fst).Nodup
    rw [W.digs, h₂digs, List.map_append, List.nodup_append]
    refine ⟨hI.nodup, List.nodup_singleton _, fun d hd d' hd' => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hd'
    obtain ⟨⟨d₀, i₀⟩, hm, rfl⟩ := List.mem_map.mp hd
    rw [hd']
    exact hyn d₀ i₀ hm
  · -- answer
    rcases (hdigs d info).mp h0 with h | ⟨rfl, -⟩
    · obtain ⟨e, he, rfl⟩ := hI.answer d info h
      exact ⟨e, hold e he, rfl⟩
    · exact ⟨⟨x, d⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · -- wordsOK
    rcases (hdigs d info).mp h0 with h | ⟨rfl, rfl⟩
    · rw [hσ d info h]; exact hI.wordsOK d info h
    · rw [hσy]
      refine ⟨by rw [← hfa₂]; exact W.match_, ?_⟩
      show decide (rr.reqs.length ≤ frontOf st₁ rr.sq) = _
      rw [hfr_sq]
  · -- round
    rcases (hdigs d info).mp h0 with h | ⟨-, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hI.round d info h
      exact ⟨h₁, h₂, fun q hq => W.clog ▸ dlookup_ne_none_mono hpre₁ (h₃ q hq)⟩
    · exact ⟨hne, hrr, fun q hq => W.clog ▸ dlookup_ne_none_mono hpre₂ (hchain q hq)⟩
  · -- start
    rcases (hdigs d info).mp h0 with h | ⟨-, rfl⟩
    · obtain ⟨hist, m, b, rest, h₁, h₂, h₃, h₄⟩ := hI.start d info h
      exact ⟨hist, m, b, rest, h₁, h₂.mono hsub, h₃, dlookup_snoc_ne_none h₄⟩
    · obtain ⟨hist, m, b, rest, h₁, h₂, h₃, h₄⟩ := hstart
      exact ⟨hist, m, b, rest, h₁, h₂.mono hsub, h₃, h₄⟩
  · -- first
    rcases dlookup_snoc hy with ⟨hx, hyy⟩ | hy
    · rw [hyy]
      rcases Base.snoc hsnoc hb with hb | rfl
      · obtain ⟨h₁, h₂⟩ := hfirstX hist b m hx.symm hb hm hdg
        exact ⟨iy, List.mem_append_right _ (List.mem_singleton_self _), h₁, by rw [hσy, h₂]⟩
      · exact absurd (by rw [← hx]; rfl) (hself (obs3ListBytes m))
    · rcases Base.snoc hsnoc hb with hb | rfl
      · obtain ⟨info, h₁, h₂, h₃⟩ := hI.first hist b m y' hb hm hdg hy
        exact ⟨info, hsub _ h₁, h₂, by rw [hσ _ _ h₁, h₃]⟩
      · exact absurd rfl (hfa.not_prefix _ (List.of_mem_dlookup hy) (obs3ListBytes m))
  · -- next
    rcases (hdigs d info).mp h0 with h | ⟨rfl, rfl⟩
    · rcases dlookup_snoc hy with ⟨hx, hyy⟩ | hy
      · rw [hyy]
        obtain ⟨h₁, h₂⟩ := hnextX d info h ht hx.symm
        exact ⟨iy, List.mem_append_right _ (List.mem_singleton_self _), h₁.symm,
          by rw [hσy, hσ d info h, h₂]⟩
      · obtain ⟨info', h₁, h₂, h₃⟩ := hI.next d info h ht y' hy
        exact ⟨info', hsub _ h₁, h₂, by rw [hσ _ _ h₁, hσ _ _ h, h₃]⟩
    · rcases dlookup_snoc hy with ⟨hx, -⟩ | hy
      · exact absurd (by rw [← hx]; exact ByteArray.append_empty.symm)
          (hself ByteArray.empty)
      · exact absurd ByteArray.append_empty.symm
          (hfa.not_prefix _ (List.of_mem_dlookup hy) ByteArray.empty)
  · -- pending
    rcases (hdigs d info).mp h0 with h | ⟨rfl, rfl⟩
    · have hy' : l.dlookup (tInput sep d.toBytes) = none := by
        by_contra hne'
        exact (dlookup_snoc_ne_none (x := x) (y := y) hne') hy
      by_cases hs : info.rr.sq = rr.sq
      · exact absurd hy (hmem d info h hs).2.2
      · obtain ⟨h₁, h₂⟩ := hI.pending d info h hy'
        refine ⟨?_, fun d' info' h0' hs' hne' => ?_⟩
        · show frontOf st₁ info.rr.sq = _
          rw [hfr_ne _ hs, h₁, hσ d info h]
        · rcases (hdigs d' info').mp h0' with h' | ⟨rfl, rfl⟩
          · obtain ⟨h₃, h₄⟩ := h₂ d' info' h' hs' hne'
            exact ⟨h₃, dlookup_snoc_ne_none h₄⟩
          · exact absurd hs'.symm hs
    · refine ⟨?_, fun d' info' h0' hs' hne' => ?_⟩
      · show frontOf st₁ rr.sq = _
        rw [hfr_sq, hσy]
      · rcases (hdigs d' info').mp h0' with h' | ⟨rfl, -⟩
        · exact (hmem d' info' h' hs').2
        · exact absurd rfl hne'
  · -- terminal
    rcases (hdigs d info).mp h0 with h | ⟨rfl, rfl⟩ <;>
      rcases (hdigs d' info').mp h0' with h' | ⟨rfl, rfl⟩
    · exact hI.terminal d info d' info' h h' hs ht ht'
    · rw [(hmem d info h hs).2.1] at ht; cases ht
    · rw [(hmem d' info' h' hs.symm).2.1] at ht'; cases ht'
    · rfl
  · -- sameRound
    rcases (hdigs d info).mp h0 with h | ⟨rfl, rfl⟩ <;>
      rcases (hdigs d' info').mp h0' with h' | ⟨rfl, rfl⟩
    · exact hI.sameRound d info d' info' h h' hs
    · exact (hmem d info h hs).1
    · exact (hmem d' info' h' hs.symm).1.symm
    · rfl
  · -- sqReg
    by_cases hqs : q = rr.sq
    · exact ⟨y, iy, List.mem_append_right _ (List.mem_singleton_self _), hqs.symm⟩
    · have h' : st.clog.dlookup (coordQ q j) ≠ none := by
        rw [← hcl_ne q j hq hqs, ← W.clog]; exact h
      obtain ⟨d, info, h₁, h₂⟩ := hI.sqReg q j hq h'
      exact ⟨d, info, hsub _ h₁, h₂⟩
  · -- asked
    show Asked st₁.clog info.rr (frontOf st₁ info.rr.sq)
    rw [W.clog]
    by_cases hs : info.rr.sq = rr.sq
    · have hrr' : info.rr = rr := by
        rcases (hdigs d info).mp h0 with h | ⟨-, rfl⟩
        · exact (hmem d info h hs).1
        · rfl
      rw [hrr']
      exact W.asked
    · rcases (hdigs d info).mp h0 with h | ⟨-, rfl⟩
      · rw [hfr_ne _ hs]
        exact (hI.asked d info h).mono le_rfl fun j _ => hcl_ne _ j (hI.isSqz h) hs
      · exact absurd rfl hs
  · -- front0
    have hq : q ≠ rr.sq := fun hq => h y iy (List.mem_append_right _ (List.mem_singleton_self _))
      hq.symm
    show frontOf st₁ q = 0
    rw [hfr_ne q hq]
    exact hI.front0 q fun d info hm => h d info (hsub _ hm)

end Inv

/-! ## The invariant is kept by every step -/

section Step

variable {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} {sep : DomainSep} {G : Grammar}
  {s₀ : Digest}

theorem mem_dropLast_or {l : List Sq} {a q : Sq} (h : l.getLast? = some a) (hq : q ∈ l) :
    q ∈ l.dropLast ∨ q = a := by
  have hne : l ≠ [] := by rintro rfl; cases h
  rw [← List.dropLast_concat_getLast hne, List.mem_append, List.mem_singleton] at hq
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
  exact hq.imp id fun hq => hq.trans h

theorem prefix_init (hinit : 32 ≤ G.initBytes.size) {d : Digest} {r r' : ByteArray}
    (h : d.toBytes ++ r = G.initBytes ++ r') : prefixDigest G.initBytes = d :=
  prefixDigest_eq hinit h

theorem Inv.base_unique {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {hist : List RawMsg} {b₁ b₂ : ByteArray}
    (h₁ : Base G st hist b₁) (h₂ : Base G st hist b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨hh, rfl⟩ | ⟨d₁, i₁, m₁, t₁, hh₁, rfl⟩ <;>
    rcases h₂ with ⟨hh', rfl⟩ | ⟨d₂, i₂, m₂, t₂, hh₂, rfl⟩
  · rfl
  · exact absurd (hh₂.trans hh) (hI.round d₂ i₂ m₂).1
  · exact absurd (hh₁.trans hh') (hI.round d₁ i₁ m₁).1
  · have e₁ := (hI.round d₁ i₁ m₁).2.1
    have e₂ := (hI.round d₂ i₂ m₂).2.1
    rw [hh₁] at e₁
    rw [hh₂] at e₂
    rw [hI.terminal d₁ i₁ d₂ i₂ m₁ m₂ (by rw [e₁, e₂]) t₁ t₂]

theorem Inv.decomp {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) (hinit : 32 ≤ G.initBytes.size)
    (hz : ∀ d info, (d, info) ∈ st.digs → d ≠ prefixDigest G.initBytes)
    {hist hist₂ : List RawMsg} {b b₂ : ByteArray} {m m₂ : RawMsg}
    (he : b ++ obs3ListBytes m = b₂ ++ obs3ListBytes m₂) (hb : Base G st hist b)
    (hb₂ : Base G st hist₂ b₂) (hm : G.parse hist (obs3ListBytes m) = some m)
    (hm₂ : G.parse hist₂ (obs3ListBytes m₂) = some m₂) : hist = hist₂ ∧ m = m₂ := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨d, i, hdi, -, rfl, rfl⟩ <;>
    rcases hb₂ with ⟨rfl, rfl⟩ | ⟨d₂, i₂, hdi₂, -, rfl, rfl⟩
  · have := append_right_inj he
    rw [this, hm₂] at hm
    exact ⟨rfl, (Option.some.inj hm).symm⟩
  · exact absurd (prefix_init hinit he.symm) (hz d₂ i₂ hdi₂).symm
  · exact absurd (prefix_init hinit he) (hz d i hdi).symm
  · obtain ⟨rfl, hbytes⟩ := toBytes_append_inj he
    obtain rfl := info_unique hI.nodup hdi hdi₂
    rw [hbytes, hm₂] at hm
    exact ⟨rfl, (Option.some.inj hm).symm⟩

theorem BaseS.base {st : St fslots slots} {hist : List RawMsg} {b : ByteArray} {i : ℕ}
    {s : Digest} (h : BaseS G s₀ st hist b i s) : Base G st hist b := by
  rcases h with ⟨h₁, h₂, -⟩ | ⟨d, info, h₁, h₂, h₃, h₄, -⟩
  · exact .inl ⟨h₁, h₂⟩
  · exact .inr ⟨d, info, mem_of_lookup h₁, h₂, h₃.symm, h₄⟩

theorem BaseS.endOf {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {hist : List RawMsg} {b : ByteArray} {i : ℕ} {s : Digest}
    (h : BaseS G s₀ st hist b i s) : (i, s) = endOf f 0 s₀ (chunksOf hist) ∧
      ∀ q ∈ stepQs f 0 s₀ (chunksOf hist), st.clog.dlookup (coordQ q stateJ) ≠ none := by
  rcases h with ⟨rfl, -, rfl, rfl⟩ | ⟨d, info, h₁, -, rfl, -, rfl, rfl⟩
  · exact ⟨rfl, by simp [chunksOf, stepQs]⟩
  · obtain ⟨hne, hrr, hq⟩ := hI.round d info (mem_of_lookup h₁)
    refine ⟨?_, hq⟩
    rw [endOf_chunksOf f s₀ hne, hrr]
    rfl

variable [NeZero fslots] [NeZero slots]

theorem Inv.simStep_first {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) (hinit : 32 ≤ G.initBytes.size)
    (hz : ∀ d info, (d, info) ∈ st.digs → d ≠ prefixDigest G.initBytes)
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    {hist : List RawMsg} {b : ByteArray} {m : RawMsg} (hb : Base G st hist b)
    (hm : G.parse hist (obs3ListBytes m) = some m) :
    ∃ i s, BaseS G s₀ st hist b i s ∧
      simStep DigestWords.digestWords sep G s₀ st (tInput sep (b ++ obs3ListBytes m)) =
        roundStep DigestWords.digestWords G hist i s m st := by
  rw [simStep_tInput]
  rcases hb with ⟨rfl, rfl⟩ | ⟨d, info, hdi, ht, rfl, rfl⟩
  · refine ⟨0, s₀, .inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [ts_init rfl, hm]
  · have hI' : ¬ ∃ rest, d.toBytes ++ obs3ListBytes m = G.initBytes ++ rest := fun ⟨rest, hr⟩ =>
      hz d info hdi (prefix_init hinit hr).symm
    have hsz : (obs3ListBytes m).size ≠ 0 := fun h0 => by
      rw [eq_empty_of_size h0, hne _ (hI.round d info hdi).1] at hm
      cases hm
    refine ⟨info.rr.stepAfter, info.rr.state,
      .inr ⟨d, info, lookup_of_mem hI.nodup hdi, ht, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [ts_digest hI' rfl, lookup_of_mem hI.nodup hdi]
    dsimp only
    simp only [hsz, ↓reduceIte, ht, hm]

theorem Inv.simStep_next {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) (hinit : 32 ≤ G.initBytes.size)
    (hz : ∀ d info, (d, info) ∈ st.digs → d ≠ prefixDigest G.initBytes)
    {d : Digest} {info : DigInfo} (hdi : (d, info) ∈ st.digs) (ht : info.terminal = false) :
    simStep DigestWords.digestWords sep G s₀ st (tInput sep d.toBytes) =
      genDigest DigestWords.digestWords info.rr st := by
  rw [simStep_tInput]
  have he : d.toBytes = d.toBytes ++ ByteArray.empty := ByteArray.append_empty.symm
  have hI' : ¬ ∃ rest, d.toBytes = G.initBytes ++ rest := fun ⟨rest, hr⟩ =>
    hz d info hdi (prefix_init hinit (he.symm.trans hr)).symm
  rw [ts_digest hI' he, lookup_of_mem hI.nodup hdi]
  dsimp only
  simp only [show ByteArray.empty.size = 0 from rfl, ↓reduceIte, ht, Bool.false_eq_true]

omit [NeZero fslots] [NeZero slots] in
/-- **The squeeze query of a round of the transcript is fresh when the simulator starts the
round**: an earlier round with the same squeeze query has the same messages
(`hist_unique`, no `SpongeBad`), so it was started by the same transcript hash. -/
theorem Inv.round_fresh {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {clF : CLog fslots slots} (hco : CoordsOf (idealCoords fslots slots 64) L clF)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    {hist : List RawMsg} {b : ByteArray} {m : RawMsg} {i : ℕ} {s : Digest}
    (hx : l.dlookup (tInput sep (b ++ obs3ListBytes m)) = none)
    (hm : G.parse hist (obs3ListBytes m) = some m) (hBS : BaseS G s₀ st hist b i s)
    {q : Sq × St fslots slots} {l₁ : CLog fslots slots}
    (habs : Outcome (absorbSteps i s (splitToSponge m) st) st.clog q l₁) (hpre : l₁ <+: clF)
    (hst : l₁.dlookup (coordQ q.1 stateJ) ≠ none) : False := by
  have hF := fAgree_of hco hf
  obtain ⟨hlast, hdrop⟩ := absorbSteps_run hF i s _ (splitToSponge_ne_nil m) habs hpre
  obtain ⟨hie, hch⟩ := hBS.endOf hI
  have hlq := lastQ_snoc f s₀ hist m
  rw [← hie] at hlq
  have hq : q.1 = lastQ f s₀ (hist ++ [m]) := Option.some.inj (hlast.symm.trans hlq)
  have hsqz : IsSqz q.1 := hq ▸ isSqz_lastQ f s₀ hist m
  have hfr := absorbSteps_frame _ _ _ (dropLast_splitToSponge m) habs
  have hpre₀ : st.clog <+: clF := habs.prefix.trans hpre
  obtain ⟨d', info', hmem, hsq'⟩ := hI.sqReg q.1 stateJ hsqz (by rw [← hfr _ _ hsqz]; exact hst)
  obtain ⟨hne', hrr', hch'⟩ := hI.round d' info' hmem
  have hsqe : lastQ f s₀ info'.rr.hist = lastQ f s₀ (hist ++ [m]) := by
    rw [← hq, ← hsq', hrr']
    rfl
  have hH := hist_unique f hbad hne' (by simp)
    (fun q' hq' => inL_of hco hf (dlookup_ne_none_mono hpre₀ (hch' q' hq')))
    (fun q' hq' => by
      rw [stepQs_snoc, List.mem_append] at hq'
      rcases hq' with hq' | hq'
      · exact inL_of hco hf (dlookup_ne_none_mono hpre₀ (hch q' hq'))
      · rw [← hie] at hq'
        rcases mem_dropLast_or hlast hq' with hq' | rfl
        · exact inL_of hco hf (dlookup_ne_none_mono hpre (hdrop q' hq'))
        · exact inL_of hco hf (dlookup_ne_none_mono hpre hst)) hsqe
  obtain ⟨hist₃, m₃, b₃, rest₃, h₁, h₂, h₃, h₄⟩ := hI.start d' info' hmem
  rw [hH] at h₁
  obtain ⟨rfl, hm₃⟩ := List.append_inj' h₁ rfl
  obtain rfl : m = m₃ := by simpa using hm₃
  rw [hinj _ _ _ _ h₃ hm, hI.base_unique h₂ hBS.base] at h₄
  exact h₄ hx

/-- A new round keeps the invariant. -/
theorem Inv.roundStart {σ : Digest → ℕ} {l : Log ByteAns} {st st' : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) {x : DomainSep.KeyedInput} {y : Digest}
    (hfa : FreshAns (prefixDigest G.initBytes) l x y) (hinit : 32 ≤ G.initBytes.size)
    {cl' clF : CLog fslots slots} (hF : FAgree f clF) (hpre : cl' <+: clF)
    {hist : List RawMsg} {b rest : ByteArray} {m : RawMsg} {i : ℕ} {s : Digest}
    (hxe : x = tInput sep (b ++ rest)) (hBS : BaseS G s₀ st hist b i s)
    (hm : G.parse hist rest = some m) (hfr : FreshRound G hist m i s st (y, st') cl')
    (hfirstX : ∀ hist₂ b₂ m₂, x = tInput sep (b₂ ++ obs3ListBytes m₂) → Base G st hist₂ b₂ →
      G.parse hist₂ (obs3ListBytes m₂) = some m₂ →
      (Cryptix.CertiFRI.Exec.digestsIn m₂).length ≤ G.maxDigests → hist₂ = hist ∧ m₂ = m)
    (hnextX : ∀ d info, (d, info) ∈ st.digs → info.terminal = false → x ≠ tInput sep d.toBytes) :
    ∃ σ', Inv f sep G s₀ σ' (l ++ [(⟨x, y⟩ : Sigma ByteAns)]) st' := by
  obtain ⟨q, l₁, a, l₂, -, habs, hfresh, hq, ha2, hgen⟩ := hfr
  subst ha2
  obtain ⟨hq₁, hq₂, hq₃⟩ := absorbSteps_st _ _ _ habs
  have hpre₂ : a.2 <+: cl' := hgen.prefix
  have hpre₁ : l₁ <+: a.2 := hq.prefix
  have hpre₀ : st.clog <+: l₁ := habs.prefix
  obtain ⟨hlast, hdrop⟩ :=
    absorbSteps_run hF i s _ (splitToSponge_ne_nil m) habs (hpre₁.trans (hpre₂.trans hpre))
  obtain ⟨hie, hch⟩ := hBS.endOf hI
  have hlq := lastQ_snoc f s₀ hist m
  rw [← hie] at hlq
  have hq1 : q.1 = lastQ f s₀ (hist ++ [m]) := Option.some.inj (hlast.symm.trans hlq)
  have hsqz : IsSqz q.1 := hq1 ▸ isSqz_lastQ f s₀ hist m
  have hfrm := absorbSteps_frame _ _ _ (dropLast_splitToSponge m) habs
  obtain ⟨-, ⟨a', ha', ha1⟩, hoth⟩ := qryC_spec hq
  have hval : a.1 = (f (.chal q.1.1 q.1.2.1 q.1.2.2)).1 :=
    qryC_val hF (hpre₂.trans hpre) hq
  have hnoreg : ∀ d info, (d, info) ∈ st.digs → info.rr.sq ≠ q.1 := fun d info h he => by
    have := hI.sq_state h
    rw [he, ← hfrm _ _ hsqz] at this
    exact this hfresh
  have hl₂ : ∀ q' j, IsSqz q' → (q' ≠ q.1 ∨ j ≠ stateJ) →
      a.2.dlookup (coordQ q' j) = st.clog.dlookup (coordQ q' j) := fun q' j hq' hne' => by
    rw [hoth _ fun he => by
      obtain ⟨h₁, h₂⟩ := coordQ_inj he
      rcases hne' with h | h
      · exact h h₁
      · exact h h₂, hfrm _ _ hq']
  set rr : RoundRec := ⟨hist ++ [m], q.1.1 + 1, q.1, a.1, reqsOf (G.sched (hist ++ [m]))⟩ with hrr
  have hrrOf : rr = rrOf f G s₀ (hist ++ [m]) := by
    rw [hrr, rrOf, hval, hq1]
  refine ⟨_, inv_register (st₂ := { q.2 with clog := a.2 }) (rr := rr) (a := 0) hI hfa hF hpre
    hq₂ hq₃ (hpre₀.trans hpre₁) (fun q' j hq' hne' => hl₂ q' j hq' (.inl hne')) hgen
    (by rw [hrr]; simp)
    hrrOf ?_ ?_ ?_ (hI.front0 _ hnoreg) (fun d info h hs => absurd hs (hnoreg d info h)) ?_ ?_
    fun d info h ht hx => absurd hx (hnextX d info h ht)⟩
  · -- the chain of the new round
    intro q' hq'
    show a.2.dlookup _ ≠ none
    change q' ∈ stepQs f 0 s₀ (chunksOf (hist ++ [m])) at hq'
    rw [stepQs_snoc, List.mem_append] at hq'
    rcases hq' with hq' | hq'
    · exact dlookup_ne_none_mono (hpre₀.trans hpre₁) (hch q' hq')
    · rw [← hie] at hq'
      rcases mem_dropLast_or hlast hq' with hq' | rfl
      · exact dlookup_ne_none_mono hpre₁ (hdrop q' hq')
      · rw [ha']; simp
  · -- the transcript hash that starts the round
    refine ⟨hist, m, b, rest, rfl, hBS.base, hm, ?_⟩
    rw [← hxe, dlookup_snoc_self hfa.fresh]
    simp
  · -- nothing of the squeeze query but its state is asked
    intro j hj hne'
    exfalso
    have : st.clog.dlookup (coordQ q.1 j) ≠ none := by
      rw [← hl₂ q.1 j hsqz (.inr hj)]; exact hne'
    obtain ⟨d, info, h₁, h₂⟩ := hI.sqReg q.1 j hsqz this
    exact hnoreg d info h₁ h₂
  · -- the query does not start with its answer
    intro r hr
    rw [hxe] at hr
    change b ++ rest = y.toBytes ++ r at hr
    rcases hBS with ⟨-, rfl, -⟩ | ⟨d, info, h₁, -, -, rfl, -⟩
    · exact hfa.ne_z₀ ⟨x, y⟩ (List.mem_append_right _ (List.mem_singleton_self _))
        (prefix_init hinit hr.symm).symm
    · exact hI.ne_answer hfa (mem_of_lookup h₁) (toBytes_append_inj hr.symm).1.symm
  · intro hist₂ b₂ m₂ hx hb hm₂ hdg
    obtain ⟨rfl, rfl⟩ := hfirstX hist₂ b₂ m₂ hx hb hm₂ hdg
    exact ⟨hrrOf, rfl⟩

/-- **Every step of the simulator keeps the invariant**, when the extended byte-level log has no
bad entry and the field-level log `L`, which carries the final coordinate log, has none. -/
theorem Inv.step {σ : Digest → ℕ} {l : Log ByteAns} {st st' : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) (hinit : 32 ≤ G.initBytes.size)
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    {x : DomainSep.KeyedInput} {y : Digest} (hx : l.dlookup x = none)
    (hb : ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) (l ++ [(⟨x, y⟩ : Sigma ByteAns)]))
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)} {cl' clF : CLog fslots slots}
    (hco : CoordsOf (idealCoords fslots slots 64) L clF)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (h : Outcome (simStep DigestWords.digestWords sep G s₀ st x) st.clog (y, st') cl')
    (hpre : cl' <+: clF) :
    ∃ σ', Inv f sep G s₀ σ' (l ++ [(⟨x, y⟩ : Sigma ByteAns)]) st' := by
  have hfa := freshAns_of hx hb
  have hF := fAgree_of hco hf
  have hz : ∀ d info, (d, info) ∈ st.digs → d ≠ prefixDigest G.initBytes :=
    fun d info h => hI.ne_z₀ hfa h
  by_cases h3 : ∃ d info, (d, info) ∈ st.digs ∧ info.terminal = false ∧ x = tInput sep d.toBytes
  · obtain ⟨d₀, i₀, hm₀, ht₀, rfl⟩ := h3
    rw [hI.simStep_next hinit hz hm₀ ht₀] at h
    obtain ⟨hne₀, hrr₀, hch₀⟩ := hI.round d₀ i₀ hm₀
    obtain ⟨hp₁, hp₂⟩ := hI.pending d₀ i₀ hm₀ hx
    refine ⟨_, inv_register (st₂ := st) (rr := i₀.rr) (a := frontOf st i₀.rr.sq) hI hfa hF hpre
      rfl rfl (List.prefix_refl _) (fun _ _ _ _ => rfl) h hne₀ hrr₀ hch₀ ?_
      (hI.asked d₀ i₀ hm₀) rfl ?_ ?_ ?_ ?_⟩
    · obtain ⟨hist, m, b, rest, h₁, h₂, h₃, h₄⟩ := hI.start d₀ i₀ hm₀
      exact ⟨hist, m, b, rest, h₁, h₂, h₃, dlookup_snoc_ne_none h₄⟩
    · intro d info h hs
      refine ⟨hI.sameRound d info d₀ i₀ h hm₀ hs, ?_⟩
      by_cases hd : d = d₀
      · subst hd
        obtain rfl := info_unique hI.nodup h hm₀
        exact ⟨ht₀, by rw [dlookup_snoc_self hx]; simp⟩
      · obtain ⟨h₁, h₂⟩ := hp₂ d info h hs hd
        exact ⟨h₁, dlookup_snoc_ne_none h₂⟩
    · intro r hr
      change d₀.toBytes = y.toBytes ++ r at hr
      exact hI.ne_answer hfa hm₀ (toBytes_append_inj (ByteArray.append_empty.trans hr)).1
    · intro hist b m hxe hb' hm _
      exfalso
      have hxe' : d₀.toBytes ++ ByteArray.empty = b ++ obs3ListBytes m :=
        ByteArray.append_empty.trans (tInput_inj hxe)
      rcases hb' with ⟨-, rfl⟩ | ⟨d₂, i₂, h₂, -, rfl, rfl⟩
      · exact hz d₀ i₀ hm₀ (prefix_init hinit hxe').symm
      · obtain ⟨-, hbytes⟩ := toBytes_append_inj hxe'
        rw [← hbytes, hne _ (hI.round d₂ i₂ h₂).1] at hm
        cases hm
    · intro d info h _ hxe
      obtain rfl := DomainSep.digest_toBytes_injective (tInput_inj hxe)
      obtain rfl := info_unique hI.nodup h hm₀
      exact ⟨rfl, hp₁⟩
  · by_cases h2 : ∃ hist b m, x = tInput sep (b ++ obs3ListBytes m) ∧ Base G st hist b ∧
        G.parse hist (obs3ListBytes m) = some m ∧
        (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests
    · obtain ⟨hist, b, m, rfl, hb', hm, hdg⟩ := h2
      obtain ⟨i, s, hBS, heq⟩ := hI.simStep_first hinit hz hne hb' hm
      rw [heq] at h
      rcases roundStep_cases h with ⟨-, hc | ⟨q, l₁, habs, hst, hl₁⟩⟩ | hfr
      · omega
      · exact (hI.round_fresh hco hf hbad hinj hx hm hBS habs (hl₁.trans hpre) hst).elim
      · refine hI.roundStart hfa hinit hF hpre rfl hBS hm hfr ?_ ?_
        · intro hist₂ b₂ m₂ hxe hb₂ hm₂ _
          obtain ⟨h₁, h₂⟩ := hI.decomp hinit hz (tInput_inj hxe) hb' hb₂ hm hm₂
          exact ⟨h₁.symm, h₂.symm⟩
        · intro d info h ht hxe
          exact h3 ⟨d, info, h, ht, hxe⟩
    · rcases simStep_cases h with hp | ⟨hist, b, rest, m, i, s, rfl, hBS, hm, hfr⟩ |
          ⟨d, info, rfl, hl, ht, -⟩
      · exact ⟨σ, inv_plain hI hp h.prefix h2 h3⟩
      · refine hI.roundStart hfa hinit hF hpre rfl hBS hm hfr ?_ ?_
        · intro hist₂ b₂ m₂ hxe hb₂ hm₂ hdg
          exact absurd ⟨hist₂, b₂, m₂, hxe, hb₂, hm₂, hdg⟩ h2
        · intro d info h ht hxe
          exact h3 ⟨d, info, h, ht, hxe⟩
      · exact absurd ⟨d, info, mem_of_lookup hl, ht, rfl⟩ h3

omit [NeZero fslots] [NeZero slots] in
theorem inv_init : Inv f sep G s₀ (fun _ => 0) [] (St.init : St fslots slots) := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩ <;>
    intros <;> simp_all [St.init]

/-- **The states the simulator reaches satisfy the invariant**, for a final byte-level log
without a bad entry and a field-level log without a bad entry that carries the final coordinate
log. -/
theorem inv_of_reach (hinit : 32 ≤ G.initBytes.size)
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    {lF : Log ByteAns} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {clF : CLog fslots slots} (hco : CoordsOf (idealCoords fslots slots 64) L clF)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (hbF : ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) lF)
    {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    (hr : Reach DigestWords.digestWords sep G s₀ l st l') :
    l <+: lF → l' <+: clF → ∃ σ, Inv f sep G s₀ σ l st := by
  induction hr with
  | init => exact fun _ _ => ⟨_, inv_init⟩
  | @step l st l' x p l'' hr hx hp ih =>
    intro hl hl'
    obtain ⟨σ, hI⟩ := ih ((List.prefix_append _ _).trans hl) (hp.prefix.trans hl')
    rw [← hr.clog] at hp
    exact hI.step hinit hne hinj hx (hybridBad_mono hl hbF) hco hf hbad hp hl'

end Step

/-! ## The log-strict challenger reads the rounds of the simulator -/

section Walk

variable {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} {sep : DomainSep} {G : Grammar}
  {s₀ : Digest} {σ : Digest → ℕ} {l : Log ByteAns} {st : St fslots slots}

/-- Where the log-strict challenger stands in the round `rr` that starts from the input buffer
`B`, with `fr` requests supplied: before the first hash, or after `k` words of a registered
digest of the round. -/
def Pos (σ : Digest → ℕ) (st : St fslots slots) (rr : RoundRec) (B : ByteArray)
    (s : ChallengerState) (fr : ℕ) : Prop :=
  (s = absorbing B ∧ fr = 0) ∨
  ∃ d info k, (d, info) ∈ st.digs ∧ info.rr = rr ∧ 1 ≤ k ∧ k ≤ 4 ∧
    s = DigestWords.wordsState d k ∧ fr = advs rr.reqs (σ d) ((words d).take k)

theorem Pos.exhausted {rr : RoundRec} {B : ByteArray} {s : ChallengerState} {fr : ℕ}
    (h : Pos σ st rr B s fr) : s.exhausted = false := by
  rcases h with ⟨rfl, -⟩ | ⟨d, info, k, -, -, -, -, rfl, -⟩ <;> rfl

theorem reqRun_length (sep : DomainSep) (l : Log ByteAns) :
    ∀ (rs : List Req) (s : ChallengerState) {ws : List UInt64} {s' : ChallengerState},
      reqRun sep l s rs = some (ws, s') → ws.length = rs.length
  | [], _, _, _, h => by
    simp only [reqRun, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | r :: rs, s, ws, s', h => by
    unfold reqRun at h
    split at h
    · cases h
    · next w s₁ _ =>
      cases hr : reqRun sep l s₁ rs with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, List.length_cons, reqRun_length sep l rs s₁ hr]

variable (hI : Inv f sep G s₀ σ l st)
include hI

/-- A word read from a registered digest `d` of the round, freshly hashed, with `σ d` requests
supplied. -/
theorem read_first {rr : RoundRec} {B : ByteArray} {s : ChallengerState} {d : Digest}
    {info : DigInfo} (hdi : (d, info) ∈ st.digs) (hrr : info.rr = rr) (hs : s.output = [])
    (hd : hashL sep l s.input = some d) {w : UInt64} {s' : ChallengerState}
    (hw : sampleWordL sep l s = some (w, s')) :
    (∀ r, rr.reqs[σ d]? = some r → accepts r w = true →
      ReqMatches (f (.chal rr.sq.1 rr.sq.2.1 rr.sq.2.2)).2 r w) ∧
      Pos σ st rr B s' (adv rr.reqs (σ d) w) := by
  have he := sampleWordL_hash hs hd hw
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := (hI.wordsOK d info hdi).1
  rw [hrr] at hm
  have h0 : (words d)[0]'(by rw [length_words]; omega) = DigestWords.readWords d 0 :=
    words_get d 0 (by omega)
  refine ⟨fun r hr hacc => ?_, .inr ⟨d, info, 1, hdi, hrr, le_rfl, by omega, rfl, ?_⟩⟩
  · have := wsMatch_get hm 0 (by rw [length_words]; omega) r (by simpa [advs] using hr)
      (by rw [h0]; exact hacc)
    rwa [h0] at this
  · rw [List.take_add_one, List.take_zero, List.nil_append]
    rw [List.getElem?_eq_getElem (by rw [length_words]; omega), h0]
    rfl

/-- **One word read by the log-strict challenger in a round** matches the request it supplies,
and the challenger stays in the round. -/
theorem read_word {hist : List RawMsg} {b : ByteArray} {m : RawMsg} (hb : Base G st hist b)
    (hm : G.parse hist (obs3ListBytes m) = some m)
    (hdg : (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests)
    {s : ChallengerState} {fr : ℕ} {w : UInt64} {s' : ChallengerState}
    (hpos : Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s fr)
    (hfr : fr < (rrOf f G s₀ (hist ++ [m])).reqs.length)
    (hw : sampleWordL sep l s = some (w, s')) :
    (∀ r, (rrOf f G s₀ (hist ++ [m])).reqs[fr]? = some r → accepts r w = true →
      ReqMatches (f (.chal (rrOf f G s₀ (hist ++ [m])).sq.1 (rrOf f G s₀ (hist ++ [m])).sq.2.1
        (rrOf f G s₀ (hist ++ [m])).sq.2.2)).2 r w) ∧
      Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s'
        (adv (rrOf f G s₀ (hist ++ [m])).reqs fr w) := by
  rcases hpos with ⟨rfl, rfl⟩ | ⟨d, info, k, hdi, hrr, hk₁, hk₄, rfl, rfl⟩
  · obtain ⟨d, hd⟩ := hashL_of_sampleWordL (s := absorbing _) rfl hw
    obtain ⟨info, hdi, hrr, hσ⟩ := hI.first hist b m d hb hm hdg hd
    rw [← hσ]
    exact read_first hI hdi hrr rfl hd hw
  · have hm' := (hI.wordsOK d info hdi)
    rw [hrr] at hm'
    rcases Nat.lt_or_ge k 4 with hk | hk
    · have he := sampleWordL_words hk₁ hk hw
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hk' : k < (words d).length := by rw [length_words]; exact hk
      have hget := words_get d k hk
      refine ⟨fun r hr hacc => ?_, .inr ⟨d, info, k + 1, hdi, hrr, by omega, by omega, rfl, ?_⟩⟩
      · have := wsMatch_get hm'.1 k hk' r hr (by rw [hget]; exact hacc)
        rwa [hget] at this
      · rw [List.take_add_one, advs_append, List.getElem?_eq_getElem hk', hget]
        rfl
    · obtain rfl : k = 4 := by omega
      have hall : (words d).take 4 = words d :=
        List.take_of_length_le (by rw [length_words])
      rw [hall] at hfr ⊢
      have ht : info.terminal = false := by
        rw [hm'.2]
        simpa using hfr
      obtain ⟨d', hd'⟩ := hashL_of_sampleWordL (DigestWords.wordsState_four_output d) hw
      obtain ⟨info', hdi', hrr', hσ'⟩ := hI.next d info hdi ht d' hd'
      rw [hrr] at hσ' hrr'
      rw [← hσ']
      exact read_first hI hdi' hrr' (DigestWords.wordsState_four_output d) hd' hw

theorem read_base {hist : List RawMsg} {b : ByteArray} {m : RawMsg} (hb : Base G st hist b)
    (hm : G.parse hist (obs3ListBytes m) = some m)
    (hdg : (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests) {k : ℕ} {c : Fin 3} :
    ∀ (fuel : ℕ) {s : ChallengerState} {fr : ℕ} {g : Goldilocks} {s' : ChallengerState},
      Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s fr →
      (rrOf f G s₀ (hist ++ [m])).reqs[fr]? = some (.base k c) →
      sampleBaseWithL sep l fuel s = some (g, s') →
      ReqMatches (f (.chal (rrOf f G s₀ (hist ++ [m])).sq.1 (rrOf f G s₀ (hist ++ [m])).sq.2.1
        (rrOf f G s₀ (hist ++ [m])).sq.2.2)).2 (.base k c) g.val ∧
      Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s' (fr + 1)
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, s, fr, g, s', hpos, hr, h => by
    have hfr : fr < (rrOf f G s₀ (hist ++ [m])).reqs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hr
      cases hr
    unfold sampleBaseWithL at h
    rw [hpos.exhausted] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hw : sampleWordL sep l s with
    | none => rw [hw] at h; cases h
    | some p =>
      rw [hw] at h
      obtain ⟨w, s₁⟩ := p
      obtain ⟨hmatch, hpos₁⟩ := read_word hI hb hm hdg hpos hfr hw
      dsimp only at h
      cases hg : Goldilocks.ofCanonical? w with
      | some g₀ =>
        rw [hg] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hgw : g₀.val = w := Goldilocks.ofCanonical?_eq_some_iff.mp hg
        have hacc : accepts (.base k c) w = true := by
          simp only [accepts, decide_eq_true_eq]
          rw [← hgw]
          exact g₀.canonical
        have hadv : adv (rrOf f G s₀ (hist ++ [m])).reqs fr w = fr + 1 := by
          simp [adv, hr, hacc]
        rw [hadv] at hpos₁
        exact ⟨hgw ▸ hmatch _ hr hacc, hpos₁⟩
      | none =>
        rw [hg] at h
        have hacc : accepts (.base k c) w = false := by
          unfold Goldilocks.ofCanonical? at hg
          split at hg
          · cases hg
          · next hlt => simp only [accepts, decide_eq_false_iff_not]; exact hlt
        have hadv : adv (rrOf f G s₀ (hist ++ [m])).reqs fr w = fr := by
          simp [adv, hr, hacc]
        rw [hadv] at hpos₁
        exact read_base hb hm hdg fuel hpos₁ hr h

/-- **The words the log-strict challenger samples for the requests of a round** match them, and
the challenger stays in the round. -/
theorem read_reqs {hist : List RawMsg} {b : ByteArray} {m : RawMsg} (hb : Base G st hist b)
    (hm : G.parse hist (obs3ListBytes m) = some m)
    (hdg : (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests) :
    ∀ (j fr : ℕ) {s : ChallengerState} {ws : List UInt64} {s' : ChallengerState},
      Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s fr →
      reqRun sep l s (((rrOf f G s₀ (hist ++ [m])).reqs.drop fr).take j) = some (ws, s') →
      (∀ (i : ℕ) (hi : i < ws.length) (r : Req),
        (rrOf f G s₀ (hist ++ [m])).reqs[fr + i]? = some r →
        ReqMatches (f (.chal (rrOf f G s₀ (hist ++ [m])).sq.1 (rrOf f G s₀ (hist ++ [m])).sq.2.1
          (rrOf f G s₀ (hist ++ [m])).sq.2.2)).2 r ws[i]) ∧
      Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s' (fr + ws.length)
  | 0, fr, s, ws, s', hpos, h => by
    simp only [List.take_zero, reqRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), hpos⟩
  | j + 1, fr, s, ws, s', hpos, h => by
    by_cases hfr : fr < (rrOf f G s₀ (hist ++ [m])).reqs.length
    · rw [List.drop_eq_getElem_cons hfr, List.take_succ_cons] at h
      set r₀ := (rrOf f G s₀ (hist ++ [m])).reqs[fr] with hr₀
      have hr : (rrOf f G s₀ (hist ++ [m])).reqs[fr]? = some r₀ := List.getElem?_eq_getElem hfr
      unfold reqRun at h
      split at h
      · cases h
      · next w s₁ hstep =>
        have hstep' : ReqMatches (f (.chal (rrOf f G s₀ (hist ++ [m])).sq.1
            (rrOf f G s₀ (hist ++ [m])).sq.2.1 (rrOf f G s₀ (hist ++ [m])).sq.2.2)).2 r₀ w ∧
            Pos σ st (rrOf f G s₀ (hist ++ [m])) (b ++ obs3ListBytes m) s₁ (fr + 1) := by
          revert hr hstep
          cases r₀ with
          | base k c =>
            intro hr hstep
            simp only [reqStep, Option.map_eq_some_iff, Prod.mk.injEq] at hstep
            obtain ⟨⟨g, s₂⟩, hg, rfl, rfl⟩ := hstep
            exact read_base hI hb hm hdg _ hpos hr hg
          | bits t =>
            intro hr hstep
            simp only [reqStep] at hstep
            obtain ⟨hmatch, hpos₁⟩ := read_word hI hb hm hdg hpos hfr hstep
            have hadv : adv (rrOf f G s₀ (hist ++ [m])).reqs fr w = fr + 1 := by
              unfold adv; rw [hr]; rfl
            rw [hadv] at hpos₁
            exact ⟨hmatch _ hr rfl, hpos₁⟩
        cases hrest : reqRun sep l s₁ (((rrOf f G s₀ (hist ++ [m])).reqs.drop (fr + 1)).take j) with
        | none => rw [hrest] at h; cases h
        | some p =>
          rw [hrest] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨ih₁, ih₂⟩ := read_reqs hb hm hdg j (fr + 1) hstep'.2 hrest
          refine ⟨fun i hi r hri => ?_, ?_⟩
          · cases i with
            | zero =>
              rw [Nat.add_zero, hr, Option.some.injEq] at hri
              subst hri
              exact hstep'.1
            | succ i =>
              exact ih₁ i (by simpa using hi) r (by rw [← hri]; congr 1; omega)
          · rw [List.length_cons]
            rw [show fr + (p.1.length + 1) = fr + 1 + p.1.length by omega]
            exact ih₂
    · rw [List.drop_eq_nil_of_le (by omega), List.take_nil] at h
      simp only [reqRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), hpos⟩

omit hI in
theorem parseOK_prefix {hs hs' : List RawMsg} (h : ParseOK G (hs ++ hs')) : ParseOK G hs := by
  intro j hj
  obtain ⟨h₁, h₂, h₃⟩ := h j (by rw [List.length_append]; omega)
  have e₁ : (hs ++ hs')[j]'(by rw [List.length_append]; omega) = hs[j] :=
    List.getElem_append_left hj
  have e₂ : (hs ++ hs').take j = hs.take j := List.take_append_of_le_length (by omega)
  have e₃ : (hs ++ hs').take (j + 1) = hs.take (j + 1) := List.take_append_of_le_length (by omega)
  rw [e₁, e₂] at h₁
  rw [e₁] at h₂
  rw [e₃] at h₃
  exact ⟨h₁, h₂, h₃⟩

omit hI in
theorem parseOK_at {pre ms : List RawMsg} {m : RawMsg} (h : ParseOK G (pre ++ m :: ms)) :
    G.parse pre (obs3ListBytes m) = some m ∧
      (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ G.maxDigests ∧ G.sched (pre ++ [m]) ≠ [] := by
  obtain ⟨h₁, h₂, h₃⟩ := h pre.length (by simp)
  have e₁ : (pre ++ m :: ms)[pre.length]'(by simp) = m := by simp
  have e₂ : (pre ++ m :: ms).take pre.length = pre := List.take_left' rfl
  have e₃ : (pre ++ m :: ms).take (pre.length + 1) = pre ++ [m] := by simp [List.take_append]
  rw [e₁, e₂] at h₁
  rw [e₁] at h₂
  rw [e₃] at h₃
  exact ⟨h₁, h₂, h₃⟩

/-- **The input buffer after the rounds of the log** is the bytes before the first hash, or the
terminal digest of the last round. -/
theorem base_of_baseAfter :
    ∀ (ms pre : List RawMsg) (b b' : ByteArray), Base G st pre b → ParseOK G (pre ++ ms) →
      baseAfter sep l G b pre ms = some b' → Base G st (pre ++ ms) b'
  | [], pre, b, b', hb, _, h => by
    simp only [baseAfter, Option.some.injEq] at h
    subst h
    simpa using hb
  | m :: ms, pre, b, b', hb, hp, h => by
    obtain ⟨hm, hdg, hsch⟩ := parseOK_at hp
    unfold baseAfter at h
    split at h
    · cases h
    · next ws s hrun =>
      have hlen := reqRun_length sep l _ _ hrun
      obtain ⟨-, hpos⟩ := read_reqs hI hb hm hdg (rrOf f G s₀ (pre ++ [m])).reqs.length 0
        (.inl ⟨rfl, rfl⟩) (by simpa [roundReqs, rrOf] using hrun)
      have hne' : (rrOf f G s₀ (pre ++ [m])).reqs ≠ [] := reqsOf_ne_nil hsch
      rw [hlen, Nat.zero_add] at hpos
      rcases hpos with ⟨-, h0⟩ | ⟨d, info, k, hdi, hrr', -, -, rfl, hfr⟩
      · exact absurd (List.eq_nil_of_length_eq_zero h0) hne'
      · have ht : info.terminal = true := by
          rw [(hI.wordsOK d info hdi).2, hrr', decide_eq_true_eq]
          exact (le_of_eq hfr).trans (advs_le_advs_take _ _ _ _)
        have hB' : Base G st (pre ++ [m]) (DigestWords.wordsState d k).input :=
          .inr ⟨d, info, hdi, ht, by rw [hrr']; rfl, rfl⟩
        have := base_of_baseAfter ms (pre ++ [m]) _ b' hB'
          (by rwa [List.append_assoc, List.singleton_append]) h
        rwa [List.append_assoc, List.singleton_append] at this

end Walk

/-- **The rounds of a log the simulator reaches carry the challenges of the field-level oracle**,
when neither log has a bad entry.

Besides the bytes before the first hash holding a digest (`hinit`), the grammar must read every
message from one byte string only (`hinj`), and no round after the first may be empty
(`hne`): a second byte string parsing to the message of a round, or the rehash of the last
digest of a round read as an empty next round, would let the simulator answer a transcript hash
of the round with a digest of another round, or with a fresh spare digest. -/
theorem couplingFacts_of_reach {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
    (sep : DomainSep) (G : Grammar) (s₀ : Digest) (hinit : 32 ≤ G.initBytes.size)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hr : Reach DigestWords.digestWords sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) l)
    (hb' : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    CouplingFacts sep l G s₀ f := by
  obtain ⟨σ, hI⟩ := inv_of_reach (f := f) hinit hne hinj hco hf hb' hb hr
    (List.prefix_refl _) (List.prefix_refl _)
  intro hist m b hbase hpok n ws s' hrun i r w hri hwi
  have hB : Base G st hist b :=
    base_of_baseAfter hI hist [] G.initBytes b (.inl ⟨rfl, rfl⟩)
      (parseOK_prefix (hs' := [m]) hpok) hbase
  obtain ⟨hm, hdg, -⟩ := parseOK_at (ms := []) hpok
  obtain ⟨hmatch, -⟩ := read_reqs hI hB hm hdg n 0 (.inl ⟨rfl, rfl⟩)
    (by simpa [roundReqs, rrOf] using hrun)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwi
  rw [idealAnswer_eq]
  exact hmatch i hi r (by simpa [roundReqs, rrOf] using hri)

end Cryptix.CertiFRI.P3.SimCoupling
