import CryptixProofs.CertiFRI.P3.PinnedWalk
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamily

/-!
# The grammar of the pinned verifier for a family of fixed-trace commitments

The systems `sys.withFixedCommit d` differ only in the commitment `d` to their fixed traces, which
the verifier absorbs in its first message, right after the sizes of the system
(`fixedKeyOf`, `Exec/Stark/FixedFamily.lean`). `pinnedGrammarFam P key sys` is one grammar for all
of them: round `0` admits the first message of a batch under any commitment, and every later
round is read as `pinnedGrammar P key (sys.withFixedCommit d)` reads it, for the commitment `d`
that the first round carries.

## Main results

* `couplingFacts_of_agrees`: the coupling facts of a grammar `G` give those of a grammar `G'` on
  whose parsed histories `G` parses the same messages and schedules the same samples, from the
  same input buffer (`Agrees`).
* `pinnedGrammarFam_agrees`: the family grammar agrees with
  `pinnedGrammar P key' (sys.withFixedCommit d)` for every `d`; at round `0` this is
  `valid0_unique`: first messages of batches under any two commitments with the same bytes are
  equal, the bytes of the commitment being read at a fixed position.
* `pinnedGrammarFam_walk`: the walk statement (`PinnedSim.Walk`) for the family grammar and every
  member `sys.withFixedCommit d`, from `pinned_walk`.
* `pinnedGrammarFam_props`: the three properties the coupling reads (`PinnedSim.coupling_of`).
-/

namespace Cryptix.CertiFRI.P3.PinnedWalkFamily

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk

/-! ## Transfer of the coupling facts -/

section Agrees

/-- `G` *agrees with* `G'`: the same input buffer, and on every history that `G'` parses, `G`
parses it too and schedules the same samples for every non-empty prefix. -/
def Agrees (G G' : Grammar) : Prop :=
  G.initBytes = G'.initBytes ∧ ∀ hs, ParseOK G' hs → ParseOK G hs ∧
    ∀ k, 0 < k → k ≤ hs.length → G.sched (hs.take k) = G'.sched (hs.take k)

variable (sep : DomainSep) (l : Log ByteAns) {G G' : Grammar}

theorem Agrees.sched_snoc (hA : Agrees G G') {pre ms : List RawMsg} {m : RawMsg}
    (hp : ParseOK G' (pre ++ m :: ms)) : G.sched (pre ++ [m]) = G'.sched (pre ++ [m]) := by
  have h := (hA.2 _ hp).2 (pre.length + 1) (Nat.succ_pos _)
    (by simp only [List.length_append, List.length_cons]; omega)
  rwa [show (pre ++ m :: ms).take (pre.length + 1) = pre ++ [m] by
    rw [List.take_length_add_append]; rfl] at h

theorem baseAfter_agrees (hA : Agrees G G') :
    ∀ (ms pre : List RawMsg) (b : ByteArray), ParseOK G' (pre ++ ms) →
      baseAfter sep l G b pre ms = baseAfter sep l G' b pre ms
  | [], _, _, _ => rfl
  | m :: ms, pre, b, hp => by
    rw [baseAfter, baseAfter, roundReqs, roundReqs, hA.sched_snoc hp]
    cases reqRun sep l (absorbing (b ++ obs3ListBytes m)) (reqsOf (G'.sched (pre ++ [m]))) with
    | none => rfl
    | some p =>
      obtain ⟨w, s⟩ := p
      exact baseAfter_agrees hA ms (pre ++ [m]) s.input (by rw [List.append_assoc]; exact hp)

theorem byteBase_agrees (hA : Agrees G G') {hist : List RawMsg} (hp : ParseOK G' hist) :
    byteBase sep l G hist = byteBase sep l G' hist := by
  unfold byteBase
  rw [hA.1]
  exact baseAfter_agrees sep l hA hist [] _ (by rw [List.nil_append]; exact hp)

/-- **The coupling facts of `G` are those of every grammar `G'` it agrees with.** -/
theorem couplingFacts_of_agrees {fslots slots : ℕ} (hA : Agrees G G') {s₀ : Digest}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} (hc : CouplingFacts sep l G s₀ f) :
    CouplingFacts sep l G' s₀ f := by
  intro hist m b hb hp n ws s' hrun i r w hr hw
  have hp0 : ParseOK G' hist := by
    have h := ParseOK.take hp hist.length
    rwa [List.take_left' rfl] at h
  have hreq : roundReqs G hist m = roundReqs G' hist m := by
    unfold roundReqs
    rw [hA.sched_snoc (ms := []) hp]
  rw [← hreq] at hrun hr
  exact hc hist m b (by rw [byteBase_agrees sep l hA hp0]; exact hb) (hA.2 _ hp).1 n ws s' hrun
    i r w hr hw

end Agrees

/-! ## The family grammar -/

section Family

variable (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest)

/-- The commitment the first round of a history carries, or the default digest. -/
def commitOf (hist : List RawMsg) : Digest :=
  (fixedKeyOf (EF := GoldilocksExt3) sys (hist.getD 0 [])).getD default

/-- The member of the family a history names. -/
def sysOf (hist : List RawMsg) : System Goldilocks Digest :=
  sys.withFixedCommit (commitOf sys hist)

/-- The first messages the family grammar admits: those of some member. -/
def Valid0 (m : RawMsg) : Prop :=
  ∃ d, Valid P (sys.withFixedCommit d) [] m

open Classical in
/-- **The grammar of the binary pinned verifier for the family `sys.withFixedCommit d`**: round
`0` is the first message of a batch of any member; the later rounds are read by the grammar of
the member whose commitment the first round carries. -/
noncomputable def pinnedGrammarFam : Grammar where
  initBytes := (v6BatchInit key).input
  parse hist bytes :=
    if hist = [] then
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
      else none
    else (pinnedGrammar P key (sysOf sys hist)).parse hist bytes
  sched L := (pinnedGrammar P key (sysOf sys L)).sched L
  maxDigests := P.bounds.shards + 1

variable {P sys}

theorem commitOf_of_head {hist : List RawMsg} {d : Digest} {pre : BatchPreamble Goldilocks Digest}
    (h : hist.getD 0 [] = batchFirstMessage (sys.withFixedCommit d) pre) :
    commitOf sys hist = d := by
  unfold commitOf
  rw [h, fixedKeyOf_batchFirstMessage]
  rfl

theorem pinnedGrammarFam_parse_cons (hist : List RawMsg) (hne : hist ≠ []) (b : ByteArray) :
    (pinnedGrammarFam P key sys).parse hist b =
      (pinnedGrammar P key (sysOf sys hist)).parse hist b := by
  show (if hist = [] then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem pinnedGrammarFam_sched (L : List RawMsg) :
    (pinnedGrammarFam P key sys).sched L = (pinnedGrammar P key (sysOf sys L)).sched L :=
  rfl

open Classical in
theorem pinnedGrammarFam_parse_nil_eq (b : ByteArray) :
    (pinnedGrammarFam P key sys).parse [] b =
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then some (Classical.choose h)
      else none := by
  show (if ([] : List RawMsg) = [] then (if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then
    some (Classical.choose h) else none) else (pinnedGrammar P key (sysOf sys [])).parse [] b) = _
  simp only [↓reduceIte]

theorem pinnedGrammarFam_parse_nil_spec {b : ByteArray} {m : RawMsg}
    (h : (pinnedGrammarFam P key sys).parse [] b = some m) :
    Valid0 P sys m ∧ obs3ListBytes m = b := by
  rw [pinnedGrammarFam_parse_nil_eq] at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem valid_nil_iff {sys' : System Goldilocks Digest} {m : RawMsg} :
    Valid P sys' [] m ↔
      ∃ pre, PreOk sys' P.bounds.toBounds pre ∧ m = batchFirstMessage sys' pre := by
  unfold Valid
  simp only [List.length_nil, ↓reduceIte]

/-- **First messages of batches under any two commitments with the same bytes are equal**, within
the size bounds: the bytes of the commitment sit right after the bytes of the sizes of the
system, which do not depend on it. -/
theorem valid0_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m m' : RawMsg} (h : Valid0 P sys m) (h' : Valid0 P sys m')
    (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  obtain ⟨d, hv⟩ := h
  obtain ⟨d', hv'⟩ := h'
  obtain ⟨pre, hpre, rfl⟩ := valid_nil_iff.mp hv
  obtain ⟨pre', hpre', rfl⟩ := valid_nil_iff.mp hv'
  have e' : obs3ListBytes (batchFirstMessage (EF := GoldilocksExt3) (sys.withFixedCommit d) pre :
      RawMsg) ++ ByteArray.empty =
      obs3ListBytes (batchFirstMessage (EF := GoldilocksExt3) (sys.withFixedCommit d') pre' :
        RawMsg) ++ ByteArray.empty := by
    rw [e]
  rw [batchFirstMessage_eq, batchFirstMessage_eq, shapeMessage_withFixedCommit,
    shapeMessage_withFixedCommit] at e'
  simp only [List.append_assoc] at e'
  obtain ⟨-, e'⟩ := bytes_append_inj rfl e'
  simp only [fixedMessage, System.withFixedCommit, List.singleton_append] at e'
  obtain ⟨hd, -⟩ := bytes_cons_inj e' rfl
  obtain rfl : d = d' := Observation.digest.inj hd
  have hN' : BoundsLE (sys.withFixedCommit d) P.bounds.toBounds N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  rw [batchFirstMessage_bytes_injective hNp hN' hpre hpre' e]

theorem pinnedGrammarFam_parse_nil {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {m : RawMsg} (h : Valid0 P sys m) :
    (pinnedGrammarFam P key sys).parse [] (obs3ListBytes m) = some m := by
  rw [pinnedGrammarFam_parse_nil_eq]
  split
  · next hex =>
    exact congrArg some (valid0_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

/-- **The family grammar agrees with the grammar of every member** whose initial buffer is that
of the family. -/
theorem pinnedGrammarFam_agrees {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input) (d : Digest) :
    Agrees (pinnedGrammarFam P key sys) (pinnedGrammar P key' (sys.withFixedCommit d)) := by
  refine ⟨hkey.symm, fun hs hp => ?_⟩
  cases hs with
  | nil =>
    refine ⟨fun j hj => absurd hj (by simp), fun k hk hk' => ?_⟩
    simp only [List.length_nil] at hk'
    omega
  | cons m0 rest =>
    obtain ⟨h0, -, -⟩ := hp 0 (by simp)
    simp only [List.take_zero, List.getElem_cons_zero] at h0
    obtain ⟨hv, -⟩ := pinnedGrammar_parse_spec key' h0
    obtain ⟨pre, hpre, hm0⟩ := valid_nil_iff.mp hv
    have hsys : ∀ k, 0 < k → sysOf sys ((m0 :: rest).take k) = sys.withFixedCommit d := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      unfold sysOf
      rw [commitOf_of_head (pre := pre) (by rw [List.take_succ_cons]; exact hm0)]
    have hsch : ∀ k, 0 < k → (pinnedGrammarFam P key sys).sched ((m0 :: rest).take k) =
        (pinnedGrammar P key' (sys.withFixedCommit d)).sched ((m0 :: rest).take k) := by
      intro k hk
      rw [pinnedGrammarFam_sched, hsys k hk]
      rfl
    refine ⟨fun j hj => ?_, fun k hk _ => hsch k hk⟩
    obtain ⟨h₁, h₂, h₃⟩ := hp j hj
    refine ⟨?_, h₂, by rw [hsch (j + 1) (Nat.succ_pos j)]; exact h₃⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [List.take_zero, List.getElem_cons_zero]
      exact pinnedGrammarFam_parse_nil key hN hNp ⟨d, hv⟩
    · have hne : (m0 :: rest).take j ≠ [] := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons]
        exact List.cons_ne_nil _ _
      rw [pinnedGrammarFam_parse_cons key _ hne, hsys j hj0]
      exact h₁

/-- `pinnedGrammarFam_walk`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedGrammarFam_walkWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) :
    PinnedSim.WalkWith qlog P key' (sys.withFixedCommit d)
    (pinnedGrammarFam P key sys) s₀ fslots slots := by
  obtain ⟨-, -, -, -, -, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  intro l f hc pb hpre H₁ H₂ hstrict
  exact pinned_walkWith (qlog := qlog) (sys := sys.withFixedCommit d) hadm hpinOk hmainOk hfslots hslots s₀
    (couplingFacts_of_agrees .v6Batch l (pinnedGrammarFam_agrees key hN hNp hkey d) hc)
    pb hpre H₁ H₂ hstrict

/-- **The walk for the family grammar and every member of the family.** -/
theorem pinnedGrammarFam_walk {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) :
    PinnedSim.Walk P key' (sys.withFixedCommit d) (pinnedGrammarFam P key sys) s₀ fslots slots :=
  pinnedGrammarFam_walkWith (qlog := Stark.quotientLog) (hkey := hkey) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)
    (d := d)

variable (P sys)

/-- The properties of the family grammar that the coupling of the transcript simulator reads. -/
theorem pinnedGrammarFam_props :
    32 ≤ (pinnedGrammarFam P key sys).initBytes.size ∧
      (∀ hist b b' m, (pinnedGrammarFam P key sys).parse hist b = some m →
        (pinnedGrammarFam P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (pinnedGrammarFam P key sys).parse hist ByteArray.empty = none := by
  refine ⟨pinnedGrammar_initBytes_size P key sys, fun hist b b' m h h' => ?_, fun hist hne => ?_⟩
  · by_cases hnil : hist = []
    · subst hnil
      exact (pinnedGrammarFam_parse_nil_spec key h).2.symm.trans
        (pinnedGrammarFam_parse_nil_spec key h').2
    · rw [pinnedGrammarFam_parse_cons key _ hnil] at h h'
      exact pinnedGrammar_parse_inj key hist b b' m h h'
  · rw [pinnedGrammarFam_parse_cons key _ hne]
    exact pinnedGrammar_parse_empty key hist hne

theorem pinnedGrammarFam_maxDigests :
    (pinnedGrammarFam P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

end Family

end Cryptix.CertiFRI.P3.PinnedWalkFamily
