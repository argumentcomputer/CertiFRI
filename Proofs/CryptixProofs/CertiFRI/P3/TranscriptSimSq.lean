import CryptixProofs.CertiFRI.P3.TranscriptSim
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedSq

/-!
# The squeeze queries of the transcript simulator

The transcript simulator of `P3/TranscriptSim.lean` answers a fresh byte-level query with at most
`G.maxDigests + 10` coordinate queries (`queryBound_simStep`): the sponge steps of a message with
up to `G.maxDigests` digests cost one coordinate query each. Those steps are absorb steps, so they
are not coordinates of squeeze queries (`SqCoord`). This file proves that every fresh byte-level
query costs at most five coordinate queries of squeeze queries, whatever the grammar
(`queryBoundOn_simStep`).

## The count

* the sponge steps of a message but the last (`absorbSteps`): absorb steps
  (`not_isSqueeze_dropLast_tagSpongeChunks`), none;
* the next state of the squeeze query of a new round (`roundStep`): one;
* a digest (`genDigest`): four words, each a spare 64-bit word (a coordinate of a spare query
  `.chal n default (.absorb [])`) and at most one coordinate of the squeeze query of the round
  (`wordStep`): four;
* a Merkle hash (`merkleDigest`): a Merkle query or a spare coordinate, none;
* a junk digest (`junkDigest`): a spare coordinate, none.

A new round costs at most `1 + 4 = 5`, the next digest of a round at most `4`.

## Main results

* `queryBoundOn_simStep`: at most `5` coordinate queries of squeeze queries per byte-level query.
* `queryBoundOn_simulator_step`: the same for the step of `simulator`.
-/

namespace Cryptix.CertiFRI.P3.TranscriptSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Encoding
open ByteOracle IdealCoords

variable {fslots slots : ℕ}

/-- A coordinate of a squeeze query of the field-level oracle. -/
def SqCoord (p : Σ x : IdealQ, Fin (idealN fslots slots x)) : Prop :=
  IsSqueezeQ p.1

/-- A count of the coordinate queries of squeeze queries, as a predicate that case splits do not
unfold. -/
@[irreducible] def QBS {β : Type} (c : OracleComp (CA fslots slots) β) (n : ℕ) : Prop :=
  c.QueryBoundOn SqCoord n

theorem qbs_iff {β : Type} {c : OracleComp (CA fslots slots) β} {n : ℕ} :
    QBS c n ↔ c.QueryBoundOn SqCoord n := by
  unfold QBS
  rfl

theorem queryBoundOn_qryC (cl : CLog fslots slots) (q : Sq) (j : ChalIdx fslots slots) :
    (qryC cl q j).QueryBoundOn SqCoord 1 :=
  (queryBound_qryC cl q j).queryBoundOn

/-- A coordinate of a query that does not squeeze is not counted. -/
theorem queryBoundOn_qryC_of_not (cl : CLog fslots slots) {q : Sq} (hq : ¬ q.2.2.IsSqueeze)
    (j : ChalIdx fslots slots) : (qryC cl q j).QueryBoundOn SqCoord 0 := by
  unfold qryC
  rw [query_bind]
  exact queryBoundOn_queryBind_of_not (P := SqCoord) (x := coordQ q j) hq fun _ => trivial

theorem not_isSqueeze_spareSq (n : ℕ) : ¬ (spareSq n).2.2.IsSqueeze := id

theorem queryBoundOn_spareC (cl : CLog fslots slots) (j : ChalIdx fslots slots) :
    (spareC cl j).QueryBoundOn SqCoord 0 :=
  queryBoundOn_qryC_of_not cl (not_isSqueeze_spareSq _) j

theorem queryBoundOn_junk (st : St fslots slots) : (junkDigest st).QueryBoundOn SqCoord 0 :=
  (queryBoundOn_spareC _ _).bind fun _ => queryBoundOn_pure _ 0

theorem queryBoundOn_merkle (q : HashQuery Fp3Model Digest) (st : St fslots slots) :
    (merkleDigest q st).QueryBoundOn SqCoord 0 := by
  unfold merkleDigest
  split_ifs
  · rw [query_bind]
    exact queryBoundOn_queryBind_of_not (P := SqCoord) (x := otherQ q) id fun _ => trivial
  · exact queryBoundOn_junk st

variable [NeZero fslots] [NeZero slots]

omit [NeZero fslots] in
theorem queryBoundOn_spareWord (cl : CLog fslots slots) :
    (spareWord cl).QueryBoundOn SqCoord 0 := by
  unfold spareWord qryB
  exact (queryBoundOn_qryC_of_not cl (not_isSqueeze_spareSq _) _).bind fun _ =>
    queryBoundOn_pure _ 0

omit [NeZero slots] in
theorem queryBoundOn_fieldCoord (cl : CLog fslots slots) (q : Sq) (k : ℕ) (c : Fin 3) :
    (fieldCoord cl q k c).QueryBoundOn SqCoord 1 :=
  (queryBound_fieldCoord cl q k c).queryBoundOn

omit [NeZero fslots] in
theorem queryBoundOn_bitsCoord (cl : CLog fslots slots) (q : Sq) (t : ℕ) :
    (bitsCoord cl q t).QueryBoundOn SqCoord 1 :=
  (queryBound_bitsCoord cl q t).queryBoundOn

/-- **A word of a digest costs at most one coordinate of a squeeze query**: the spare word it
starts from is a coordinate of a spare query. -/
theorem queryBoundOn_wordStep (rr : RoundRec) (st : St fslots slots) :
    (wordStep rr st).QueryBoundOn SqCoord 1 := by
  unfold wordStep
  split
  · refine ((queryBoundOn_spareWord _).bind (m := 1) fun p => ?_).mono (by norm_num)
    split_ifs
    · exact ((queryBoundOn_fieldCoord _ _ _ _).bind fun _ => queryBoundOn_pure _ 0).mono
        (by norm_num)
    · exact queryBoundOn_pure _ _
  · exact ((queryBoundOn_bitsCoord _ _ _).bind fun _ => queryBoundOn_pure _ 0).mono (by norm_num)
  · exact ((queryBoundOn_spareWord _).bind fun _ => queryBoundOn_pure _ 0).mono (by norm_num)

theorem queryBoundOn_genWords (rr : RoundRec) :
    ∀ (n : ℕ) (st : St fslots slots), (genWords rr n st).QueryBoundOn SqCoord n
  | 0, _ => trivial
  | n + 1, st => ((queryBoundOn_wordStep rr st).bind fun p =>
      (queryBoundOn_genWords rr n p.2).bind fun _ => queryBoundOn_pure _ 0).mono (by omega)

variable (W : Digest ≃ (Fin 4 → UInt64))

/-- **A digest costs at most four coordinates of squeeze queries.** -/
theorem queryBoundOn_genDigest (rr : RoundRec) (st : St fslots slots) :
    (genDigest W rr st).QueryBoundOn SqCoord 4 :=
  ((queryBoundOn_genWords rr 4 st).bind fun _ => queryBoundOn_pure _ 0).mono (by norm_num)

omit [NeZero fslots] [NeZero slots] in
/-- **Every sponge step of a message but the last is an absorb step.** -/
theorem not_isSqueeze_dropLast_tagSpongeChunks :
    ∀ (cs : List RawMsg), ∀ c ∈ (tagSpongeChunks cs).dropLast, ¬ SpongeStarkMsg.IsSqueeze c
  | [] => by simp [tagSpongeChunks]
  | [_] => by simp [tagSpongeChunks]
  | c :: c' :: rest => by
    intro d hd
    obtain ⟨a, t, heq⟩ : ∃ a t, tagSpongeChunks (c' :: rest) = a :: t := by
      cases rest <;> exact ⟨_, _, rfl⟩
    rw [tagSpongeChunks, heq, List.dropLast_cons_cons] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact id
    · exact not_isSqueeze_dropLast_tagSpongeChunks (c' :: rest) d (by rw [heq]; exact hd)

omit [NeZero fslots] [NeZero slots] in
/-- **The absorb steps of a message cost no coordinate of a squeeze query.** -/
theorem queryBoundOn_absorbSteps :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg) (st : St fslots slots),
      (∀ c ∈ cs.dropLast, ¬ SpongeStarkMsg.IsSqueeze c) →
      (absorbSteps i s cs st).QueryBoundOn SqCoord 0
  | _, _, [], _, _ => trivial
  | _, _, [_], _, _ => trivial
  | i, s, c :: c' :: r, st, h =>
    (queryBoundOn_qryC_of_not _ (q := (i, s, c))
      (h c (by rw [List.dropLast_cons_cons]; exact List.mem_cons_self)) stateJ).bind (m := 0)
      fun p => queryBoundOn_absorbSteps (i + 1) p.1 (c' :: r) _ fun d hd =>
        h d (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hd)

/-- **A new round costs at most five coordinates of squeeze queries**: the next state of its
squeeze query, and a digest. -/
theorem queryBoundOn_roundStep (G : Grammar) (hist : List RawMsg) (i : ℕ) (s : Digest)
    (m : RawMsg) (st : St fslots slots) :
    (roundStep W G hist i s m st).QueryBoundOn SqCoord 5 := by
  unfold roundStep
  split_ifs
  · refine ((queryBoundOn_absorbSteps i s _ st
      (not_isSqueeze_dropLast_tagSpongeChunks (splitRawByDigest m))).bind (m := 5)
      fun p => ?_).mono (by norm_num)
    split_ifs
    · exact ((queryBoundOn_qryC _ _ _).bind fun r => queryBoundOn_genDigest W _ _).mono
        (by norm_num)
    · exact (queryBoundOn_junk _).mono (by norm_num)
  · exact (queryBoundOn_junk _).mono (by norm_num)

theorem queryBoundOn_transcriptStep (G : Grammar) (s₀ : Digest) (P : ByteArray)
    (st : St fslots slots) : (transcriptStep W G s₀ P st).QueryBoundOn SqCoord 5 := by
  refine qbs_iff.mp ?_
  unfold transcriptStep
  split
  · split
    · exact qbs_iff.mpr (queryBoundOn_roundStep W G _ _ _ _ st)
    · exact qbs_iff.mpr ((queryBoundOn_junk st).mono (by omega))
  · split
    · split
      · exact qbs_iff.mpr ((queryBoundOn_junk st).mono (by omega))
      · split
        · split
          · exact qbs_iff.mpr ((queryBoundOn_junk st).mono (by omega))
          · exact qbs_iff.mpr ((queryBoundOn_genDigest W _ st).mono (by omega))
        · split
          · split
            · exact qbs_iff.mpr (queryBoundOn_roundStep W G _ _ _ _ st)
            · exact qbs_iff.mpr ((queryBoundOn_junk st).mono (by omega))
          · exact qbs_iff.mpr ((queryBoundOn_junk st).mono (by omega))
    · exact qbs_iff.mpr ((queryBoundOn_junk st).mono (by omega))

/-- **The simulator makes at most five coordinate queries of squeeze queries per byte-level
query**, whatever the grammar. -/
theorem queryBoundOn_simStep (sep : DomainSep) (G : Grammar) (s₀ : Digest)
    (st : St fslots slots) (x : DomainSep.KeyedInput) :
    (simStep W sep G s₀ st x).QueryBoundOn SqCoord 5 := by
  unfold simStep
  split
  · exact (queryBoundOn_merkle _ st).mono (by omega)
  · split
    · exact queryBoundOn_transcriptStep W G s₀ _ st
    · exact (queryBoundOn_junk st).mono (by omega)

/-- The step of `simulator` makes at most five coordinate queries of squeeze queries. -/
theorem queryBoundOn_simulator_step (sep : DomainSep) (G : Grammar) (s₀ : Digest) {Att : Type}
    (z₀ : Digest) (accepts : (∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) → Att → Bool)
    (Accepts : Log ByteAns → Att → Prop)
    (hsound : ∀ l st l' L a, Reach W sep G s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ ByteLinkHybrid.HybridBad z₀ l → ¬ ByteLinkHybrid.SpongeBad s₀ L → Accepts l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) → accepts f a = true)
    (s : St fslots slots) (l : Log ByteAns) (x : DomainSep.KeyedInput) :
    ((simulator W sep G s₀ z₀ accepts Accepts hsound).step s l x).QueryBoundOn SqCoord 5 :=
  queryBoundOn_simStep W sep G s₀ s x

end Cryptix.CertiFRI.P3.TranscriptSim
