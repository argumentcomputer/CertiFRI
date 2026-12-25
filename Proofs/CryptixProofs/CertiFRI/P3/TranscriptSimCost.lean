import CryptixProofs.CertiFRI.P3.TranscriptSim
import CryptixProofs.CertiFRI.Theory.Oracle.QueryCost

/-!
# The coordinate queries of the transcript simulator, query by query

`queryBound_simStep` (`P3/TranscriptSim.lean`) bounds the coordinate queries the simulator spends
on one byte-level query by `G.maxDigests + 10`, uniformly. The bound is attained only by a
transcript hash whose message carries `G.maxDigests` digests: the field-level sponge absorbs a
message one digest at a time (`splitToSponge`), so the sponge steps of a message cost one
coordinate query per digest. Every other query costs at most nine. A digest occupies 32 bytes of
the hashed input, so a transcript hash of `b` bytes carries at most `b / 32` digests.

This file bounds the cost of each byte-level query by its own payload: at most
`transcriptLoad sep B x + 9` coordinate queries, where `transcriptLoad sep B x` is the number of
32-byte words of the payload of a transcript hash `x`, capped at `B = G.maxDigests`, and zero for
any other query (`queryBound_simStep_load`). The grammar must read each message from its own
bytes (`ParsesBytes`), which the pinned grammars do.

With the weighted counts of `Theory/Oracle/QueryCost.lean`, the field-level queries of the
simulated adversary are then bounded by the total payload the byte-level queries hash, instead of
`G.maxDigests + 10` times their number.

## Main results

* `transcriptLoad`: the weight of a byte-level query.
* `queryBound_absorbSteps_pred`: the sponge steps of a message but the last cost one query each.
* `queryBound_roundStep_le`: a new round costs at most its number of digests plus nine.
* `queryBound_simStep_load`: a byte-level query `x` costs at most `transcriptLoad sep
  G.maxDigests x + 9` coordinate queries.
* `transcriptLoad_le`: the weight is at most `B`.
-/

namespace Cryptix.CertiFRI.P3.TranscriptSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Encoding
open ByteOracle IdealCoords ByteTranscript

/-- **The weight of a byte-level query**: for a transcript hash under the domain separation `sep`,
the number of 32-byte words of its payload, at most `B`; zero for any other query. -/
def transcriptLoad (sep : DomainSep) (B : ℕ) (x : DomainSep.KeyedInput) : ℕ :=
  if x.contextKey = sep.transcriptKey then min (x.payload.size / 32) B else 0

theorem transcriptLoad_le (sep : DomainSep) (B : ℕ) (x : DomainSep.KeyedInput) :
    transcriptLoad sep B x ≤ B := by
  unfold transcriptLoad
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

/-- A grammar reads every message from its own bytes. -/
def ParsesBytes (G : Grammar) : Prop :=
  ∀ hist b m, G.parse hist b = some m → obs3ListBytes m = b

/-- **A digest occupies 32 bytes of the encoding of a message.** -/
theorem digestsIn_length_mul_le :
    ∀ m : RawMsg, 32 * (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ (obs3ListBytes m).size
  | [] => by simp [Cryptix.CertiFRI.Exec.digestsIn, obs3ListBytes, ByteArray.size]
  | o :: l => by
    have ih := digestsIn_length_mul_le l
    have hsz : (obs3ListBytes (o :: l)).size = obs3Width o + (obs3ListBytes l).size := by
      simp only [obs3ListBytes, ByteArray.size_append, obs3Bytes_size]
    rw [hsz]
    cases o with
    | base a =>
      have : Cryptix.CertiFRI.Exec.digestsIn (.base a :: l : RawMsg) = Cryptix.CertiFRI.Exec.digestsIn l := rfl
      rw [this]
      omega
    | ext e =>
      have : Cryptix.CertiFRI.Exec.digestsIn (.ext e :: l : RawMsg) = Cryptix.CertiFRI.Exec.digestsIn l := rfl
      rw [this]
      omega
    | digest d =>
      have : Cryptix.CertiFRI.Exec.digestsIn (.digest d :: l : RawMsg) =
          d :: Cryptix.CertiFRI.Exec.digestsIn l := rfl
      rw [this, List.length_cons]
      simp only [obs3Width]
      omega

theorem digestsIn_length_le_of_parse {G : Grammar} (hG : ParsesBytes G) {hist : List RawMsg}
    {b P : ByteArray} {m : RawMsg} (h : G.parse hist b = some m) (hb : b.size ≤ P.size) :
    (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ P.size / 32 := by
  have h1 := digestsIn_length_mul_le m
  rw [hG hist b m h] at h1
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

variable {fslots slots : ℕ}

/-- **The sponge steps of a message but the last cost one coordinate query each.** -/
theorem queryBound_absorbSteps_pred :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg) (st : St fslots slots),
      (absorbSteps i s cs st).QueryBound (cs.length - 1)
  | _, _, [], _ => trivial
  | _, _, [_], _ => trivial
  | i, s, c :: c' :: r, st =>
    ((queryBound_qryC _ _ stateJ).bind fun p =>
      queryBound_absorbSteps_pred (i + 1) p.1 (c' :: r) _).mono
      (by simp only [List.length_cons]; omega)

variable [NeZero fslots] [NeZero slots] (W : Digest ≃ (Fin 4 → UInt64))

/-- **A new round costs at most its number of digests, plus nine**: the sponge steps of the
message but the last, the next state of the squeeze query, and a digest. -/
theorem queryBound_roundStep_le (G : Grammar) (hist : List RawMsg) (i : ℕ) (s : Digest)
    (m : RawMsg) (st : St fslots slots) {b : ℕ} (hb : (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ b) :
    (roundStep W G hist i s m st).QueryBound (min b G.maxDigests + 9) := by
  unfold roundStep
  split_ifs with hm
  · have hlen := length_splitToSponge_le (F := Goldilocks) (EF := GoldilocksExt3) (D := Digest) m
    refine ((queryBound_absorbSteps_pred i s _ st).bind fun p => ?_).mono
      (show (splitToSponge m).length - 1 + 9 ≤ min b G.maxDigests + 9 by
        have : (Cryptix.CertiFRI.Exec.digestsIn m).length ≤ min b G.maxDigests := le_min hb hm
        omega)
    split_ifs
    · exact ((queryBound_qryC _ _ _).bind fun r => queryBound_genDigest W _ _).mono (by norm_num)
    · exact (queryBound_junk _).mono (by norm_num)
  · exact (queryBound_junk _).mono (by omega)

/-- **A transcript hash of `P` costs at most `min (P.size / 32) G.maxDigests + 9`** coordinate
queries, for a grammar that reads each message from its own bytes. -/
theorem queryBound_transcriptStep_le (G : Grammar) (hG : ParsesBytes G) (s₀ : Digest)
    (P : ByteArray) (st : St fslots slots) :
    (transcriptStep W G s₀ P st).QueryBound (min (P.size / 32) G.maxDigests + 9) := by
  refine qb_iff.mp ?_
  unfold transcriptStep
  split
  · next hI =>
    split
    · next m hm =>
      have hP := Classical.choose_spec hI
      refine qb_iff.mpr (queryBound_roundStep_le W G _ _ _ _ st
        (digestsIn_length_le_of_parse hG hm ?_))
      conv_rhs => rw [hP]
      rw [ByteArray.size_append]
      omega
    · exact qb_iff.mpr ((queryBound_junk st).mono (by omega))
  · next hI =>
    split
    · next hD =>
      split
      · exact qb_iff.mpr ((queryBound_junk st).mono (by omega))
      · split
        · split
          · exact qb_iff.mpr ((queryBound_junk st).mono (by omega))
          · exact qb_iff.mpr ((queryBound_genDigest W _ st).mono (by omega))
        · split
          · split
            · next m hm =>
              have hP := Classical.choose_spec (Classical.choose_spec hD)
              refine qb_iff.mpr (queryBound_roundStep_le W G _ _ _ _ st
                (digestsIn_length_le_of_parse hG hm ?_))
              conv_rhs => rw [hP]
              rw [ByteArray.size_append]
              omega
            · exact qb_iff.mpr ((queryBound_junk st).mono (by omega))
          · exact qb_iff.mpr ((queryBound_junk st).mono (by omega))
    · exact qb_iff.mpr ((queryBound_junk st).mono (by omega))

/-- The transcript bytes `P` of a transcript hash `x` are its payload, under the transcript key. -/
theorem transcriptP_spec {sep : DomainSep} {x : DomainSep.KeyedInput} {P : ByteArray}
    (h : transcriptP sep x = some P) :
    x.contextKey = sep.transcriptKey ∧ x.payload = P := by
  unfold transcriptP at h
  split at h
  · next hx =>
    cases h
    have := Classical.choose_spec hx
    exact ⟨congrArg DomainSep.KeyedInput.contextKey this,
      congrArg DomainSep.KeyedInput.payload this⟩
  · cases h

/-- **A byte-level query `x` costs at most `transcriptLoad sep G.maxDigests x + 9` coordinate
queries**, for a grammar that reads each message from its own bytes. -/
theorem queryBound_simStep_load (sep : DomainSep) (G : Grammar) (hG : ParsesBytes G)
    (s₀ : Digest) (st : St fslots slots) (x : DomainSep.KeyedInput) :
    (simStep W sep G s₀ st x).QueryBound (transcriptLoad sep G.maxDigests x + 9) := by
  unfold simStep
  split
  · exact (queryBound_merkle _ st).mono (by omega)
  · split
    · next P hP =>
      obtain ⟨hk, hp⟩ := transcriptP_spec hP
      have hload : transcriptLoad sep G.maxDigests x = min (P.size / 32) G.maxDigests := by
        simp [transcriptLoad, hk, hp]
      rw [hload]
      exact queryBound_transcriptStep_le W G hG s₀ P st
    · exact (queryBound_junk st).mono (by omega)

end Cryptix.CertiFRI.P3.TranscriptSim
