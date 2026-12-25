import CryptixProofs.CertiFRI.P3.SimMerkle
import CryptixProofs.CertiFRI.P3.ByteFaithful
import CryptixProofs.CertiFRI.P3.DigestWords

/-!
# The rounds of the byte-level transcript, read from a log

This file states, in terms of the byte-level log alone, what a round of the transcript is for the
log-strict challenger (`P3/ByteFaithful.lean`), and what it means for those rounds to carry the
challenges of the field-level oracle.

* `reqRun sep l s reqs`: the words the log-strict challenger samples from the state `s` for the
  requested words `reqs` (`Req.base`: a base element by rejection sampling, `sampleBaseWithL`
  with the challenger's fuel; `Req.bits`: one word, `sampleWordL`), with the state after them.
* `baseAfter`, `byteBase sep l G hist`: the input buffer from which the round after the rounds
  `hist` starts: the bytes before the first hash (`G.initBytes`), then, after each round, the
  input buffer after its requested words, which is its last digest.
* `idealAnswer f s₀ hist m`: the answer of the field-level oracle `f` to the round with message
  `m` after the rounds `hist`, as `uChallengerTensor (spongeToFS s₀ f)` reads it.
* `ReqMatches a r w`: the word `w` supplied for the request `r` is the coordinate of the answer
  `a` the request names (base coordinate `c` of field challenge `k`, number `t`), when that
  coordinate exists.
* `ParseOK G hs`: the grammar parses the bytes of every message of the rounds `hs` back to the
  message, which has at most `G.maxDigests` digests, and schedules at least one sample for it.
* `CouplingFacts sep G s₀ l f`: for every round whose earlier rounds have a base and parse, every
  word the log-strict challenger samples in the round matches the field-level answer.
-/

namespace Cryptix.CertiFRI.P3.ChainCoupling

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful

variable (sep : DomainSep) (l : Log ByteAns)

/-- One requested word sampled by the log-strict challenger from `s`. -/
def reqStep (s : ChallengerState) : Req → Option (UInt64 × ChallengerState)
  | .base _ _ => (sampleBaseWithL sep l ChallengerState.rejectionFuel s).map fun p => (p.1.val, p.2)
  | .bits _ => sampleWordL sep l s

/-- The requested words sampled by the log-strict challenger from `s`, with the state after. -/
def reqRun : ChallengerState → List Req → Option (List UInt64 × ChallengerState)
  | s, [] => some ([], s)
  | s, r :: rs => match reqStep sep l s r with
    | none => none
    | some (w, s') => (reqRun s' rs).map fun p => (w :: p.1, p.2)

/-- The state of the challenger with input buffer `b` and nothing to sample. -/
def absorbing (b : ByteArray) : ChallengerState := ⟨b, [], false⟩

/-- The requested words of the round with message `m` after the rounds `hist`. -/
def roundReqs (G : Grammar) (hist : List RawMsg) (m : RawMsg) : List Req :=
  reqsOf (G.sched (hist ++ [m]))

/-- The input buffer after the rounds `ms`, from the input buffer `b` after the rounds `pre`. -/
def baseAfter (G : Grammar) : ByteArray → List RawMsg → List RawMsg → Option ByteArray
  | b, _, [] => some b
  | b, pre, m :: ms =>
    match reqRun sep l (absorbing (b ++ obs3ListBytes m)) (roundReqs G pre m) with
    | none => none
    | some (_, s) => baseAfter G s.input (pre ++ [m]) ms

/-- **The input buffer from which the round after the rounds `hist` starts.** -/
def byteBase (G : Grammar) (hist : List RawMsg) : Option ByteArray :=
  baseAfter sep l G G.initBytes [] hist

variable {fslots slots : ℕ}

/-- The answer of the field-level oracle `f` to the round with message `m` after the rounds
`hist`. -/
noncomputable def idealAnswer (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) (s₀ : Digest)
    (hist : List RawMsg) (m : RawMsg) : UTensorAns Fp3Model fslots slots 64 :=
  (spongeRunMsg f (spongeRunMsgs f s₀ hist).1 (spongeRunMsgs f s₀ hist).2 m).2.2

/-- The word `w` supplied for the request `r` is the coordinate of the answer `a` it names. -/
def ReqMatches (a : UTensorAns Fp3Model fslots slots 64) : Req → UInt64 → Prop
  | .base k c, w => ∀ hk : k < fslots, w.toNat = (fp3Equiv (a.1 ⟨k, hk⟩) c).val
  | .bits t, w => ∀ ht : t < slots, w.toNat = (a.2 ⟨t, ht⟩).val

/-- The grammar reads every message of the rounds `hs` back from its bytes. -/
def ParseOK (G : Grammar) (hs : List RawMsg) : Prop :=
  ∀ j (hj : j < hs.length), G.parse (hs.take j) (obs3ListBytes hs[j]) = some hs[j] ∧
    (Cryptix.CertiFRI.Exec.digestsIn hs[j]).length ≤ G.maxDigests ∧ G.sched (hs.take (j + 1)) ≠ []

/-- **The rounds of the log carry the challenges of the field-level oracle `f`.** -/
def CouplingFacts (G : Grammar) (s₀ : Digest) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) :
    Prop :=
  ∀ (hist : List RawMsg) (m : RawMsg) (b : ByteArray), byteBase sep l G hist = some b →
    ParseOK G (hist ++ [m]) →
    ∀ (n : ℕ) (ws : List UInt64) (s' : ChallengerState),
      reqRun sep l (absorbing (b ++ obs3ListBytes m)) ((roundReqs G hist m).take n) = some (ws, s') →
      ∀ (i : ℕ) (r : Req) (w : UInt64), (roundReqs G hist m)[i]? = some r → ws[i]? = some w →
        ReqMatches (idealAnswer f s₀ hist m) r w

/-- The first 32 bytes of `b` as a digest, if `b` has them. -/
noncomputable def prefixDigest (b : ByteArray) : Digest :=
  open Classical in
  if h : ∃ (d : Digest) (rest : ByteArray), b = d.toBytes ++ rest then Classical.choose h
  else default

end Cryptix.CertiFRI.P3.ChainCoupling
