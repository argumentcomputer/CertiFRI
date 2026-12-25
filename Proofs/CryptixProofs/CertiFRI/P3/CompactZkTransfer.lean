import Cryptix.CertiFRI.P3.CompactZk
import CryptixProofs.CertiFRI.P3.BatchRoundTrip
import CryptixProofs.CertiFRI.P3.CompactOracle
import CryptixProofs.CertiFRI.P3.WireZkSingleRoundTrip
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleSound
import CryptixProofs.CertiFRI.P3.VerifyBytesZkKeyed

/-!
# Hiding compact proofs: canonicity and the transfer to the hiding single-proof theorems

`Profile.verifyCompactZkBytesOf` (`Cryptix/CertiFRI/P3/CompactZk.lean`) decodes compact bytes, re-encodes
the proof in bincode (`encodeZkSingle`) and runs `Profile.verifyBytesZkSingleOf` on it. The
compact bytes and the bincode bytes carry the same hiding single proof, verified under the same
transcript, so every byte-level theorem of the hiding single-proof verifier holds for the compact
verifier, in the same experiment and with the same bound:

* an adversary outputting claims and compact bytes is, unchanged, an adversary outputting the
  claims and the bincode bytes `(compactZkToSingleBytes key c).getD ByteArray.empty`: it makes
  the same oracle queries;
* the compact verifier accepts against `G` exactly when the hiding single-proof verifier accepts
  those bincode bytes against `G` (`verifyBytesZkSingleOf_zkOutput`);
* the attempt the hiding theorems decode from the bincode bytes (`zkSingleOf`) is the attempt the
  compact bytes describe (`compactZkSingleOf`), by the round trip of the bincode codec
  (`decodeZkSingle_encodeZkSingle`).

## Main results

* `decodeCompactV6Zk_canonical`: an accepted encoding is the encoding of the decoded proof.
* `zkSingleOf_zkOutput`: the decoded attempts agree.
* `compactZk_transfer`: the transfer for a key given by its bytes;
  `compactZk_keyed_transfer`: the transfer for keys generated from fixed traces.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

/-- **Canonicity of the hiding compact decoder**: `decodeCompactV6Zk sh b = some p` implies
`encodeCompactV6Zk p = b`. -/
theorem decodeCompactV6Zk_canonical {sh : CompactShape} {bytes : ByteArray} {p : ZkShardProof}
    (h : decodeCompactV6Zk sh bytes = some p) : encodeCompactV6Zk p = bytes := by
  have e := decodeCompactWith_canonical h
  unfold encodeCompactV6Zk
  rw [e]

/-- `hidingWireOk` gives the wire conditions of the hiding multi-proof codec. -/
theorem hidingWireOk_spec {h : HidingPaths} (hw : hidingWireOk h = true) :
    HidingPathsWireOk h := by
  simp only [hidingWireOk, Bool.and_eq_true] at hw
  exact ⟨vecOk_spec (fun _ => vecOk_spec anyOk_spec) hw.1, prunedPathsWireOk_spec hw.2⟩

/-- `zkSingleWireOk` gives the wire conditions of the hiding single-proof codec. -/
theorem zkSingleWireOk_spec {p : ZkShardProof} (h : zkSingleWireOk p = true) :
    ZkSingleWireOk p :=
  shardProofWireOkWith_spec (fun _ h => hidingWireOk_spec h) h

end Cryptix.CertiFRI.P3.Wire

namespace Cryptix.CertiFRI.P3.CompactZkTransfer

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink Cryptix.CertiFRI.P3.Wire VerifyBytesZkSingleSound VerifyBytesZkKeyed
  ByteFaithful

/-- The decoded claims and hiding single proof of claims and compact bytes for the layout `sh`
(no claims and the empty proof if they do not decode or the proof does not fit the bincode
format). -/
def compactZkSingleOf (sh : CompactShape) (claimsBytes compactBytes : ByteArray) :
    ZkSingleAttempt :=
  match decodeClaims claimsBytes, decodeCompactV6Zk sh compactBytes with
  | some claims, some p => if zkSingleWireOk p then ⟨claims, p⟩ else ⟨#[], emptyZkShardProof⟩
  | _, _ => ⟨#[], emptyZkShardProof⟩

/-- The bincode output of a compact adversary: its claims and the bincode bytes of the hiding
single proof its compact bytes describe for `key`. -/
def zkOutput {A : Type} (key : ZkKey) (output : A → ByteArray × ByteArray) (a : A) :
    ByteArray × ByteArray :=
  ((output a).1, (compactZkToSingleBytes key (output a).2).getD ByteArray.empty)

theorem decodeZkSingle_empty : decodeZkSingle ByteArray.empty = none := rfl

/-- **The attempt the hiding theorems decode from the bincode output is the attempt the compact
bytes describe.** -/
theorem zkSingleOf_zkOutput {A : Type} (key : ZkKey) (output : A → ByteArray × ByteArray)
    (a : A) :
    zkSingleOf (zkOutput key output a).1 (zkOutput key output a).2 =
      compactZkSingleOf key.compactShape (output a).1 (output a).2 := by
  unfold zkOutput compactZkToSingleBytes compactZkSingleOf zkSingleOf
  rcases decodeClaims (output a).1 with _ | claims <;>
    rcases decodeCompactV6Zk key.compactShape (output a).2 with _ | p
  · simp
  · by_cases hw : zkSingleWireOk p = true <;> simp
  · simp [decodeZkSingle_empty]
  · by_cases hw : zkSingleWireOk p = true
    · simp only [hw, ↓reduceIte, Option.getD_some,
        decodeZkSingle_encodeZkSingle p (zkSingleWireOk_spec hw)]
    · simp [hw, decodeZkSingle_empty]

/-- What acceptance by `verifyCompactZkBytesOf P G` means: the key decodes, the compact bytes
describe a hiding single proof fitting the bincode format, and the hiding single-proof verifier
accepts its bincode encoding. -/
theorem Profile.verifyCompactZkBytesOf_eq_true {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes = true) :
    ∃ key proofBytes, decodeZkKey vkBytes = some key
      ∧ compactZkToSingleBytes key compactBytes = some proofBytes
      ∧ P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = true := by
  unfold Profile.verifyCompactZkBytesOf at h
  rcases hk : decodeZkKey vkBytes with _ | key
  · simp only [hk] at h
    exact absurd h Bool.false_ne_true
  · rcases hb : compactZkToSingleBytes key compactBytes with _ | pb
    · simp only [hk, hb] at h
      exact absurd h Bool.false_ne_true
    · simp only [hk, hb] at h
      exact ⟨key, pb, rfl, hb, h⟩

/-- Acceptance of the compact verifier for a key `key` with the compact layout of `key'` is
acceptance of the hiding single-proof verifier on the bincode output for `key'`. -/
theorem verifyBytesZkSingleOf_zkOutput {A : Type} {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes : ByteArray} {key key' : ZkKey}
    (hk : decodeZkKey vkBytes = some key)
    (hkey : compactZkToSingleBytes key = compactZkToSingleBytes key')
    (output : A → ByteArray × ByteArray) (a : A)
    (h : P.verifyCompactZkBytesOf G vkBytes (output a).1 (output a).2 = true) :
    P.verifyBytesZkSingleOf G vkBytes (zkOutput key' output a).1
      (zkOutput key' output a).2 = true := by
  obtain ⟨key'', pb, hk'', hb, hv⟩ := Profile.verifyCompactZkBytesOf_eq_true h
  rw [hk] at hk''
  cases hk''
  simp only [zkOutput, ← hkey, hb, Option.getD_some]
  exact hv

/-- **The transfer for a key given by its bytes.** A bound on the event of a hiding single-proof
theorem for every bincode output gives the same bound on the compact event for every compact
output, in the same experiment. -/
theorem compactZk_transfer {P : Profile} {vkBytes : ByteArray} {key : ZkKey}
    (hk : decodeZkKey vkBytes = some key) {verifyM : ZkSingleAttempt → OracleComp ByteAns Bool}
    {A : Type} {adv : OracleComp ByteAns A} (Bad : ZkSingleAttempt → Prop) {ε : ℝ}
    (h : ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesZkSingleOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
          Bad (zkSingleOf (output out.1).1 (output out.1).2))
        (byteExperiment verifyM adv fun a => zkSingleOf (output a).1 (output a).2) [] ≤ ε)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
        Bad (compactZkSingleOf key.compactShape (output out.1).1 (output out.1).2))
      (byteExperiment verifyM adv
        fun a => compactZkSingleOf key.compactShape (output a).1 (output a).2) [] ≤ ε := by
  have hb := h (zkOutput key output)
  simp only [zkSingleOf_zkOutput] at hb
  refine (prob_mono (fun out l hE => ?_) _ _).trans hb
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, verifyBytesZkSingleOf_zkOutput hk rfl output out.1 hacc⟩, hbad⟩

/-- The compact layout of a generated hiding key does not depend on its commitment. -/
theorem zkKeyWith_compactShape (k₀ : ZkKey) (d d' : Digest) :
    (KeygenZk.zkKeyWith k₀ d).compactShape = (KeygenZk.zkKeyWith k₀ d').compactShape := rfl

theorem compactZkToSingleBytes_zkKeyWith (k₀ : ZkKey) (d : Digest) :
    compactZkToSingleBytes (KeygenZk.zkKeyWith k₀ d) =
      compactZkToSingleBytes (KeygenZk.zkKeyWith k₀ default) := by
  funext cb
  unfold compactZkToSingleBytes
  rw [zkKeyWith_compactShape k₀ d default]

/-- **The transfer for keys generated from fixed traces.** -/
theorem compactZk_keyed_transfer {P : Profile} {k₀ : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeZkKey (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) =
      some (KeygenZk.zkKeyWith k₀ d))
    {verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool} {A : Type}
    {adv : ByteArray → OracleComp ByteAns A} (Bad : ZkSingleAttempt → Prop) {ε : ℝ}
    (h : ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesZkSingleOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
              (output out.1.2).1 (output out.1.2).2 = true) ∧
          Bad (zkSingleOf (output out.1.2).1 (output out.1.2).2))
        (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
          fun p => (p.1, zkSingleOf (output p.2).1 (output p.2).2)) [] ≤ ε)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ out.1.1))
            (output out.1.2).1 (output out.1.2).2 = true) ∧
        Bad (compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape (output out.1.2).1
          (output out.1.2).2))
      (byteExperiment verifyM (keyedAdversaryZk k₀ sys T adv)
        fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape
          (output p.2).1 (output p.2).2)) [] ≤ ε := by
  have hb := h (zkOutput (KeygenZk.zkKeyWith k₀ default) output)
  simp only [zkSingleOf_zkOutput] at hb
  refine (prob_mono (fun out l hE => ?_) _ _).trans hb
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  exact ⟨⟨G, hG, verifyBytesZkSingleOf_zkOutput (hdec out.1.1)
    (compactZkToSingleBytes_zkKeyWith k₀ out.1.1) output out.1.2 hacc⟩, hbad⟩

end Cryptix.CertiFRI.P3.CompactZkTransfer
