import Cryptix.CertiFRI.P3.VerifyBytesZkSingle
import CryptixTest.CertiFRI.Stark.V6Bytes

/-!
# The decidable hypotheses of whole-proof zero knowledge on a real hiding single proof

`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofZk.lean` (`nizk_hidingSingle_preset`) and the results it
composes (`hiding_hvzk_heights_fri_mask`, `DecodeZk.hGood_of_not_bad`) take hypotheses on the shape
of the proof, the heights and the opening counts. This file evaluates
the decidable ones on `v6-zk-single/ultra_compact_400kb_zk`, the single hiding fixture made by
multi-stark at `FriParams.ultraCompact400KBZk`, over the executable definitions:

* the key, its system and the proof decode; the system's FRI parameters are a hiding preset;
* every active circuit has `log N ≥ 9` and `log N ≤ 32` (`hk`), and the first domain has log
  height at most `32` (`hn`);
* the opening counts: `2 · 3 + 2 · numQueries ≤ N` at every height (`hcount`, the `2d + |xs ∪
  g·xs| ≤ N` condition with `d = 3`), and `3 + (R + 1) · numQueries + 1 ≤ 2 · N` at the smallest
  height (`hmask`);
* the randomizer width `W_R ≥ 4` and `W_R ≤ maxWidth` of the claim shape (`hWR`, `hmw`);
* the number of opening challenges `kOpen ≤ 64`;
* `numQueries` rows in every input opening and sibling values for `numQueries` queries in every
  folding round;
* salted-tree and grinding counts: at most `32` salted trees (input batches and folding
  rounds) over a first domain of at most `2³¹` rows, so `LS, NN, U ≤ 2³⁷`; no commit-phase
  grinding and a query proof-of-work witness below `2³⁹`, so the grinding search of the run made
  fewer than `2³⁹` queries (`nT ≤ 2⁴⁰`).

Heights are powers of two by construction (they are stored as logarithms). The hypotheses that
are not decidable are the named propositions of `WholeProofZk.lean` (`LayReproducesP`,
`ClaimShapeEq`, `SameDimsK`, `LayoutFresh`, `FreshAgree`, `HiddenUnhit`, `CodeKeysFrom`), which
quantify over oracles, challenges and the randomness, and `HShapeOk`, `HHonest`, statements about
polynomials over `GoldilocksField` and the witness.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The hiding verifying key of the fixture. -/
def systemBytes : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/system.bin"

/-- The hiding single proof of the fixture. -/
def proofBytes : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/proof.bin"

/-- The FRI parameters of the hiding presets. -/
def hidingPresets : List FriParams :=
  [FriParams.ultraCompact400KBZk, FriParams.compact400KBBalanced,
    { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
      commitPowBits := 0, queryPowBits := 24 }]

/-- The decidable hypotheses on a key, its system and a proof, with the value of each. -/
def wholeChecks (key : ZkKey) (sys : System Goldilocks Digest) (p : ZkShardProof) :
    List (String × Bool) :=
  let q := sys.fri.numQueries
  let shape := claimShape (openingClaimsZk (F := Goldilocks) sys p (0 : GoldilocksExt3))
  let logs := p.logDegrees.toList
  let minLog := logs.foldr min 64
  let heights := logs.eraseDups.length
  let fp := p.openingProof
  [ ("sys.fri is a hiding preset", hidingPresets.contains sys.fri),
    ("p.active.size = number of circuits", p.active.size == sys.circuits.size),
    ("some circuit is active", decide (0 < logs.length)),
    ("log N ≥ 9 for every active circuit", logs.all fun k => decide (9 ≤ k)),
    ("log N ≤ 32 for every active circuit (hk)", logs.all fun k => decide (k ≤ 32)),
    ("first domain log height ≤ 32 (hn)", decide (logMaxHeight sys.fri.logBlowup shape ≤ 32)),
    ("first domain log height ≤ 31 (at most 2^31 leaves)",
      decide (logMaxHeight sys.fri.logBlowup shape ≤ 31)),
    ("2·3 + 2·numQueries ≤ N at every height (hcount)",
      logs.all fun k => decide (2 * 3 + 2 * q ≤ 2 ^ k)),
    ("3 + (R+1)·numQueries + 1 ≤ 2·N at the smallest height (hmask)",
      decide (3 + heights * q + 1 ≤ 2 * 2 ^ minLog)),
    ("W_R ≥ 4", decide (4 ≤ key.randomizerWidth)),
    ("W_R ≤ maxWidth of the claim shape (hmw)", decide (key.randomizerWidth ≤ maxWidth shape)),
    ("kOpen ≤ 64",
      decide (tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) ≤ 64)),
    ("numQueries rows in every input opening",
      fp.inputOpenings.all fun b => b.openedValues.size == q),
    ("numQueries sibling rows in every folding round",
      fp.commitPhaseOpenings.all fun r => r.siblingValues.size == q),
    ("at most 32 salted trees (LS, NN, U ≤ 2^37)",
      decide (fp.inputOpenings.size + fp.commitPhaseCommits.size ≤ 32)),
    ("no commit-phase grinding", sys.fri.commitPowBits == 0),
    ("query grinding witness < 2^39 (nT ≤ 2^40)",
      decide (fp.queryPowWitness.val.toNat < 2 ^ 39)) ]

/-- The checks on the fixture; one failing entry if a decoding fails. -/
def fixtureChecks : List (String × Bool) :=
  match decodeZkKey systemBytes with
  | none => [("decodeZkKey", false)]
  | some key =>
    match key.toSystem with
    | none => [("ZkKey.toSystem", false)]
    | some sys =>
      match decodeZkSingle proofBytes with
      | none => [("decodeZkSingle", false)]
      | some p => wholeChecks key sys p

#guard fixtureChecks.all (·.2)

#guard (decodeZkKey systemBytes).any fun k => k.toSystem.any fun sys =>
  sys.fri == FriParams.ultraCompact400KBZk

#eval fixtureChecks

end CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk
