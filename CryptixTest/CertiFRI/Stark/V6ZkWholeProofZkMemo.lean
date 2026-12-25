import Lean.Elab.Term
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle
import Cryptix.CertiFRI.P3.ZkFreshChecks

/-!
# The shape conditions of keyed, memoized whole-proof zero knowledge on the hiding fixtures

`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofZk.lean` (`nizk_hidingSingle`) takes shape
conditions on the committed groups, the claims and the key. This file evaluates their runnable
counterparts, over the executable definitions, on the single hiding fixture
`v6-zk-single/ultra_compact_400kb_zk` (the `ultraCompact` fixture of `V6ZkSingle.lean`), and the
parameter arithmetic at `compact400KBBalanced` and `compact400KBFast`:

* the key decodes and passes `ZkKey.check`, the proof passes `shapeOkZk` (the premises of
  `maskCountP_of_check_shape`, the per-mask count of `HGoodM`);
* `MemoShape`, `DimsLe`: the first domain has log height `h ≤ 30`, so every input tree has at most
  `2 · 2 ^ h` salted inputs; every committed trace domain and the fixed tree (`2 ^ 14` leaves) lie
  below it (`InputHeightsOk`); the folding schedule has `nR` rounds, one commitment each, with
  `cumLogArity ≤ h` (`RoundHeightsOk`), the first round tree has log height `hF = h − a₀`; the
  tensor schedule draws `TS` extension samples with `2 ≤ tensorNumChallenges (maxWidth)`, and
  the claims carry values;
* the per-mask count `3 + 3 q + 1 ≤ 2 · 2 ^ minLog` and the layer count `2 · 3 + 2 q ≤ 2 ^ k` at
  every active height;
* the grinding fuel `2 ^ 32` of the loss table is below the Goldilocks order;
* the salt-length arithmetic of the salted loss terms (as in `docs/hiding-zero-knowledge.md`,
  counting the grinding queries of the freshness bound): with `LS ≤ 3 · 2 ^ 31 + 2 ^ 29` salted
  inputs, `21` bytes give `≥ 128` bits per query and `20` do not; with the query-free term `ε₀`
  computed from the loss terms at `h = 30`, `hF = 27`, `nR = 6`, `TS = 16`, fuel `2 ^ 32`, `25`
  bytes give `ε₀ ≤ 2⁻¹²⁸` and `24` do not.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkWholeProofZkMemo

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.ZkFreshChecks (fixedHeights)
open Cryptix.CertiFRI.P3.FixedKeygen (FixedTrace)

/-- The bytes whose codes are the characters of `s`, each below `256`. -/
def ofCharCodes (s : String) : ByteArray :=
  ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩

open Lean Elab Term in
/-- `include_bytes "path"`: the contents of the file at `path`, relative to the source file, read
when the term is elaborated, carried as a string literal of characters `0` to `255`. -/
elab "include_bytes " path:str : term => do
  let ctx ← readThe Lean.Core.Context
  let some dir := (System.FilePath.mk ctx.fileName).parent
    | throwError "cannot compute the directory of `{ctx.fileName}`"
  let bytes ← IO.FS.readBinFile (dir / path.getString)
  let s := String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  return Lean.mkApp (Lean.mkConst ``ofCharCodes) (Lean.mkStrLit s)

/-- The hiding verifying key of the fixture. -/
def systemBytes : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/system.bin"

/-- The hiding single proof of the fixture. -/
def proofBytes : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/proof.bin"

/-- The fixed traces of the fixture: circuit `1` is the table of `512` rows `(i, i²)`. -/
def tableTrace (n : Nat) : FixedTrace Goldilocks :=
  #[#[], (Array.range n).map (fun r => #[Goldilocks.ofNat (r + 1), Goldilocks.ofNat ((r + 1) ^ 2)]),
    #[]]

/-- The shape conditions on a key, its system and a proof, with the value of each. -/
def memoChecks (key : ZkKey) (sys : System Goldilocks Digest) (p : ZkShardProof)
    (fixedHs : List Nat) : List (String × Bool) :=
  let q := sys.fri.numQueries
  let claims := openingClaimsZk (F := Goldilocks) sys p (0 : GoldilocksExt3)
  let shape := claimShape claims
  let h := logMaxHeight sys.fri.logBlowup shape
  let sched := scheduleOfShape sys.fri shape
  let nR := sched.length
  let kW := tensorNumChallenges (maxWidth shape)
  let kOpen := tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape)
  let logs := p.logDegrees.toList
  let minLog := logs.foldr min 64
  [ ("key.check", key.check),
    ("shapeOkZk", shapeOkZk key.hidingParams sys p),
    ("first domain log height h ≤ 30", decide (h ≤ 30)),
    ("every trace domain lies below h (InputHeightsOk)",
      logs.all fun k => decide (k + sys.fri.logBlowup ≤ h)),
    ("the fixed tree lies below h (InputHeightsOk)", fixedHs.all fun k => decide (k ≤ h)),
    ("one commitment per folding round", p.openingProof.commitPhaseCommits.size == nR),
    ("cumLogArity of the schedule ≤ h (RoundHeightsOk)", decide (cumLogArity sched nR ≤ h)),
    ("first round tree hF = h − a₀ ≤ 27", decide (h - sched.headD 1 ≤ 27)),
    ("nR ≤ 6", decide (nR ≤ 6)),
    ("2 ≤ tensorNumChallenges (maxWidth) (MemoShape.sh)", decide (2 ≤ kW)),
    ("TS = kW + kOpen ≤ 16", decide (kW + kOpen ≤ 16)),
    ("kOpen ≤ 64", decide (kOpen ≤ 64)),
    ("the claims carry values (MemoShape.sh)", decide (0 < (claimValues claims).size)),
    ("per-mask count 3 + 3q + 1 ≤ 2·2^minLog (HGoodM.mask_count)",
      decide (0 < logs.length) && decide (3 + 3 * q + 1 ≤ 2 * 2 ^ minLog)),
    ("layer count 2·3 + 2q ≤ 2^k at every active height (HGoodM.count)",
      logs.all fun k => decide (2 * 3 + 2 * q ≤ 2 ^ k)) ]

/-- The checks on the fixture; one failing entry if a decoding fails. -/
def fixtureChecks : List (String × Bool) :=
  match decodeZkKey systemBytes, fixedHeights systemBytes (tableTrace 512) with
  | none, _ => [("decodeZkKey", false)]
  | _, none => [("fixedHeights", false)]
  | some key, some hs =>
    match key.toSystem with
    | none => [("ZkKey.toSystem", false)]
    | some sys =>
      match decodeZkSingle proofBytes with
      | none => [("decodeZkSingle", false)]
      | some p => memoChecks key sys p hs

#guard fixtureChecks.all (·.2)

#guard (decodeZkKey systemBytes).any fun k => k.toSystem.any fun sys =>
  sys.fri == FriParams.ultraCompact400KBZk

#guard fixedHeights systemBytes (tableTrace 512) == some [14]

/-! ## The other hiding presets -/

/-- The third hiding preset, `FriParams.compact400KBFast`. -/
def fastParams : FriParams :=
  { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
    commitPowBits := 0, queryPowBits := 24 }

/-- The parameter arithmetic at a preset: the per-mask count and the layer count at the floor
`minZkLogDegree q 3 a`, and the largest first domain `2 ^ (twoAdicity − 2)`. -/
def presetChecks (f : FriParams) : Bool :=
  let m := minZkLogDegree f.numQueries 3 f.maxLogArity
  decide (3 + 3 * f.numQueries + 1 ≤ 2 * 2 ^ m) &&
    decide (2 * 3 + 2 * f.numQueries ≤ 2 ^ m) &&
    decide (twoAdicity - 2 - f.logBlowup + f.logBlowup ≤ 30)

#guard presetChecks FriParams.ultraCompact400KBZk

#guard presetChecks FriParams.compact400KBBalanced

#guard presetChecks fastParams

/-! ## The salt length -/

/-- The salted inputs at the largest first domain `2 ^ 30`: three input trees of at most
`2 · 2 ^ 30` salted inputs and folding trees of fewer than `2 ^ 29` in all. -/
def lsMax : Nat := 3 * 2 ^ 31 + 2 ^ 29

/-- At least `128` bits per query: `2 · LS / 2 ^ (8 s) ≤ 2 ^ (-128)`. -/
def perQuery128 (s : Nat) : Bool := decide (2 * lsMax * 2 ^ 128 ≤ 2 ^ (8 * s))

#guard perQuery128 21

#guard !perQuery128 20

/-- The query-free term `ε₀ · 2 ^ (8 s)` at `h = 30`, `hF = 27`, `nR = 6`, `TS = 16`, fuel `2 ^ 32`,
`extQ = 6144`: three runs of `epsStark` (`3 · LS_t · (3 · treeQ h + 4 · extQ)`) and of the salted
part of `epsFri` (`nR · LSF · friM`), and the hidden leaves at `M = 2 · LS + 16 · fuel` queries. -/
def eps0Num : Nat :=
  let extQ := 6144
  let fuel := 2 ^ 32
  let st := 3 * (2 * 2 ^ 30) * (3 * (4 * 2 ^ 30) + 4 * extQ)
  let friM := (3 * (4 * 2 ^ 30) + 4 * extQ) + 16 * extQ + 6 * (4 * 2 ^ 27 + 8 * fuel + 8 + extQ)
  let fr := 6 * (2 * 2 ^ 27) * friM
  let m := 2 * lsMax + 16 * fuel
  3 * (st + fr) + 2 * m * lsMax

/-- `ε₀ ≤ 2 ^ (-128)` at an `s`-byte salt. -/
def eps0Below128 (s : Nat) : Bool := decide (eps0Num * 2 ^ 128 ≤ 2 ^ (8 * s))

#guard eps0Below128 25

#guard !eps0Below128 24

#guard decide (2 ^ 32 < Goldilocks.order)

#eval fixtureChecks

end CryptixTest.CertiFRI.Stark.V6ZkWholeProofZkMemo
