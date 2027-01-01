import Cryptix.CertiAkita.Wire
import Cryptix.CertiAkita.Shake
import Cryptix.CertiAkita.Claim
import Cryptix.CertiAkita.Tags
import Cryptix.CertiAkita.Recursion
import Cryptix.CertiAkita.Fp128Codec
import Cryptix.CertiAkita.Fp128Fold
import Cryptix.CertiAkita.Fp128Transcript
import Cryptix.CertiAkita.ColumnBatch
import Cryptix.CertiAkita.ColumnCheck
import Cryptix.CertiAkita.TerminalExtract
import Cryptix.CertiAkita.TerminalProver
import Cryptix.CertiAkita.RootGrid
import Cryptix.CertiAkita.FusedTree
import Cryptix.CertiAkita.Fp128ExtCodec
import Cryptix.CertiAkita.ShellProfile
import Cryptix.CertiAkita.OuterDense
import Cryptix.CertiAkita.OuterPinned
import Cryptix.CertiAkita.OuterGoldilocks
import Cryptix.CertiAkita.OuterGkrProver
import Cryptix.CertiAkita.Shallow
import Cryptix.CertiAkita.OuterHash
import Cryptix.CertiAkita.OuterKeyCodec
import Cryptix.CertiAkita.OuterV2Fast
import Cryptix.CertiAkita.OuterV2Generate
import Cryptix.CertiAkita.OuterV2Cost
import Cryptix.CertiAkita.OuterV2Pinned
import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirPublicProver
import Cryptix.CertiAkita.AirCost
import Cryptix.CertiAkita.AirRequest
import Cryptix.CertiAkita.AirBinding
import Cryptix.CertiAkita.AirWorkProver
import Cryptix.CertiAkita.BlindedBudget
import Cryptix.CertiAkita.QuadraticRoot
import Cryptix.CertiAkita.AirWorkRoot
import Cryptix.CertiAkita.QuadraticResponseSmall
import Cryptix.CertiAkita.PairedPinned
import Cryptix.CertiAkita.PairedPublicCert
import Cryptix.CertiAkita.PairedCheckedBytes
import Cryptix.CertiAkita.CoordinateGrid
import Cryptix.CertiAkita.ShellPower
import Cryptix.CertiAkita.ShellRow
import Cryptix.CertiAkita.ShellRecover
import Cryptix.CertiAkita.ShellBind
import Cryptix.CertiAkita.ShellBindDigits
import Cryptix.CertiAkita.ShellMessageRowBytes
import Cryptix.CertiAkita.ShellMatrixBytes
import Cryptix.CertiAkita.ShellPathBytes
import Cryptix.CertiAkita.V7Transport
import Cryptix.CertiAkita.V7Prefix
import Cryptix.CertiAkita.V7System
import Cryptix.CertiAkita.WideFrame
import Cryptix.CertiAkita.BookVerify
import Cryptix.CertiAkita.LinkCheck
import Cryptix.CertiAkita.QuadCheck
import Cryptix.CertiAkita.QuadProduct
import Cryptix.CertiAkita.QuadSetup
import Cryptix.CertiAkita.QuadFold
import Cryptix.CertiAkita.QuadSuccessorPlan
import Cryptix.CertiAkita.QuadSuccessorProduct
import Cryptix.CertiAkita.QuadSuccessorTransport
import Cryptix.CertiAkita.DirectClaimExact
import Cryptix.CertiAkita.DirectTraceLine
import Cryptix.CertiAkita.DirectNative
import Cryptix.CertiAkita.DirectTailReader
import Cryptix.CertiAkita.DirectForkRecover

/-!
# CertiAkita

An executable Lean reference profile of Akita (ePrint 2026/1983, Fig. 7).
One full-field polynomial and one point, a compressed packing root with
quotient lifting, then a full-disclosure trace terminal. The extension
degree is one, all rings have dimension two and all matrices have one row.
The number of source blocks is a power of two. Each holds four coefficients.

* `Shake.setup?` takes a 32-byte seed and trusted profile parameters.
* `Params.commit` commits to the Boolean table before a point is chosen.
* `Wire.openBytes?` derives the actual opening value and runs the prover.
* `Wire.verifyOpeningBytes` checks an independently supplied commitment,
  point, value and serialized proof, deriving every challenge by replay.
* `complete` gives exact conditions for honest success through serialization.
  `Wire.verifyOpeningBytes_iff` characterizes arbitrary accepted encodings.
* `Params.value_unique` proves uniqueness of the accepted value with the
  same interactive proof and the same regular verifier challenges.

The SHAKE256 transcript and proof layout are local to this profile.
`Recursion` extends the public-coin version to a sequence of packing folds.
`ColumnBatch` proves the row-first opening identity and a counting
bound for a fixed incorrect target vector and uniform column point.
`ColumnCheck` separately checks an experimental three-point reduction.
It requires an opening verifier for the same commitment at all points.
`TerminalExtract`, `FusedTree`, `FoldRows` and `FoldExtract` recover
weak openings from consistent families of interactive transcripts.
For the full-disclosure terminal, `TerminalBatch.extractBytes?` attempts
a checked direct solve on the original bytes. `verifyPacket` separately
checks the optional indexed responses appended by `augment?`.
The independent `RootBatch` public certificate checks native responses
on common paths. Its extractor can reveal the entire source table.
Do not use it for secret inputs.
The finite quantum experiments are in `CryptixProofs.CertiAkita`.

The quadratic candidate adds canonical `Fp128.Ext` arithmetic with
u² = 7. `Shallow` binds one or two nonterminal shell selections and the
terminal. `OuterRound` verifies a full sum-check chain, `OuterGkr`
reduces the public LogUp boundary to leaf claims, and `OuterGoldilocks`
checks one multiplication row. `OuterBlake.Hash` checks the sequence of
G operations and chaining digests for a byte string.
`OuterPinned` tests the chain on a fixed
public polynomial. The opt-in `OuterGkr.V2` verifier adds work to the mixing
and folding draws. It supports direct public leaf evaluation and an
incremental prover. `OuterGkr.V2.Pinned` checks a variable public
claim on 32 fixed groups.

`OuterAir` combines the GKR leaf and fourteen Goldilocks multiplication
gates, then batches 32 column evaluations to one packed opening.
`OuterAir.Disclosure` rechecks the 14-variable Akita commitment and
evaluation using **all** 16,384 trace cells. Use this backend only for
public inputs. The Ix application and a succinct PCS remain open.

`OuterAir.Paired.Public` binds a full claim digest and commitment to
every draw. The opt-in APQ2 client `PublicCert.checked` checks the
experimental public multiplication fixture and its setup pin. Its
conditional quantum reduction lives in `CryptixProofs.CertiAkita`.
Given accepted replies at eight coordinate neighbors of the same anchor,
`Fp128.Coordinate.opening?` reconstructs a candidate grid and checks all
its canonical digits. One submitted frame does not supply those neighbors.

Separately, `Fp128` implements the pinned Rust quickstart commitment,
first opening, first challenge draw, fold algebra and full wire framing.
Its parser checks the terminal Rice response. The remaining transcript
and algebraic checks are open. These functional results give no binding,
knowledge soundness or parameter security guarantee.
-/

namespace Cryptix.CertiAkita

variable {q : Nat} [NeZero q]

private theorem point_length (rs : List (Fin q)) (n : Nat) (h : rs.length = n+2) :
    (Point.split rs).blocks.length = n := by
  match rs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => simpa [Point.split] using h

/-- Setup and the point check discharge the width and schedule obligations
for every honest table. The oracle may separately report failed sampling. -/
theorem drive_fits {seed : ByteArray} {vars cap tries : Nat} {p : Params q}
    {o : Oracle q Shake.State} (hs : Shake.setup? q seed vars cap tries = some (p, o))
    (f : Nat → Fin q) (r : Point q) (hr : r.blocks.length = vars) :
    p.Fits r (p.drive o f r).1 := by
  obtain ⟨hv, _, hd⟩ := Shake.setup_shape hs
  refine ⟨Shake.setup_covers hs, hr.trans hv.symm, ?_, ?_, ?_, ?_⟩
  · exact (hd _ _).1
  · exact (hd _ _).2
  · unfold Params.drive
    dsimp only
    rw [o.range_length]
    exact (hd _ _).1
  · unfold Params.drive
    dsimp only
    exact point_length _ _ (o.fused_length _ _ _ _ _)

/-- A correct point shape and a successful setup leave exactly two possible
causes of honest abort. All field draws must succeed and at least one
permitted terminal nonce must yield an in-bound response. In that case the
generated bytes verify for the actual evaluation. -/
theorem complete {seed : ByteArray} {vars cap tries : Nat} {p : Params q}
    {o : Oracle q Shake.State} (hs : Shake.setup? q seed vars cap tries = some (p, o))
    (f : Nat → Fin q) (r : Point q) (hr : r.blocks.length = vars) :
    (∃ bytes, Wire.openBytes? p o f r = some bytes ∧
      Wire.verifyOpeningBytes p o (p.commit f) r (Params.value f r) bytes = true) ↔
      let t := p.drive o f r
      o.valid t.2 = true ∧ ∃ k, k < tries ∧ p.within o f r t k = true := by
  have hgen : (∃ bytes, Wire.openBytes? p o f r = some bytes ∧
      Wire.verifyOpeningBytes p o (p.commit f) r (Params.value f r) bytes = true) ↔
      (Wire.openBytes? p o f r).isSome = true := by
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨b, hb, _⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ =>
      ⟨b, hb, Wire.openBytes_correct p o f r b hb⟩⟩
  rw [hgen, Wire.openBytes_success, p.open_success_iff]
  simp only [drive_fits hs f r hr, true_and, (Shake.setup_shape hs).2.1]

end Cryptix.CertiAkita
