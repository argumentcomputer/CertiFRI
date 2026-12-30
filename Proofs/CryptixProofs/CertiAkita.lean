import CryptixProofs.CertiAkita.OneFold
import CryptixProofs.CertiAkita.HonestBound

/-!
# One-fold interactive CertiAkita extraction

`Quantum.Transcript.wire_extraction` bounds success for a finite
quantum strategy queried on the specified interactive tapes. Readout
disturbance and incompatible histories remain explicit. The companion
`wire_count` uses the full packet alphabet. `opens_one` and
`Reference.nonvacuous` prove probability one for the honest example.

The verifier in this game is `Wire.verifyBytes` at supplied coins.
The result does not establish Fiat–Shamir knowledge soundness, a
128-bit QROM guarantee, production fp128 support or zero knowledge.
-/

open Cryptix.CertiAkita.Quantum

/--
info: @Transcript.wire_extraction : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type}
  [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Transcript.Packet p)) (x : State S)
  (half third : Fin q),
  ‖x‖ ^ 2 = 1 →
    2 < q →
      half + half = 1 →
        third + third + third = 1 →
          1 - 4 * ∑ i, (1 - ‖U.accept (Transcript.wireTest p st) (Transcript.probes p seed i) x‖ ^ 2) -
                ∑ k ∈ Finset.range (Transcript.N p),
                  U.tapeGap (Transcript.wireTest p st) (Transcript.probes p seed) x k -
              Transcript.incompatible p seed st U x half ≤
            Transcript.opens p seed st U x half
-/
#guard_msgs (whitespace := lax) in
#check @Transcript.wire_extraction

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.wire_extraction

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.wire_count

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.honest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.honest_bound

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.Reference.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.Reference.nonvacuous

/-- info: 'Cryptix.CertiAkita.Quantum.Terminal.Prefix.unit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.Prefix.unit_bound
