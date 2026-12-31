import CryptixProofs.CertiAkita.ReferenceWitness
import CryptixProofs.CertiAkita.TerminalInverse

/-!
# Automatic terminal extraction on the accepted reference frame

The terminal statement comes from replaying the reference opening.
The solver and the reference witness use different sign choices, so the
comparison is on their recovered source blocks.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

theorem solve_example :
    ∃ o, TerminalExtract.autoSolve? terminal = some o ∧
      TerminalExtract.WeakOpening terminal o ∧ o.source = witness.source := by
  have unit : ∃ inv : R modulus, inv * TerminalExtract.determinant terminal = ⟨1,0⟩ :=
    ⟨_, terminal_unit⟩
  have solved := TerminalExtract.autoSolve_complete terminal prime (by decide) unit
    ⟨witness, witness_valid⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp solved
  refine ⟨o, ho, TerminalExtract.autoSolve_sound terminal ho, ?_⟩
  exact TerminalExtract.solve_source_eq terminal (Fin.ofNat modulus ((modulus+1)/2)) _
    (TerminalExtract.inverse_mul prime _ unit) ho witness_valid

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
