import CertiFri.Params
import CertiFri.Bits
import CertiFri.Field
import CertiFri.Poly
import CertiFri.Challenger
import CertiFri.Mmcs
import CertiFri.Merkle
import CertiFri.Claims
import CertiFri.Proof
import CertiFri.Schedule
import CertiFri.Shape
import CertiFri.TensorBatching
import CertiFri.Verifier
import CertiFri.MultiArity
import CertiFri.MultiArityFast
import CertiFri.Pcs
import CertiFri.Stark.Graph
import CertiFri.Stark.Logup
import CertiFri.Stark.System
import CertiFri.Stark.Verifier
import CertiFri.Stark.Pinned
import CertiFri.Stark.PinnedWeak
import CertiFri.Stark.VerifierWeak
import CertiFri.Stark.Admissible
import CertiFri.Stark.AdmissibleZk
import CertiFri.Stark.QuotientFits
import CertiFri.Stark.Statement
import CertiFri.Stark.VerifierZk
import CertiFri.Stark.ConstraintsPlain
import CertiFri.Stark.LookupChannels
import CertiFri.Stark.BalanceField
import CertiFri.Stark.PrefixChannels
import CertiFri.Stark.StatementExact

/-!
# CertiFri

A FRI polynomial commitment verifier, written to be proved correct, and a
port of the multi-stark verifier that is built on it (`CertiFri/Stark/`).

This package is the executable side. It depends on nothing beyond the Lean
toolchain. The mathematical model and the theorems that need Mathlib are in the
`Proofs/` package.
-/
