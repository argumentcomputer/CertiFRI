import Cryptix.CertiFRI.Params
import Cryptix.CertiFRI.Bits
import Cryptix.CertiFRI.Field
import Cryptix.CertiFRI.Poly
import Cryptix.CertiFRI.Challenger
import Cryptix.CertiFRI.Mmcs
import Cryptix.CertiFRI.Merkle
import Cryptix.CertiFRI.Claims
import Cryptix.CertiFRI.Proof
import Cryptix.CertiFRI.Schedule
import Cryptix.CertiFRI.Shape
import Cryptix.CertiFRI.TensorBatching
import Cryptix.CertiFRI.Verifier
import Cryptix.CertiFRI.MultiArity
import Cryptix.CertiFRI.MultiArityFast
import Cryptix.CertiFRI.Pcs
import Cryptix.CertiFRI.Stark.Graph
import Cryptix.CertiFRI.Stark.Logup
import Cryptix.CertiFRI.Stark.System
import Cryptix.CertiFRI.Stark.Verifier
import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.Stark.PinnedWeak
import Cryptix.CertiFRI.Stark.VerifierWeak
import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.Stark.AdmissibleZk
import Cryptix.CertiFRI.Stark.QuotientFits
import Cryptix.CertiFRI.Stark.Statement
import Cryptix.CertiFRI.Stark.VerifierZk
import Cryptix.CertiFRI.Stark.ConstraintsPlain
import Cryptix.CertiFRI.Stark.LookupChannels
import Cryptix.CertiFRI.Stark.BalanceField
import Cryptix.CertiFRI.Stark.PrefixChannels
import Cryptix.CertiFRI.Stark.StatementExact

/-!
# Cryptix.CertiFRI

A FRI polynomial commitment verifier, written to be proved correct, and a
port of the multi-stark verifier that is built on it (`Cryptix/CertiFRI/Stark/`).

This package is the executable side. It depends on nothing beyond the Lean
toolchain. The mathematical model and the theorems that need Mathlib are in the
`Proofs/` package.
-/
