import CertiFri.MultiArity

/-!
# The fast 8-ary FRI parameters

`FriParams.compact400KBFast`, the third 8-ary preset of the downstream prover next to
`FriParams.compact400KBBalanced` and `FriParams.ultraCompact400KBZk` (`CertiFri/MultiArity.lean`):
the same blowup, arity and final polynomial, more queries and less query proof of work.
-/

namespace CertiFri.FriParams

/-- Fast 400KB multi-arity FRI parameters: blowup `16` (`logBlowup = 4`), up to 8-ary folding
(`maxLogArity = 3`), final polynomial length `256` (`logFinalPolyLen = 8`), `62` queries, no
commit-phase proof of work and a `24`-bit query proof of work. -/
def compact400KBFast : FriParams where
  logBlowup := 4
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 62
  commitPowBits := 0
  queryPowBits := 24

end CertiFri.FriParams
