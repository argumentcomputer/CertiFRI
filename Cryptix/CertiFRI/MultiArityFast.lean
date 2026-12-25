import Cryptix.CertiFRI.MultiArity

/-!
# The fast 8-ary FRI parameters

`FriParams.compact400KBFast`, the third 8-ary preset of the downstream prover next to
`FriParams.compact400KBBalanced` and `FriParams.ultraCompact400KBZk`: the same blowup, arity and
final polynomial, more queries and less query proof of work.

The definition lives in `Cryptix/CertiFRI/MultiArity.lean`. Two lines of development added the same
definition (blowup `16`, up to 8-ary folding, final polynomial length `256`, `62` queries, no
commit-phase proof of work, a `24`-bit query proof of work), one here and one there; the
consolidation kept the one in `Cryptix/CertiFRI/MultiArity.lean`. This module still exists so that its
importers keep working.
-/
