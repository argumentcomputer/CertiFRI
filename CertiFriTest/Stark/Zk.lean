import CertiFriTest.Stark.ZkVector

/-!
# The `v6-zk` verifier on proofs made by multi-stark

Two of the vectors of `CertiFriTest/vectors/stark_zk`, checked when the package
is built: a one-circuit proof without a fixed trace (binary folding, constant
final polynomial), and a four-circuit proof with one circuit inactive, three
masked accumulators, mixed heights, grouped lookups, extension constraints,
4-ary folding and grinding. multi-stark's verifier accepts each, and rejects
each of the named tampers recorded in the file.

For each vector `checks` (`CertiFriTest/Stark/ZkVector.lean`) runs
`CertiFri.P3.verifyV6Zk`: the Lean seed, configuration and challenges are
multi-stark's, the honest proof is accepted, every tampered proof gets
multi-stark's verdict, and four further changed statements are rejected. The
Endpoint 1 profile vectors are larger and are run by the executable
`certifri-zk-diff`.

This is a test on a handful of proofs. Nothing is proved about the port.
-/

namespace CertiFriTest.Stark.Zk

private def single : String := include_str "../vectors/stark_zk/zk_single_small.json"
private def sparse : String := include_str "../vectors/stark_zk/zk_multi_sparse.json"

#guard checkText single
#guard checkText sparse

end CertiFriTest.Stark.Zk
