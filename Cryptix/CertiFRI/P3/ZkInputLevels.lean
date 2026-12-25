import Cryptix.CertiFRI.P3.ZkConcreteChecks

/-!
# Runnable check of the levels of the batches other than the fixed batch

The model rolls layer `h` in at round `h` and nothing past the last layer `R`. The matrices of the
traces, the lookup traces and the quotients of the active circuits have the log degree of their
circuit's layer plus one; so do the boundary mask (the smallest log trace height) and the
randomizer (the largest), when the log trace heights are those of the active circuits.
`inAtLayersB` checks that every matrix of every batch but the fixed batch `3` has the log degree
of a layer plus one; with the layers at rounds, none of them is then opened past round `R`.

The soundness of the check is in `Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingAlgOfLevelW.lean`. Nothing
is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkInputLevels

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks

/-- **Every matrix of a batch other than `3` has the log degree of a layer plus one.** -/
def inAtLayersB (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat) : Bool :=
  (List.range (logDegs sys active ld).length).all fun b =>
    b == 3 || ((logDegs sys active ld).getD b []).all fun d =>
      (layers active ld).any fun l => l + 1 == d

end Cryptix.CertiFRI.P3.ZkInputLevels
