import Cryptix.CertiFRI.P3.ZkLossChecks
import CryptixTest.CertiFRI.Stark.V6ZkSingle

namespace CryptixTest.CertiFRI.Stark.ZkLossChecks

open Cryptix.CertiFRI.P3.ZkSizeChecks CryptixTest.CertiFRI.Stark.V6ZkSingle

private def shape (f : Fixture) (trees fixedHeight : Nat) : Bool :=
  compactLossShapeBytes f.system f.proof trees fixedHeight

#guard shape threeCircuit8ary 19 31
#guard shape ultraCompact 19 31
#guard !shape threeCircuit 19 31
#guard !shape ultraCompact 20 31
#guard !shape ultraCompact 19 32
#guard !compactLossShapeBytes threeCircuit8ary.system ByteArray.empty 19 31

end CryptixTest.CertiFRI.Stark.ZkLossChecks
