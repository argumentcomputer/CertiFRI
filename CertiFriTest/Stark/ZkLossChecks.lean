import CertiFriP3.ZkLossChecks
import CertiFriTest.Stark.V6ZkSingle

namespace CertiFriTest.Stark.ZkLossChecks

open CertiFri.P3.ZkSizeChecks CertiFriTest.Stark.V6ZkSingle

private def shape (f : Fixture) (trees fixedHeight : Nat) : Bool :=
  compactLossShapeBytes f.system f.proof trees fixedHeight

#guard shape threeCircuit8ary 19 31
#guard shape ultraCompact 19 31
#guard !shape threeCircuit 19 31
#guard !shape ultraCompact 20 31
#guard !shape ultraCompact 19 32
#guard !compactLossShapeBytes threeCircuit8ary.system ByteArray.empty 19 31

end CertiFriTest.Stark.ZkLossChecks
