import Ix.Cert.Akita.MatrixStdin
import CheckMatrixCertificate

/-!
# Single-input first-fold receipt

The parser fixes the key, original output digest and exact four
public sections. The same conditional security statement applies
to this target as to the seven-argument matrix request.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.MatrixStdin

open Cryptix.CertiAkita
open Cryptix.CertiWHIR (blake2bWhirOracle)
open LinkDigest (blake)

theorem receipt (stdin : ByteArray) (yes : verify stdin = true) :
    ∃ f x out k a, read? stdin = some f ∧ encode f = stdin ∧
      statement? f.mode f.key f.digest = some x ∧
      Certificate.Pinned f.mode f.key f.digest x ∧
      firstChallenge? f.mode f.key f.digest f.bytes.ctx f.bytes.cm f.bytes.air f.bytes.tail =
        some out ∧
      QuadFold.Run blake2bWhirOracle x f.bytes blake out k a ∧
      QuadFold.Supported blake blake2bWhirOracle x f.bytes out ∧
      QuadFold.Honest out k blake ∧ f.bytes.size < 100000 ∧
      out.air.root0 = QuadRoot.hash k ∧ out.challenge = QuadFold.seed out.statement ∧
      MatrixCertificate.Bound f.mode f.key f.digest := by
  obtain ⟨f,parsed,exactBytes,checked⟩ := accepted yes
  obtain ⟨x,out,k,a,fixed,pinned,issued,run,support,honest,cap,_,_,root,seed,_,bound⟩ :=
    MatrixCertificate.request_receipt f.mode f.key ⟨f.digest,f.bytes⟩ checked
  exact ⟨f,x,out,k,a,parsed,exactBytes,fixed,pinned,(bound.1 f.bytes).symm.trans issued,
    run,support,honest,cap,root,seed,bound⟩

end Ix.Cert.Akita.Wide.MatrixStdin
