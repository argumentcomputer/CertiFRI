import CryptixProofs.CertiAkita.MeterCompileAPQ2
import CryptixProofs.CertiAkita.PairedPublicClaim

/-!
# Measured APQ2 inputs for the public and pinned security events

The packet implementation and its full reservation are supplied here.
The remaining code must implement the extraction body on every bounded
byte array, including all rejection paths, with the stated ordered log.
The matrix limit is a separate computational premise.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile.APQ2

open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

abbrev Strategy := Circuit Public.Domain Digest64 Register

def cost (B : Processor) (A : Strategy) : Cost :=
  ⟨A.tape.length + B.code.length + 2*B.width + 54948974,
    2*B.width + 16979928,A.calls + 100⟩

variable {s : FirstFold.Setup} {context : Digest64 → OuterGkr.Context}
  {table : Public.Resolver} (B : Processor) (A : Strategy)

def implementation (body : B.Realizes (Public.extract s context table)) :
    Realization Ports (packet cap) (Public.extract s context table) 100 :=
  realize B (Public.extract_cost s context table) body

theorem cost_eq (body : B.Realizes (Public.extract s context table)) :
    (implementation B body).cost A = cost B A :=
  bill B (Public.extract_cost s context table) body A

theorem public_at_64 (permit : Public.Statement → Bool)
    (body : B.Realizes (Public.extract s context table))
    (assigned : Public.Assigned permit s table) {ceiling : Cost}
    (fits : (cost B A).Fits ceiling) (range : A.calls + 101 ≤ 2^64)
    (paid : Matrix.Limit Ports s ceiling (235/256 * Pinned.target A.calls)) :
    A.probability Qrom.xor (Public.unsound permit s context (packet cap)) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128 :=
  Public.at_64 permit (implementation B body) A assigned
    ((cost_eq B A body).symm ▸ fits) range paid

theorem fixture_at_64 (body : B.Realizes (Public.extract s PublicFixture.context PublicFixture.table))
    (pin : Example.pin? = some s) {ceiling : Cost}
    (fits : (cost B A).Fits ceiling) (range : A.calls + 101 ≤ 2^64)
    (paid : Matrix.Limit Ports s ceiling (235/256 * Pinned.target A.calls)) :
    A.probability Qrom.xor (PublicFixture.failure (packet cap) s) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128 :=
  PublicFixture.conditional s (implementation B body) A pin
    ((cost_eq B A body).symm ▸ fits) range paid

end Cryptix.CertiAkita.Meter.Compile.APQ2
