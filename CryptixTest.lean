import CryptixTest.CertiAkita
import CryptixTest.CertiFRI
import CryptixTest.CertiFRI.ProverTests
import CryptixTest.CertiWHIR
import CryptixTest.CertiWHIR.ProverTests
import CryptixTest.Primitives
import CryptixTest.PqNistTests
import CryptixTest.CertiFndsaTests

/-!
# CryptixTest

Executable KATs, reference-vector checks, and negative controls for `Cryptix`.
They run during `lake build CryptixTest`: a failing `#guard` fails the build.
-/
