import Init

/-!
# Byte-array equality equation for the matrix verifier

The source-level decision for equality of two byte arrays inspects
the underlying array representation. Use Boolean byte comparison
and prove it gives the very same decision for every pair of inputs.
The compiler still checks the equation in the exported environment.
-/

set_option autoImplicit false
namespace IxMatrixEquations

def bytesEq (a b : ByteArray) : Decidable (a = b) :=
  decidable_of_iff ((a == b) = true) beq_iff_eq

theorem ByteArray_decEq (a b : ByteArray) :
    ByteArray.decEq a b = bytesEq a b :=
  Subsingleton.elim _ _

end IxMatrixEquations
