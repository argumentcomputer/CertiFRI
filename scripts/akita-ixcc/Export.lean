import IxCC.Nat.Proof.LibEqns
import Cryptix.CertiAkita.OuterPinned

-- Keep the list default equations in both extracted environments.
theorem ep1GetDNil (α : Type) (i : Nat) (d : α) :
    @Eq α (@List.getD α (@List.nil α) i d) d := by
  simp [List.getD]

theorem ep1GetDZero (α : Type) (x : α) (xs : List α) (d : α) :
    @Eq α (@List.getD α (@List.cons α x xs) (nat_lit 0) d) x := by
  simp [List.getD]

-- Closed witness for the byte reader lambda domain.
def q2U8 : UInt8 := 0
