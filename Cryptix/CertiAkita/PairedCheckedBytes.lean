import Cryptix.CertiAkita.PairedPublicBytes
import Cryptix.CertiAkita.PairedPublicCert

/-!
# Byte comparison for the checked APQ2 client

The certificate is closed and checked by the kernel. The executable
recomputes the shared setup pin and compares the canonical statement
prefix. Its result agrees with the full parser for every byte array.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes

open PublicFixture

/-- Read without materializing Lean's default indexing dictionary.
Its partial indexing method references the panic formatter. -/
def cell : List Fp128.F → Nat → Fp128.F
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => cell xs n

theorem cell_eq (xs : List Fp128.F) (i : Nat) :
    cell xs i = (xs[i]?).getD 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ n => rw [cell,ih,List.getElem?_cons_succ]

def publicGrid : Grid := Vector.ofFn fun k =>
  let r := Example.rows[k.val % 512]'(Nat.mod_lt _ (by decide))
  cell (cells r) (k.val / 512)

theorem publicGrid_eq : publicGrid = grid Example.rows := by
  simp only [publicGrid,grid,cell_eq]

def setup? : Option FirstFold.Setup :=
  (Fp128.setup? Fp128.seed).bind fun s =>
    if Disclosure.same (Fp128.commit s publicGrid) Example.commitment then some s else none

theorem setup_eq : setup? = Example.pin? := by
  rw [setup?,publicGrid_eq]
  rfl

def verify (bs : ByteArray) : Bool :=
  if bs.size ≥ 100000 then false else
    setup?.any fun s => Public.verifyBytes expected s context bs

attribute [local irreducible] Example.pin? Public.verifyFor Public.parse?

theorem verify_eq (bs : ByteArray) : verify bs = checked bs := by
  apply Bool.eq_iff_iff.mpr
  rw [verify,setup_eq]
  split
  · next h => rw [oversize bs h]
  · simp only [Option.any_eq_true,Public.verifyBytes_eq,checked_pin]

theorem allowed (bs : ByteArray) (ok : verify bs = true) :
    bs.size < 100000 ∧ ∃ s, Example.pin? = some s ∧
      Public.verifyFor expected s context bs = true := by
  rw [verify_eq] at ok
  have small : bs.size < 100000 := by
    by_cases h : 100000 ≤ bs.size
    · rw [oversize _ h] at ok; cases ok
    · exact Nat.lt_of_not_ge h
  exact ⟨small,(checked_pin bs).mp ok⟩

end Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes
