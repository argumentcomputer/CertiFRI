import Cryptix.CertiAkita.QuadField

/-!
# Two-coordinate ring packing for the registered quadratic basis

D = 4n. Each residue modulo n contributes one low and one high slot.
Their imaginary parts share two physical coefficient blocks. Recovery
uses exactly the two additions and the factor 1/2 of the Rust reader.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadRing

open QuadField (E F half)
abbrev Slots (n : Nat) := Fin n → E × E
abbrev Packed (n : Nat) := Fin 4 → Fin n → F

def psi {n : Nat} (v : Slots n) : Packed n := fun k i =>
  match k.val with
  | 0 => (v i).1.re
  | 1 => (v i).1.im + (v i).2.im
  | 2 => (v i).2.re
  | _ => (v i).2.im - (v i).1.im

def decode {n : Nat} (P : Packed n) : Slots n := fun i =>
  (⟨P 0 i,(P 1 i - P 3 i)*half⟩,⟨P 2 i,(P 1 i + P 3 i)*half⟩)

def dot {n : Nat} (V W : Slots n) : E :=
  (List.finRange n).foldl (fun z i => z + ((V i).1 * (W i).1 + (V i).2 * (W i).2)) 0

def recover {n : Nat} (P Q : Packed n) : E := dot (decode P) (decode Q)

end Cryptix.CertiAkita.QuadRing
