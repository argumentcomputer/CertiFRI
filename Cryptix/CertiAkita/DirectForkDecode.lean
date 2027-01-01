import Cryptix.CertiAkita.DirectOpeningV1
import Cryptix.CertiAkita.QuadSuccessorRadix

/-!
# Direct response decoding and live column reassembly

The source response uses three signed radix-65536 words per
coefficient. Read each word from its four nibbles on demand.
The carried response instead uses five radix-16 nibbles directly.
Reassembly visits the live prefix in block, position, coefficient
order and returns an empty array if the requested length exceeds
the supplied grid.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F p)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (part project)

def response₁ (a : Profile) (u : Array F) : Columns 1024 (8*a.width) :=
  fun i k => Gadget.decode (Fin.ofNat p 65536) 3 fun j =>
    project (part u ((3*i.val+j)*1024+k.val))

def response₂ (u : Array F) : Columns 1024 1024 :=
  fun i k => Gadget.decode (Fin.ofNat p 16) 5 fun j =>
    u.getD ((5*i.val+j)*1024+k.val) 0

/-- Eight successive columns are the balanced planes of one position. -/
def joinPlanes {m : Nat} (x : Columns 1024 (8*m)) : Columns 1024 m :=
  fun i k => Gadget.decode (Fin.ofNat p 65536) 8 fun j =>
    if h : j < 8 then x ⟨8*i.val+j,by omega⟩ k else 0

def flatAt {n m : Nat} (xs : Fin n → Columns 1024 m) (t : Fin (n*m*1024)) : F :=
  have bound : t.val/1024 < n*m := by omega
  have pos : 0 < m := Nat.pos_of_ne_zero fun h => by
    have z : n*m = 0 := by rw [h,Nat.mul_zero]
    omega
  xs ⟨t.val/1024/m,(Nat.div_lt_iff_lt_mul pos).mpr bound⟩
    ⟨t.val/1024%m,Nat.mod_lt _ pos⟩ ⟨t.val%1024,by omega⟩

def flatten (n m len : Nat) (xs : Fin n → Columns 1024 m) : Array F :=
  if fit : len ≤ n*m*1024 then
    Array.ofFn fun i : Fin len => flatAt xs (i.castLE fit)
  else #[]

def reassemble (a : Profile) (live : Nat)
    (xs : Fin a.width → Columns 1024 (8*a.width)) : Array F :=
  flatten a.width a.width live fun b => joinPlanes (xs b)

end Cryptix.CertiAkita.Direct.Fork
