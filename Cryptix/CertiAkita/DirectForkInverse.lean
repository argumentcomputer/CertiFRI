import Cryptix.CertiAkita.QuadProductCore
import Cryptix.CertiAkita.QuadShell

/-!
# Checked inverse of the signed challenge difference

In dimension 2n the product x(X) · x(−X) has only even powers.
Its even coefficients define the norm in dimension n. Inverting
this norm recursively takes eight steps for a 256-entry challenge.
The final product must equal the constant polynomial one.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F p)
open QuadShell (Challenge)

def delta (c d : Challenge) : Poly p 256 := fun i => c.get i - d.get i

def unitPoly (n : Nat) : Poly p n := fun i => if i.val = 0 then 1 else 0

def one : Poly p 256 := unitPoly 256

namespace Norm

variable {n : Nat}

def reflect (x : Poly p n) : Poly p n :=
  fun i => if i.val % 2 = 0 then x i else -x i

def evenPart (x : Poly p (n*2)) : Poly p n :=
  fun i => x ⟨2*i.val,by omega⟩

def expand (x : Poly p n) : Poly p (n*2) :=
  fun i => if i.val % 2 = 0 then x ⟨i.val/2,by omega⟩ else 0

def norm (x : Poly p (n*2)) : Poly p n :=
  evenPart (QuadProduct.multiply x (reflect x)).get

def candidate : (k : Nat) → Poly p (2^k) → Vector F (2^k)
  | 0, x => Vector.ofFn fun i => x i ^ (p-2)
  | k+1, x =>
    -- Materialize the norm product once before passing its even coefficients.
    let reflected := reflect x
    let product := QuadProduct.multiply x reflected
    let y := candidate k (evenPart (n:=2^k) product.get)
    QuadProduct.multiply reflected (expand y.get)

end Norm

def checked (x : Poly p 256) (k : Challenge) : Option Challenge :=
  if QuadProduct.multiply k.get x = Vector.ofFn one then some k else none

theorem checked_spec {x : Poly p 256} {v k : Challenge} (ok : checked x v = some k) :
    QuadProduct.multiply k.get x = Vector.ofFn one := by
  unfold checked at ok
  split at ok
  · next valid => exact Option.some.inj ok ▸ valid
  · cases ok

def inverse? (c d : Challenge) : Option Challenge :=
  checked (delta c d) (Norm.candidate 8 (delta c d))

theorem inverse_spec {c d k : Challenge} (ok : inverse? c d = some k) :
    QuadProduct.multiply k.get (delta c d) = Vector.ofFn one :=
  checked_spec (x:=delta c d) (v:=Norm.candidate 8 (delta c d)) ok

end Cryptix.CertiAkita.Direct.Fork
