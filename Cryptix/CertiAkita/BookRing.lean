import Cryptix.CertiAkita.Fp128

/-!
# Checked recovery in the direct 64-coefficient ring

For an even dimension, write x as a(X²) + X b(X²). Its norm in the
half-sized ring is a² − Y b². This constructs a candidate inverse
in six steps. The verifier independently checks the product with
the challenge and the completed fold equation using the verified
negacyclic product.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookRing
open Fp128 (F q)

def poly (d : Nat) (x : Array F) : Poly q d :=
  fun i => x.getD i.val 0

def table (d : Nat) (f : Fin d → F) := Array.ofFn f

def mul (d : Nat) (a b : Array F) : Array F :=
  let z := Poly.Packed.encode (poly d a) * Poly.Packed.encode (poly d b)
  table d (Poly.Packed.residue q d z)

theorem mul_eq (d : Nat) (a b : Array F) :
    mul d a b = Array.ofFn (Poly.mul (poly d a) (poly d b)) := by
  rw [mul,table,Poly.Packed.residue_correct]

def inv : Nat → Array F → Array F
  | 0, v => #[(v.getD 0 0) ^ (q-2)]
  | k+1, v =>
    let n := 2^k
    let a := table n (fun i => v.getD (2*i.val) 0)
    let b := table n (fun i => v.getD (2*i.val+1) 0)
    let aa := mul n a a
    let bb := mul n b b
    let norm := table n fun i =>
      aa.getD i.val 0 - (if i.val = 0 then -bb.getD (n-1) 0 else bb.getD (i.val-1) 0)
    let h := inv k norm
    let ah := mul n a h
    let bh := mul n b h
    table (2*n) fun i =>
      if i.val % 2 = 0 then ah.getD (i.val/2) 0 else -bh.getD (i.val/2) 0

def one := table 64 fun i => if i.val = 0 then 1 else 0

def add (x y : Array F) := table 64 fun i => x.getD i.val 0 + y.getD i.val 0
def sub (x y : Array F) := table 64 fun i => x.getD i.val 0 - y.getD i.val 0

def unit (c v : Array F) :=
  decide (c.size = 64 ∧ v.size = 64 ∧ mul 64 c v = one)

def inverse? (c : Array F) := (some (inv 6 c)).filter (unit c)

theorem inverse_spec {c v : Array F} (ok : inverse? c = some v) :
    c.size = 64 ∧ v.size = 64 ∧
    Array.ofFn (Poly.mul (poly 64 c) (poly 64 v)) = one := by
  have good : unit c v = true := (Option.filter_eq_some_iff.mp ok).2
  rw [unit,decide_eq_true_eq] at good
  rw [←mul_eq]
  exact good

def solves (c before target last : Array F) :=
  decide (last.size = 64 ∧ add before (mul 64 c last) = target)

def recover? (c inverse before target : Array F) :=
  (some (mul 64 inverse (sub target before))).filter (solves c before target)

theorem recover_spec {c v before target last : Array F}
    (ok : recover? c v before target = some last) :
    last.size = 64 ∧
    add before (Array.ofFn (Poly.mul (poly 64 c) (poly 64 last))) = target := by
  have good : solves c before target last = true := (Option.filter_eq_some_iff.mp ok).2
  rw [solves,decide_eq_true_eq] at good
  rw [←mul_eq]
  exact good

end Cryptix.CertiAkita.BookRing
