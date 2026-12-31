import Cryptix.CertiAkita.AirGates
import Cryptix.CertiAkita.AirLeaf
import Cryptix.CertiAkita.AirKey

/-!
# Simultaneous reduction of the GKR leaf and arithmetic gates

The first two powers of the mixing scalar carry the numerator and
denominator. The next fourteen powers carry the row gate residuals.
The equality polynomials select the original GKR row point and the
fresh AIR test point respectively.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterLogUp

variable {n : Nat}

@[simp] theorem Head.z_length (h : Head n) : h.z.length = n := by
  simp [z, h.size]

@[simp] theorem Head.col_length (h : Head n) : h.col.length = 5 := by
  simp [col, h.size]

@[simp] theorem Head.point (h : Head n) : h.z ++ h.col = h.state.point :=
  List.take_append_drop _ _

def gateColumn (t : Trace) (j i : Nat) := (gates (fun k => t k i))[j]?.getD 0

def residual (ys : List Ext) (t : Trace) :=
  (List.range 14).map fun j => eval ys (gateColumn t j)

def combine (ctx : OuterGkr.Context) (h : Head n) (ys : List Ext) (lam : Ext)
    (p : List Ext) (v : Values) :=
  OuterGkr.equality h.z p * mix lam (leaf ctx h.col v) +
    OuterGkr.equality ys p * (lam * lam * OuterRound.horner lam (gates v))

def summand (ctx : OuterGkr.Context) (h : Head n) (ys : List Ext) (lam : Ext)
    (t : Trace) (p : List Ext) := combine ctx h ys lam p (row p t)

end Cryptix.CertiAkita.OuterAir
