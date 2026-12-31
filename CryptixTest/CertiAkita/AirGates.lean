import Cryptix.CertiAkita.AirGates

/-!
# Ordering of the lifted Goldilocks equations

Check both canonical and malformed rows. A row with a noncanonical
pair of lookup cells can have zero arithmetic residuals.
-/

namespace CryptixTest.CertiAkita.AirGates

open Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.OuterGoldilocks
open Cryptix.CertiAkita.Fp128 Cryptix.CertiFRI.P3

private def agree (r : Row) : Bool :=
  let v := values r
  let lookup := (List.range 26).all fun i => inRange (v i).re && (v i).im == 0
  let zero := (gates v).all (· == 0)
  gates v == r.gates.map Ext.embed && (lookup && zero) == r.check &&
    v 30 == 0 && v 31 == 0

private def crossed := witness (Goldilocks.ofNat radix) (Goldilocks.ofNat radix)
private def maximum := witness (Goldilocks.ofNat (p-1)) (Goldilocks.ofNat (p-1))

#guard agree crossed && agree maximum && agree (witness 0 0)
#guard values maximum 26 == 1 && values maximum 27 == 1
#guard agree { maximum with x := { maximum.x with overflow := 0 } }
#guard agree { crossed with carry := Limb.ofNat 1 }
#guard agree { crossed with quotient := Word.ofNat 0 }

private def invalid : Row :=
  { crossed with x := { crossed.x with hi := ⟨fp (chunk+1), -1⟩ } }

#guard agree invalid && !invalid.check && (gates (values invalid)).all (· == 0)

-- Extension-field challenges must retain their imaginary component.
private def changed : Values := fun j => if j = 26 then Ext.u else values crossed j
#guard (gates changed)[0]? == some (Ext.embed 7 - Ext.u)

end CryptixTest.CertiAkita.AirGates
