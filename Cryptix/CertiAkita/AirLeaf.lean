import Cryptix.CertiAkita.AirMle
import Cryptix.CertiAkita.OuterGkrProver

/-!
# Outer AIR LogUp leaves

Five high bits address the column. Each of the first 26 columns
contributes one positive tag-16 interaction per row. The other six
slots use the empty rational leaf. Within a column, the low bits
address rows in the same order as the packed trace.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterLogUp

def slot (j : Nat) (x : Ext) : List Entry :=
  if j < 26 then [⟨1,16,[x]⟩] else []

def groups (n : Nat) (t : Trace) : Array (List Entry) :=
  Array.ofFn (n := 2^(n+5)) fun i => slot (i.val / 2^n) (packed n t i.val)

@[simp] theorem groups_size (n : Nat) (t : Trace) : (groups n t).size = 2^(n+5) :=
  Array.size_ofFn

/-- The AIR uses 32 row evaluations to recover the numerator and
denominator at the final GKR column point. -/
def leaf (ctx : OuterGkr.Context) (col : List Ext) (v : Values) : Node :=
  OuterGkr.evaluate col (fun j => group ctx.alpha ctx.beta (slot j (v j)))

end Cryptix.CertiAkita.OuterAir
