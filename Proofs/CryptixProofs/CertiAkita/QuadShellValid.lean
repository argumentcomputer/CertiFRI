import CryptixProofs.CertiAkita.QuadShellTransfer

/-! # Signed-unit decoder at the chosen dimension and slot width -/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell

open Cryptix.CertiBlake2b (Digest64)
open QuadField (F scalar)
open Cryptix.CertiFRI.Oracle (Balanced FractionLE)
set_option exponentiation.threshold 512


attribute [local irreducible] Fp128.UnitShell.decode Fp128.UnitShell.encode
  Fp128.UnitShell.capacity Fp128.Sparse.choose

theorem fit : 2^267 ≤ Fp128.UnitShell.capacity 256 64 := capacity .d256

theorem decode_valid (x : Slot) : Valid (decode x) :=
  ⟨(transfer .d256 x).1,(transfer .d256 x).2.1⟩

theorem draw_valid (d : Digest64) : Valid (draw d) := decode_valid _

theorem weight (d : Digest64) : ((draw d).toList.filter isUnit).length = 64 :=
  (draw_valid d).1

theorem recover (x : Slot) :
    (decode x).map original = Fp128.UnitShell.decode 256 64 267 x :=
  (transfer .d256 x).2.2

theorem encode_decode (x : Slot) : encode (decode x) = x.val := by
  rw [encode,recover]
  exact transfer_encode .d256 x

theorem encode_draw (d : Digest64) : encode (draw d) = (slot d).val :=
  encode_decode _

theorem decode_injective : Function.Injective decode := by
  intro x y eq
  apply Fin.ext
  rw [← encode_decode x,← encode_decode y,eq]

theorem draw_eq_iff (d e : Digest64) : draw d = draw e ↔ slot d = slot e :=
  decode_injective.eq_iff

theorem Valid.coeff {v : Challenge} (ok : Valid v) (i : Fin 256) :
    v.get i = 0 ∨ v.get i = 1 ∨ v.get i = -1 := by
  have mem : v.get i ∈ v.toList :=
    Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
  have hit := List.all_eq_true.mp ok.2 _ mem
  simpa only [allowed,isUnit,Bool.or_eq_true,beq_iff_eq] using hit

theorem coeff_bound (d : Digest64) (i : Fin 256) :
    (scalar ((draw d).get i)).valMinAbs.natAbs ≤ 1 := by
  rcases (draw_valid d).coeff i with h|h|h <;> rw [h] <;> decide +kernel

end Cryptix.CertiAkita.QuadShell
