import Cryptix.CertiAkita.Air

/-!
# Canonical binding of statement and commitment before the challenge hash

The trace arity, external anchor, public bus challenges and commitment
are all recoverable from the hash input. Public bus entries are absorbed
separately by the existing GKR root transcript.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr Cryptix.CertiBlake2b

def binding (n : Nat) (ctx : Context) (cm : Commitment) :=
  ctx.anchor.toBytes ++ le 1 n ++ ctx.alpha.encode ++ ctx.beta.encode ++ Fp128.encode cm

theorem bindTrace_eq (n : Nat) (ctx : Context) (cm : Commitment) :
    bindTrace n ctx cm =
      {ctx with anchor := hashWithPersonal commitDomain (binding n ctx cm)} := rfl

private theorem split {a b c d : ByteArray} (h : a ++ b = c ++ d) (len : a.size = c.size) :
    a = c ∧ b = d := by
  have head := ByteArray.append_inj_left h len
  rw [head,ByteArray.append_right_inj] at h
  exact ⟨head,h⟩

private theorem arity {n m : Nat} (hn : n ≤ 252) (hm : m ≤ 252) (e : le 1 n = le 1 m) :
    n = m := by
  have he : n.toUInt8 = m.toUInt8 := by
    have val (k : Nat) : (le 1 k)[0]? = some k.toUInt8 := by
      simp [le, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
      rfl
    exact Option.some.inj ((val n).symm.trans ((congrArg (fun b : ByteArray => b[0]?) e).trans (val m)))
  have eq := congrArg UInt8.toNat he
  simp only [UInt8.toNat_ofNat'] at eq
  omega

theorem binding_injective {n m : Nat} {x y : Context} {a b : Commitment}
    (hn : n ≤ 252) (hm : m ≤ 252) (h : binding n x a = binding m y b) :
    n = m ∧ x.anchor = y.anchor ∧ x.alpha = y.alpha ∧ x.beta = y.beta ∧ a = b := by
  simp only [binding, ByteArray.append_assoc] at h
  obtain ⟨ha,h⟩ := split h (by rw [Digest64.toBytes_size, Digest64.toBytes_size])
  obtain ⟨hl,h⟩ := split h (by rw [le_size, le_size])
  obtain ⟨hx,h⟩ := split h (by rw [Ext.encode_size, Ext.encode_size])
  obtain ⟨hy,hc⟩ := split h (by rw [Ext.encode_size, Ext.encode_size])
  exact ⟨arity hn hm hl, Digest64.toBytes_injective ha, Ext.encode_injective hx,
    Ext.encode_injective hy, Fp128.encode_injective a b hc⟩

end Cryptix.CertiAkita.OuterAir
