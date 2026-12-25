import Cryptix.CertiFRI.P3.WireZk
import CryptixProofs.CertiFRI.P3.KeyCanonical

/-!
# The hiding key decoder is canonical

The counterpart of `P3/KeyCanonical.lean` for the hiding key: every byte string `decodeZkKey`
accepts is the encoding of the hiding key it decodes to, so two byte strings that decode to the
same hiding key are equal.

* `encodeZkKey_of_decodeZkKey`: `decodeZkKey b = some k → encodeZkKey k = b`.
* `decodeZkKey_injective`: `decodeZkKey a = some k → decodeZkKey b = some k → a = b`.

The hiding key has no stage-1 pinning field: its decoder sets the flag to `false` and its encoder
does not write it; every other field is read as in the key layout, so the argument of
`P3/KeyCanonical.lean` (`Reads` for each field) applies unchanged.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

theorem zkKeyParams_reads : Reads zkKeyParams (fun x => encZkKeyParams x.1 x.2.1 x.2.2) := by
  intro bs x rest h
  replace h := bind_eq_some_inv h
  obtain ⟨a1, m1, h1, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a2, m2, h2, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a3, m3, h3, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a4, m4, h4, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a5, m5, h5, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a6, m6, h6, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a7, m7, h7, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a8, m8, h8, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨a9, m9, h9, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  obtain ⟨-, e1⟩ := u16_reads h1
  obtain ⟨-, e2⟩ := u16_reads h2
  obtain ⟨-, e3⟩ := u16_reads h3
  obtain ⟨-, e4⟩ := u16_reads h4
  obtain ⟨-, e5⟩ := u16_reads h5
  obtain ⟨-, e6⟩ := u16_reads h6
  obtain ⟨-, e7⟩ := u16_reads h7
  obtain ⟨-, e8⟩ := u16_reads h8
  obtain ⟨-, e9⟩ := u16_reads h9
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [encZkKeyParams, List.append_assoc]

theorem zkKey_reads : Reads zkKey encZkKey := by
  intro bs x rest h
  replace h := bind_eq_some_inv h
  obtain ⟨ver, m1, h1, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨u1, m1', g1, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨ext, m2, h2, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨u2, m2', g2, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨bat, m3, h3, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨u3, m3', g3, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨vkd, m4, h4, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨⟨par, width, mld⟩, m5, h5, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨n, m6, h6, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨cs, m7, h7, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨cm, m8, h8, h⟩ := h
  replace h := bind_eq_some_inv h
  obtain ⟨idx, m9, h9, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  obtain ⟨c1, r1⟩ := ensure_eq_some_inv g1
  obtain ⟨c2, r2⟩ := ensure_eq_some_inv g2
  obtain ⟨c3, r3⟩ := ensure_eq_some_inv g3
  simp only [beq_iff_eq] at c1 c2 c3
  simp only at r1 r2 r3
  subst c1 c2 c3 r1 r2 r3
  obtain ⟨-, e1⟩ := u16_reads h1
  obtain ⟨-, e2⟩ := u16_reads h2
  obtain ⟨-, e3⟩ := u16_reads h3
  have e4 := digest_reads h4
  have e5 := zkKeyParams_reads h5
  obtain ⟨-, e6⟩ := u16_reads h6
  obtain ⟨s7, e7⟩ := many_reads keyCircuit_reads h7
  have e8 := keyCommit_reads h8
  obtain ⟨-, e9⟩ := many_reads prepIndex_reads h9
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [encZkKey, s7, List.append_assoc]

/-- **Every byte string the hiding key decoder accepts is the encoding of its key.** -/
theorem encodeZkKey_of_run {b : ByteArray} {k : ZkKey} (h : run zkKey b = some k) :
    encodeZkKey k = b :=
  run_reads zkKey_reads h

/-- **`decodeZkKey` is canonical**: the bytes it accepts are the encoding of the hiding key it
returns. -/
theorem encodeZkKey_of_decodeZkKey {b : ByteArray} {k : ZkKey} (h : decodeZkKey b = some k) :
    encodeZkKey k = b := by
  unfold decodeZkKey at h
  split at h
  · rename_i k' hk
    split at h
    · cases h; exact encodeZkKey_of_run hk
    · cases h
  · cases h

/-- Two byte strings that decode to the same hiding key are equal. -/
theorem decodeZkKey_injective {a b : ByteArray} {k : ZkKey} (ha : decodeZkKey a = some k)
    (hb : decodeZkKey b = some k) : a = b :=
  (encodeZkKey_of_decodeZkKey ha).symm.trans (encodeZkKey_of_decodeZkKey hb)

end Cryptix.CertiFRI.P3.Wire
