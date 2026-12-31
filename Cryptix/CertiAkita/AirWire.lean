import Cryptix.CertiAkita.Air

/-!
# Canonical packet boundaries for the outer AIR

The arity fixes all five byte regions. The first three remain opaque
until their respective replay checks. Every target coordinate must
already be a canonical field element at the packet boundary.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr

theorem Packet.encode_size (p : Packet) (n : Nat)
    (tree : p.tree.size = V2.byteSize (n+5))
    (nonces : p.nonces.size = 4*(n+1))
    (rounds : p.rounds.size = n*OuterRound.Stage.air.size) :
    p.encode.size = byteSize n := by
  simp only [Packet.encode, ByteArray.size_append, tree, nonces, rounds, Ext.encodeList_size,
    p.width, p.nonce.property, byteSize]

private theorem fields (n : Nat) (b : ByteArray) (p : Packet) :
    let a := V2.byteSize (n+5)
    let r := a + 4*(n+1)
    let c := r + n*OuterRound.Stage.air.size
    parse? n b = some p ↔
      n ≤ 252 ∧ b.size = byteSize n ∧
      b.extract 0 a = p.tree ∧ b.extract a r = p.nonces ∧ b.extract r c = p.rounds ∧
      b.extract c (c+32*32) = Ext.encodeList p.targets ∧
      b.extract (c+32*32) (c+32*32+4) = p.nonce.val := by
  intro a r c
  constructor
  · intro h
    unfold parse? at h
    split at h
    · cases h
    next hn =>
      split at h
      · cases h
      next len =>
        obtain ⟨ts,read,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨last,nonce,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
          exact ⟨by omega, by simpa using len, rfl, rfl, rfl,
            ((Ext.readList_iff ..).mp read).2, (V2.nonce_iff ..).mp nonce⟩
        · cases h
  · rintro ⟨hn,len,ht,hns,hr,hs,last⟩
    have read := (Ext.readList_iff b c 32 p.targets).mpr ⟨p.width,hs⟩
    have nonce := (V2.nonce_iff b (c+32*32) p.nonce).mpr last
    dsimp only [c, r, a] at read nonce ht hns hr
    simp only [parse?, Nat.not_lt.mpr hn, len, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, read, nonce, bind, Option.bind_some, ht, hns, hr, dite_eq_left p.width, pure]

private theorem split_at (b : ByteArray) (i j : Nat) (x y : ByteArray)
    (le : i ≤ j) (fits : j ≤ b.size) (size : x.size = i) :
    b.extract 0 j = x ++ y ↔ b.extract 0 i = x ∧ b.extract i j = y := by
  rw [ByteArray.extract_eq_extract_append_extract i (Nat.zero_le _) le]
  constructor
  · intro h
    have hx := ByteArray.append_inj_left h (by rw [ByteArray.size_extract, size]; omega)
    rw [hx, ByteArray.append_right_inj] at h
    exact ⟨hx,h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Successful parsing requires exact widths and exactly the canonical
encoding, so it rules out both trailing data and noncanonical residues. -/
theorem parse_iff (n : Nat) (b : ByteArray) (p : Packet) :
    parse? n b = some p ↔
      n ≤ 252 ∧ p.tree.size = V2.byteSize (n+5) ∧ p.nonces.size = 4*(n+1) ∧
      p.rounds.size = n*OuterRound.Stage.air.size ∧ b = p.encode := by
  let a := V2.byteSize (n+5)
  let r := a + 4*(n+1)
  let c := r + n*OuterRound.Stage.air.size
  have eq (ht : p.tree.size = a) (hn : p.nonces.size = 4*(n+1))
      (hr : p.rounds.size = n*OuterRound.Stage.air.size) (len : b.size = c+32*32+4) :
      b = p.encode ↔
        (((b.extract 0 a = p.tree ∧ b.extract a r = p.nonces) ∧ b.extract r c = p.rounds) ∧
          b.extract c (c+32*32) = Ext.encodeList p.targets) ∧
          b.extract (c+32*32) (c+32*32+4) = p.nonce.val := by
    have h₁ : (p.tree ++ p.nonces).size = r := by rw [ByteArray.size_append, ht, hn]
    have h₂ : (p.tree ++ p.nonces ++ p.rounds).size = c := by
      rw [ByteArray.size_append, h₁, hr]
    have h₃ : (p.tree ++ p.nonces ++ p.rounds ++ Ext.encodeList p.targets).size = c+32*32 := by
      rw [ByteArray.size_append, h₂, Ext.encodeList_size, p.width]
    have ar : a ≤ r := Nat.le_add_right _ _
    have rc : r ≤ c := Nat.le_add_right _ _
    unfold Packet.encode
    conv => lhs; lhs; rw [← ByteArray.extract_zero_size (b := b),len]
    rw [split_at _ _ _ _ _ (by omega) (by omega) h₃, split_at _ _ _ _ _ (by omega) (by omega) h₂,
      split_at _ _ _ _ _ rc (by omega) h₁, split_at _ _ _ _ _ ar (by omega) ht]
  have parts := fields n b p
  dsimp only at parts
  rw [parts]
  constructor
  · rintro ⟨bound,len,ht,hn,hr,hs,last⟩
    change b.size = c+32*32+4 at len
    have ar : a ≤ r := Nat.le_add_right _ _
    have rc : r ≤ c := Nat.le_add_right _ _
    have st : p.tree.size = a := by
      rw [← ht, ByteArray.size_extract]
      omega
    have sn : p.nonces.size = 4*(n+1) := by
      rw [← hn, ByteArray.size_extract]
      omega
    have sr : p.rounds.size = n*OuterRound.Stage.air.size := by
      rw [← hr, ByteArray.size_extract]
      omega
    exact ⟨bound,st,sn,sr,(eq st sn sr len).mpr ⟨⟨⟨⟨ht,hn⟩,hr⟩,hs⟩,last⟩⟩
  · rintro ⟨bound,ht,hn,hr,h⟩
    have len : b.size = byteSize n := (congrArg ByteArray.size h).trans (p.encode_size n ht hn hr)
    obtain ⟨⟨⟨⟨tree,nonces⟩,rounds⟩,targets⟩,last⟩ := (eq ht hn hr len).mp h
    exact ⟨bound,len,tree,nonces,rounds,targets,last⟩

theorem parse_size (n : Nat) (b : ByteArray) (p : Packet) (h : parse? n b = some p) :
    b.size = byteSize n :=
  ((fields n b p).mp h).2.1

theorem parse_encode (n : Nat) (p : Packet) (bound : n ≤ 252)
    (tree : p.tree.size = V2.byteSize (n+5))
    (nonces : p.nonces.size = 4*(n+1))
    (rounds : p.rounds.size = n*OuterRound.Stage.air.size) :
    parse? n p.encode = some p :=
  (parse_iff ..).mpr ⟨bound,tree,nonces,rounds,rfl⟩

theorem encode_parse {n : Nat} {b : ByteArray} {p : Packet} (h : parse? n b = some p) :
    p.encode = b := ((parse_iff ..).mp h).2.2.2.2.symm

end Cryptix.CertiAkita.OuterAir
