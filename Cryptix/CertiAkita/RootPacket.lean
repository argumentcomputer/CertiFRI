import Cryptix.CertiAkita.TerminalPacket
import Cryptix.CertiAkita.FoldExtract

/-!
# Experimental disclosing root packet

The four ASCII bytes AKR1 precede an ordinary canonical opening. Then
come `k` root response vectors, in slot order, each with `2 * p.n`
ring elements. Adjacent coordinates share one terminal-pair encoding.
The trusted parameters fix both dimensions, including empty dimensions.
The header belongs only to this experiment and has no Ix tag allocation.
-/

namespace Cryptix.CertiAkita.RootPacket

abbrev Packet {q : Nat} (p : Params q) (k : Nat) :=
  Opening q × (Fin k → FoldExtract.Response p)

def header := ByteArray.mk #[0x41, 0x4b, 0x52, 0x31]

theorem header_size : header.size = 4 := rfl

section Index

variable {k n : Nat}

private def index (i : Fin k) (j : Fin n) : Fin (k*n) :=
  ⟨n*i.val + j.val, by
    rw [Nat.mul_comm k n]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩

/-- An inhabitant of the combined index type implies a positive row
width. No division or lookup occurs when either dimension is zero. -/
private def splitIndex (t : Fin (k*n)) : Fin k × Fin n :=
  have hn : 0 < n := by
    cases n with
    | zero => have ht := t.isLt; simp at ht
    | succ m => exact Nat.succ_pos m
  (⟨t.val/n, (Nat.div_lt_iff_lt_mul hn).mpr t.isLt⟩, ⟨t.val%n, Nat.mod_lt _ hn⟩)

private theorem split_index (i : Fin k) (j : Fin n) : splitIndex (index i j) = (i,j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (n*i.val+j.val)/n = i.val
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · change (n*i.val+j.val)%n = j.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem index_split (t : Fin (k*n)) : index (splitIndex t).1 (splitIndex t).2 = t :=
  Fin.ext (Nat.div_add_mod t.val n)

end Index

section Vectors

variable {q : Nat} (p : Params q) (k : Nat)

private def even (j : Fin p.n) : Fin p.width :=
  ⟨2*j.val, by unfold Params.width; omega⟩

private def odd (j : Fin p.n) : Fin p.width :=
  ⟨2*j.val+1, by unfold Params.width; omega⟩

private def half (c : Fin p.width) : Fin p.n :=
  ⟨c.val/2, by have := c.isLt; unfold Params.width at this; omega⟩

private def pairs (zs : Fin k → FoldExtract.Response p)
    (t : Fin (k*p.n)) : TerminalExtract.Response q :=
  let ij := splitIndex t
  let row := zs ij.1
  (row (even p ij.2), row (odd p ij.2))

private def vectors (zs : Fin (k*p.n) → TerminalExtract.Response q)
    (i : Fin k) (c : Fin p.width) : R q :=
  let pair := zs (index i (half p c))
  if c.val % 2 = 0 then pair.1 else pair.2

private theorem vectors_pairs (zs : Fin k → FoldExtract.Response p) :
    vectors p k (pairs p k zs) = zs := by
  funext i c
  simp only [vectors, pairs, split_index]
  split <;> apply congrArg (zs i) <;> apply Fin.ext <;> simp only [even, odd, half] <;> omega

private theorem pairs_vectors (zs : Fin (k*p.n) → TerminalExtract.Response q) :
    pairs p k (vectors p k zs) = zs := by
  have he (j : Fin p.n) : half p (even p j) = j := by
    apply Fin.ext; simp [half, even]
  have ho (j : Fin p.n) : half p (odd p j) = j := by
    apply Fin.ext; simp only [half, odd]; omega
  have ez (j : Fin p.n) : (even p j).val % 2 = 0 := by simp [even]
  have onz (j : Fin p.n) : (odd p j).val % 2 ≠ 0 := by simp only [odd]; omega
  funext t
  simp only [pairs, vectors, he, ho, index_split, ez, onz, ↓reduceIte]

private def pack (a : Packet p k) : TerminalPacket.Packet q (k*p.n) :=
  (a.1, pairs p k a.2)

private def unpack (a : TerminalPacket.Packet q (k*p.n)) : Packet p k :=
  (a.1, vectors p k a.2)

private theorem unpack_pack (a : Packet p k) : unpack p k (pack p k a) = a := by
  simp only [unpack, pack, vectors_pairs]

private theorem pack_unpack (a : TerminalPacket.Packet q (k*p.n)) : pack p k (unpack p k a) = a := by
  simp only [unpack, pack, pairs_vectors]

def extraBytes (zs : Fin k → FoldExtract.Response p) : ByteArray :=
  TerminalPacket.extraBytes (k*p.n) (pairs p k zs)

theorem extra_size (zs : Fin k → FoldExtract.Response p) :
    (extraBytes p k zs).size = k * p.width * 2 * Wire.scalarWidth q := by
  rw [extraBytes, TerminalPacket.extra_size, Params.width]
  grind

end Vectors

variable {q : Nat} (p : Params q) (tries k : Nat)

def byteSize := 4 + TerminalPacket.byteSize p tries (k*p.n)

theorem byteSize_eq {σ : Type} (p : Params q) (o : Oracle q σ) (k : Nat) :
    byteSize p o.tries k =
      4 + Wire.openingSize p o + k * p.width * 2 * Wire.scalarWidth q := by
  rw [byteSize, TerminalPacket.byteSize_eq p o, Params.width]
  grind

/-- Extract just the original opening, skipping the experimental header. -/
def «prefix» (bytes : ByteArray) : ByteArray :=
  bytes.extract 4 (4 + TerminalPacket.prefixSize p tries)

private def body (bytes : ByteArray) := bytes.extract 4 bytes.size

private theorem head_append (bs : ByteArray) :
    (header ++ bs).extract 0 4 = header := by
  rw [← header_size, ByteArray.extract_append, ByteArray.extract_zero_size,
    Nat.zero_sub, Nat.sub_self, ByteArray.extract_same, ByteArray.append_empty]

private theorem body_append (bs : ByteArray) : body (header ++ bs) = bs := by
  rw [body, ← header_size, ByteArray.size_append, ByteArray.extract_append,
    Nat.sub_self, Nat.add_sub_cancel_left, ByteArray.extract_zero_size,
    ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right _ _), ByteArray.empty_append]

private theorem restore_header (bytes : ByteArray) (hs : 4 ≤ bytes.size)
    (hh : bytes.extract 0 4 = header) :
    header ++ body bytes = bytes := by
  rw [body, ← hh, ByteArray.extract_append_extract, Nat.max_eq_right hs]
  exact ByteArray.extract_zero_size

variable [NeZero q]

def encode? (packet : Packet p k) : Option ByteArray :=
  (TerminalPacket.encode? p tries (k*p.n) (pack p k packet)).map (header ++ ·)

/-- Check the exact size and domain before parsing the opening and pairs. -/
def decode? (bytes : ByteArray) : Option (Packet p k) :=
  if bytes.size = byteSize p tries k ∧ bytes.extract 0 4 = header then
    (TerminalPacket.decode? p tries (k*p.n) (body bytes)).map (unpack p k)
  else none

theorem encode_append {σ : Type} (p : Params q) (o : Oracle q σ) (k : Nat) (a : Opening q)
    (zs : Fin k → FoldExtract.Response p) (bs : ByteArray)
    (h : Wire.encodeOpening p o a = some bs) :
    encode? p o.tries k (a,zs) = some (header ++ (bs ++ extraBytes p k zs)) := by
  rw [encode?, pack, TerminalPacket.encode_append p o _ a (pairs p k zs) bs h]
  rfl

theorem encode_size (packet : Packet p k) (bytes : ByteArray)
    (h : encode? p tries k packet = some bytes) : bytes.size = byteSize p tries k := by
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ByteArray.size_append, header_size, TerminalPacket.encode_size _ _ _ _ _ hb]
  rfl

theorem decode_wrong_size (bytes : ByteArray) (h : bytes.size ≠ byteSize p tries k) :
    decode? p tries k bytes = none := by
  rw [decode?, ite_eq_right (fun g => h g.1)]

theorem decode_wrong_header (bytes : ByteArray) (h : bytes.extract 0 4 ≠ header) :
    decode? p tries k bytes = none := by
  rw [decode?, ite_eq_right (fun g => h g.2)]

private theorem inner (bytes : ByteArray) (packet : Packet p k)
    (h : decode? p tries k bytes = some packet) :
    bytes.size = byteSize p tries k ∧ bytes.extract 0 4 = header ∧
    TerminalPacket.decode? p tries (k*p.n) (body bytes) = some (pack p k packet) := by
  unfold decode? at h
  split at h <;> try contradiction
  next guard =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [pack_unpack]
    exact ⟨guard.1,guard.2,ha⟩

theorem decode_size (bytes : ByteArray) (packet : Packet p k)
    (h : decode? p tries k bytes = some packet) : bytes.size = byteSize p tries k :=
  (inner p tries k bytes packet h).1

theorem decode_header (bytes : ByteArray) (packet : Packet p k)
    (h : decode? p tries k bytes = some packet) : bytes.extract 0 4 = header :=
  (inner p tries k bytes packet h).2.1

theorem decode_prefix {σ : Type} (p : Params q) (o : Oracle q σ) (k : Nat)
    (bytes : ByteArray) (packet : Packet p k) (h : decode? p o.tries k bytes = some packet) :
    Wire.decodeOpening p o (RootPacket.prefix p o.tries bytes) = some packet.1 := by
  obtain ⟨hs, _, hd⟩ := inner p o.tries k bytes packet h
  have le : 4 + TerminalPacket.prefixSize p o.tries ≤ bytes.size := by
    rw [hs, byteSize, TerminalPacket.byteSize]
    omega
  have same : TerminalPacket.prefix p o.tries (body bytes) = RootPacket.prefix p o.tries bytes := by
    rw [TerminalPacket.prefix, body, ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left le]
    rfl
  rw [← same]
  exact TerminalPacket.decode_prefix p o _ _ _ hd

theorem decode_encode (packet : Packet p k) (bytes : ByteArray)
    (h : encode? p tries k packet = some bytes) : decode? p tries k bytes = some packet := by
  have len := encode_size p tries k packet bytes h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [decode?, ite_eq_left ⟨len, head_append bs⟩, body_append, TerminalPacket.decode_encode _ _ _ _ _ hb,
    Option.map_some, unpack_pack]

theorem encode_decode (bytes : ByteArray) (packet : Packet p k)
    (h : decode? p tries k bytes = some packet) : encode? p tries k packet = some bytes := by
  obtain ⟨hs, hh, hd⟩ := inner p tries k bytes packet h
  have le : 4 ≤ bytes.size := by rw [hs, byteSize]; omega
  rw [encode?, TerminalPacket.encode_decode _ _ _ _ _ hd, Option.map_some, restore_header bytes le hh]

/-- Successful decoding uniquely identifies the canonical original
opening and all additional response bytes in their original order. -/
theorem decode_success {σ : Type} (p : Params q) (o : Oracle q σ) (k : Nat)
    (bytes : ByteArray) (packet : Packet p k) (h : decode? p o.tries k bytes = some packet) :
    bytes.size = 4 + Wire.openingSize p o + k * p.width * 2 * Wire.scalarWidth q ∧
    Wire.decodeOpening p o (RootPacket.prefix p o.tries bytes) = some packet.1 ∧
    Wire.encodeOpening p o packet.1 = some (RootPacket.prefix p o.tries bytes) ∧
    bytes = header ++ (RootPacket.prefix p o.tries bytes ++ extraBytes p k packet.2) := by
  have hd := decode_prefix p o k bytes packet h
  have he := Wire.encode_decode_opening p o _ _ hd
  refine ⟨(decode_size p _ _ _ _ h).trans (byteSize_eq p o k), hd, he, ?_⟩
  exact Option.some.inj ((encode_decode p _ _ _ _ h).symm.trans (encode_append p o k _ _ _ he))

end Cryptix.CertiAkita.RootPacket
