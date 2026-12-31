import Cryptix.CertiAkita.Wire
import Cryptix.CertiAkita.TerminalExtract

/-!
# Optional extra terminal responses

The original opening, including its nonce, is the complete prefix. The
trusted count `k` determines how many additional response pairs follow.
Each pair carries z0 then z1. Each ring element uses the existing wire
codec, with real then imaginary coefficient in canonical little endian.
No length or verifier coins are transmitted.
-/

namespace Cryptix.CertiAkita.TerminalPacket

open TerminalExtract (Response)

abbrev Packet (q k : Nat) := Opening q × (Fin k → Response q)

variable {q : Nat}

private def putRing (x : R q) : List UInt8 := (Wire.encodeCommitment x).data.toList

private theorem putRing_length (x : R q) : (putRing x).length = 2 * Wire.scalarWidth q := by
  have h := Wire.decode_encode_commitment x
  unfold Wire.decodeCommitment at h
  split at h
  · next hs => simpa only [putRing, Array.length_toList, ByteArray.size_data] using hs
  · cases h

private def readRing (q : Nat) (xs : List UInt8) : Option (R q × List UInt8) :=
  let n := 2 * Wire.scalarWidth q
  (Wire.decodeCommitment q (xs.take n).toByteArray).map (fun x => (x, xs.drop n))

private theorem read_put_ring (x : R q) (tail : List UInt8) :
    readRing q (putRing x ++ tail) = some (x, tail) := by
  have h : (putRing x).toByteArray = Wire.encodeCommitment x :=
    ByteArray.ext (by simp [putRing, List.data_toByteArray])
  simp only [readRing, ← putRing_length x, List.take_left, List.drop_left, h,
    Wire.decode_encode_commitment, Option.map_some]

private theorem put_read_ring {xs tail : List UInt8} {x : R q}
    (h : readRing q xs = some (x, tail)) : putRing x ++ tail = xs := by
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  rw [putRing, Wire.encode_decode_commitment _ _ hy,
    List.toList_data_toByteArray, List.take_append_drop]

private def put (zs : List (Response q)) : List UInt8 :=
  zs.flatMap fun z => putRing z.1 ++ putRing z.2

private theorem put_length (zs : List (Response q)) :
    (put zs).length = zs.length * 4 * Wire.scalarWidth q := by
  induction zs with
  | nil => simp [put]
  | cons z zs ih =>
    unfold put at *
    rw [List.flatMap_cons, List.length_append, List.length_append, ih,
      putRing_length, putRing_length, List.length_cons]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- Consume pairs in order and require exact exhaustion of the suffix. -/
private def readPairs (q : Nat) (acc : List (Response q)) (xs : List UInt8) :
    Nat → Option (List (Response q))
  | 0 => if xs.isEmpty then some acc.reverse else none
  | n+1 => do
    let (x, ys) ← readRing q xs
    let (y, rest) ← readRing q ys
    readPairs q ((x,y) :: acc) rest n

private theorem read_put (zs acc : List (Response q)) :
    readPairs q acc (put zs) zs.length = some (acc.reverse ++ zs) := by
  induction zs generalizing acc with
  | nil => simp [readPairs, put]
  | cons z zs ih =>
    have h : put (z :: zs) = putRing z.1 ++ (putRing z.2 ++ put zs) := by
      simp [put, List.append_assoc]
    rw [List.length_cons, readPairs, h, read_put_ring]
    simp [read_put_ring, ih]

private theorem put_read (k : Nat) (acc : List (Response q)) (xs : List UInt8)
    (out : List (Response q)) (h : readPairs q acc xs k = some out) :
    ∃ zs, out = acc.reverse ++ zs ∧ put zs = xs := by
  induction k generalizing acc xs with
  | zero =>
    cases xs with
    | nil =>
      simp only [readPairs, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
      exact ⟨[], by simp [h], rfl⟩
    | cons => simp [readPairs] at h
  | succ k ih =>
    rw [readPairs] at h
    obtain ⟨⟨x,ys⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨y,rest⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, he, hzs⟩ := ih _ _ h
    refine ⟨(x,y) :: zs, by simp [he], ?_⟩
    rw [← put_read_ring hx, ← put_read_ring hy, ← hzs]
    simp [put, List.append_assoc]

private def lookup {k : Nat} (zs : List (Response q)) (h : zs.length = k) :
    Fin k → Response q :=
  let a := zs.toArray
  fun i => a[i.val]'(by simp [a, h])

private theorem lookup_ofFn {k : Nat} (f : Fin k → Response q) :
    lookup (List.ofFn f) List.length_ofFn = f := by
  funext i
  simp [lookup]

private theorem ofFn_lookup {k : Nat} (zs : List (Response q)) (h : zs.length = k) :
    List.ofFn (lookup zs h) = zs := by
  apply List.ext_getElem (List.length_ofFn.trans h.symm)
  intro i hi hj
  rw [List.getElem_ofFn]
  simp [lookup]

variable (p : Params q) (tries k : Nat)

def prefixSize := Wire.scalarWidth tries + Wire.byteSize p

def byteSize := prefixSize p tries + k * 4 * Wire.scalarWidth q

def «prefix» (bytes : ByteArray) := bytes.extract 0 (prefixSize p tries)

private theorem prefix_list (bytes : ByteArray) :
    (TerminalPacket.prefix p tries bytes).data.toList =
      bytes.data.toList.take (prefixSize p tries) := by
  simp [TerminalPacket.prefix, ByteArray.data_extract, Array.toList_extract, List.extract]

def extraBytes (responses : Fin k → Response q) : ByteArray :=
  (put (List.ofFn responses)).toByteArray

theorem extra_size (responses : Fin k → Response q) :
    (extraBytes k responses).size = k * 4 * Wire.scalarWidth q := by
  rw [extraBytes, List.size_toByteArray, put_length, List.length_ofFn]

variable {σ : Type} (o : Oracle q σ)

theorem byteSize_eq (p : Params q) (o : Oracle q σ) (k : Nat) :
    byteSize p o.tries k = Wire.openingSize p o + k * 4 * Wire.scalarWidth q := rfl

variable [NeZero q]

/-- Only `tries` is projected by the original opening codec. The
remaining fields are unused and there are no oracle calls here. -/
private def framing (q : Nat) [NeZero q] (tries : Nat) : Oracle q Unit where
  start _ _ _ _ := (fun _ => 0, ())
  bindImages _ _ := ((0,[],[]), ())
  range _ _ := (0, ())
  combine _ _ := ((0,0), ())
  fused _ _ := (0, ())
  finish _ _ _ _ := fun _ => 0
  valid _ := false
  tries := tries

def encode? (packet : Packet q k) : Option ByteArray :=
  (Wire.encodeOpening p (framing q tries) packet.1).map (· ++ extraBytes k packet.2)

def decode? (bytes : ByteArray) : Option (Packet q k) :=
  if bytes.size = byteSize p tries k then do
    let a ← Wire.decodeOpening p (framing q tries) (TerminalPacket.prefix p tries bytes)
    let zs ← readPairs q [] (bytes.data.toList.drop (prefixSize p tries)) k
    if h : zs.length = k then some (a, lookup zs h) else none
  else none

/-- A valid opening is preserved byte-for-byte at the start of every packet. -/
theorem encode_append (p : Params q) (o : Oracle q σ) (k : Nat) (a : Opening q)
    (zs : Fin k → Response q) (bs : ByteArray) (h : Wire.encodeOpening p o a = some bs) :
    encode? p o.tries k (a,zs) = some (bs ++ extraBytes k zs) := by
  change (Wire.encodeOpening p o a).map (· ++ extraBytes k zs) = _
  rw [h, Option.map_some]

theorem decode_wrong_size (bytes : ByteArray) (h : bytes.size ≠ byteSize p tries k) :
    decode? p tries k bytes = none := by rw [decode?, ite_eq_right h]

theorem decode_size (bytes : ByteArray) (packet : Packet q k)
    (h : decode? p tries k bytes = some packet) : bytes.size = byteSize p tries k := by
  unfold decode? at h
  split at h
  · assumption
  · contradiction

theorem decode_prefix (p : Params q) (o : Oracle q σ) (k : Nat) (bytes : ByteArray)
    (packet : Packet q k) (h : decode? p o.tries k bytes = some packet) :
    Wire.decodeOpening p o (TerminalPacket.prefix p o.tries bytes) = some packet.1 := by
  unfold decode? at h
  split at h
  · obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, _, endp⟩ := Option.bind_eq_some_iff.mp rest
    split at endp
    · cases endp; exact ha
    · contradiction
  · contradiction

omit [NeZero q] in
private theorem opening_size (a : Opening q) (bs : ByteArray)
    (h : Wire.encodeOpening p o a = some bs) : bs.size = prefixSize p o.tries := by
  have hd := Wire.decode_encode_opening p o a bs h
  unfold Wire.decodeOpening at hd
  split at hd
  · assumption
  · contradiction

theorem encode_size (packet : Packet q k) (bytes : ByteArray)
    (h : encode? p tries k packet = some bytes) : bytes.size = byteSize p tries k := by
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ByteArray.size_append, extra_size, opening_size p _ _ _ hb]
  rfl

theorem decode_encode (packet : Packet q k) (bytes : ByteArray)
    (h : encode? p tries k packet = some bytes) : decode? p tries k bytes = some packet := by
  rw [decode?, ite_eq_left (encode_size p tries k _ _ h)]
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have len : bs.data.toList.length = prefixSize p tries := by
    rw [Array.length_toList, ByteArray.size_data]
    exact opening_size p _ _ _ hb
  have first : TerminalPacket.prefix p tries (bs ++ extraBytes k packet.2) = bs := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [prefix_list, ByteArray.data_append, Array.toList_append, ← len, List.take_left]
  have more : readPairs q [] (put (List.ofFn packet.2)) k = some (List.ofFn packet.2) := by
    simpa only [List.length_ofFn, List.reverse_nil, List.nil_append] using
      read_put (List.ofFn packet.2) []
  rw [first, Wire.decode_encode_opening p _ _ _ hb, ByteArray.data_append, Array.toList_append,
    ← len, List.drop_left, extraBytes, List.toList_data_toByteArray, more]
  change (if h : (List.ofFn packet.2).length = k then
    some (packet.1, lookup (List.ofFn packet.2) h) else none) = _
  rw [dite_eq_left List.length_ofFn, lookup_ofFn]

theorem encode_decode (bytes : ByteArray) (packet : Packet q k)
    (h : decode? p tries k bytes = some packet) : encode? p tries k packet = some bytes := by
  rw [decode?, ite_eq_left (decode_size p tries k _ _ h)] at h
  obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨zs, hz, endp⟩ := Option.bind_eq_some_iff.mp rest
  split at endp <;> try contradiction
  next hlen =>
    cases endp
    obtain ⟨ys, he, hy⟩ := put_read k [] _ _ hz
    simp only [List.reverse_nil, List.nil_append] at he
    subst ys
    rw [encode?, Wire.encode_decode_opening p _ _ _ ha, Option.map_some]
    apply congrArg some
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [ByteArray.data_append, Array.toList_append, prefix_list, extraBytes,
      List.toList_data_toByteArray, ofFn_lookup, hy, List.take_append_drop]

/-- A decoded packet proves exact consumption and identifies the ordinary
opening checked by any verifier using this same nonce budget. -/
theorem decode_success (p : Params q) (o : Oracle q σ) (k : Nat) (bytes : ByteArray)
    (packet : Packet q k) (h : decode? p o.tries k bytes = some packet) :
    bytes.size = Wire.openingSize p o + k * 4 * Wire.scalarWidth q ∧
    Wire.decodeOpening p o (TerminalPacket.prefix p o.tries bytes) = some packet.1 ∧
    Wire.encodeOpening p o packet.1 = some (TerminalPacket.prefix p o.tries bytes) ∧
    bytes = TerminalPacket.prefix p o.tries bytes ++ extraBytes k packet.2 := by
  have hd := decode_prefix p o k bytes packet h
  have he := Wire.encode_decode_opening p o _ _ hd
  refine ⟨decode_size p o.tries k bytes packet h, hd, he, ?_⟩
  exact Option.some.inj ((encode_decode p o.tries k bytes packet h).symm.trans
    (encode_append p o k _ _ _ he))

/-- With no extra responses, the encoder reproduces the original bytes. -/
theorem encode_zero (a : Packet q 0) :
    encode? p o.tries 0 a = Wire.encodeOpening p o a.1 := by
  have empty : extraBytes 0 a.2 = .empty := rfl
  change (Wire.encodeOpening p o a.1).map (· ++ extraBytes 0 a.2) = _
  simp [empty]

theorem decode_zero (bytes : ByteArray) :
    (decode? p o.tries 0 bytes).map Prod.fst = Wire.decodeOpening p o bytes := by
  cases h : decode? p o.tries 0 bytes with
  | some a =>
    have he := encode_decode p o.tries 0 bytes a h
    rw [encode_zero p o] at he
    exact (Wire.decode_encode_opening p o _ _ he).symm
  | none =>
    cases he : Wire.decodeOpening p o bytes with
    | none => rfl
    | some a =>
      have ok : encode? p o.tries 0 (a, Fin.elim0) = some bytes := by
        rw [encode_zero p o]
        exact Wire.encode_decode_opening p o _ _ he
      have hd := decode_encode p o.tries 0 _ bytes ok
      rw [h] at hd
      contradiction

/-- The caller supplies the checks for the opening and extra responses.
They run only on a fully decoded, canonical packet. -/
def verifyBytes (check : Packet q k → Bool) (bytes : ByteArray) : Bool :=
  (decode? p tries k bytes).any check

theorem verify_wrong_size (check : Packet q k → Bool) (bytes : ByteArray)
    (h : bytes.size ≠ byteSize p tries k) : verifyBytes p tries k check bytes = false := by
  rw [verifyBytes, decode_wrong_size p tries k bytes h]
  rfl

theorem reject_noncanonical (check : Packet q k → Bool) (bytes : ByteArray)
    (h : ∀ a, encode? p tries k a ≠ some bytes) :
    verifyBytes p tries k check bytes = false := by
  unfold verifyBytes
  cases hd : decode? p tries k bytes with
  | none => rfl
  | some a => exact False.elim (h a (encode_decode p tries k bytes a hd))

theorem verifyBytes_iff (check : Packet q k → Bool) (bytes : ByteArray) :
    verifyBytes p tries k check bytes = true ↔
      ∃ a, encode? p tries k a = some bytes ∧ check a = true := by
  unfold verifyBytes
  constructor
  · cases h : decode? p tries k bytes with
    | none => simp
    | some a => exact fun hv => ⟨a, encode_decode p tries k bytes a h, hv⟩
  · rintro ⟨a,he,hv⟩
    rw [decode_encode p tries k a bytes he]
    exact hv

end Cryptix.CertiAkita.TerminalPacket
