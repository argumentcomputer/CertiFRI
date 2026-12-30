import Cryptix.CertiAkita.FiatShamir

/-!
# Local encoding of the single-fold proof

This is a CertiAkita format, independent of Rust v8. The setup and public
statement, verifier coins and transcript framing are external. All counts
come from the trusted profile. Reject wrong-size input before allocating
any lists, and reject noncanonical residues instead of reducing them.

Each coefficient uses the least positive byte width that covers [0,q).
Bytes are little endian. Ring elements carry coefficient 0 then 1.
The order is opening, inner images, quadratic messages, sClaim, cubic
messages, wClaim, terminal partials, z0 and z1. Messages contain their
transmitted coefficients in increasing order of degree.
-/

namespace Cryptix.CertiAkita.Wire

open Sumcheck

/-- A fixed-size parser with a proof of both directions, including the
untouched suffix. The predicate records any count constraints on lists. -/
private structure Codec (α : Type) where
  width : Nat
  valid : α → Prop
  put : α → List UInt8
  read : List UInt8 → Option (α × List UInt8)
  length : ∀ x, valid x → (put x).length = width
  read_put : ∀ x rest, valid x → read (put x ++ rest) = some (x, rest)
  put_read : ∀ bytes x rest, read bytes = some (x, rest) → valid x ∧ bytes = put x ++ rest

namespace Codec

variable {α β : Type}

private def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  width := a.width + b.width
  valid x := a.valid x.1 ∧ b.valid x.2
  put x := a.put x.1 ++ b.put x.2
  read bytes := do
    let (x, bs) ← a.read bytes
    let (y, rest) ← b.read bs
    return ((x,y), rest)
  length x h := by rw [List.length_append, a.length _ h.1, b.length _ h.2]
  read_put x rest h := by
    rw [List.append_assoc, a.read_put _ _ h.1]
    simp [b.read_put _ _ h.2]
  put_read bytes x rest h := by
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨u, bs⟩, hu, ⟨v, tail⟩, hv, rfl, rfl⟩ := h
    obtain ⟨ha, he⟩ := a.put_read _ _ _ hu
    dsimp only at hv
    obtain ⟨hb, hf⟩ := b.put_read _ _ _ hv
    exact ⟨⟨ha, hb⟩, by simp [he, hf]⟩

/-- Transport a codec along a record constructor and its projections. -/
private def record (c : Codec α) (mk : α → β) (fields : β → α)
    (mk_fields : ∀ x, mk (fields x) = x) (fields_mk : ∀ x, fields (mk x) = x) : Codec β where
  width := c.width
  valid x := c.valid (fields x)
  put x := c.put (fields x)
  read bytes := (c.read bytes).map fun (x, rest) => (mk x, rest)
  length x h := c.length _ h
  read_put x rest h := by rw [c.read_put _ _ h]; simp [mk_fields]
  put_read bytes x rest h := by
    obtain ⟨⟨y, tail⟩, hy, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    rw [fields_mk]
    exact c.put_read _ _ _ hy

private def readList (c : Codec α) (acc : List α) (bs : List UInt8) :
    Nat → Option (List α × List UInt8)
  | 0 => some (acc.reverse, bs)
  | n+1 => match c.read bs with
    | none => none
    | some (x, tail) => readList c (x::acc) tail n

private theorem list_length (c : Codec α) (ok : ∀ x, c.valid x) (xs : List α) :
    (xs.flatMap c.put).length = xs.length * c.width := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, c.length x (ok x), ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem readList_put (c : Codec α) (ok : ∀ x, c.valid x) (xs acc : List α)
    (tail : List UInt8) :
    c.readList acc (xs.flatMap c.put ++ tail) xs.length = some (acc.reverse ++ xs, tail) := by
  induction xs generalizing acc with
  | nil => simp [readList]
  | cons x xs ih =>
    simp [readList, c.read_put x _ (ok x), ih, List.append_assoc]

private theorem put_readList (c : Codec α) (n : Nat) (acc : List α) (bs : List UInt8)
    (xs : List α) (rest : List UInt8) (h : c.readList acc bs n = some (xs, rest)) :
    ∃ ys, xs = acc.reverse ++ ys ∧ ys.length = n ∧ bs = ys.flatMap c.put ++ rest := by
  induction n generalizing acc bs with
  | zero =>
    rw [readList] at h
    cases h
    exact ⟨[], by simp⟩
  | succ n ih =>
    rw [readList] at h
    split at h
    · contradiction
    · next x tail hr =>
      obtain ⟨ys, hy, hn, ht⟩ := ih (x::acc) tail h
      exact ⟨x::ys, by simp [hy, hn, (c.put_read _ _ _ hr).2, ht, List.append_assoc]⟩

/-- The trusted count is the only input to the loop bound. -/
private def many (c : Codec α) (ok : ∀ x, c.valid x) (n : Nat) : Codec (List α) where
  width := n * c.width
  valid xs := xs.length = n
  put xs := xs.flatMap c.put
  read bs := c.readList [] bs n
  length xs h := by rw [c.list_length ok, h]
  read_put xs rest h := by rw [← h]; simpa using c.readList_put ok xs [] rest
  put_read bytes xs rest h := by
    obtain ⟨ys, hy, hn, ht⟩ := c.put_readList _ _ _ _ _ h
    simp [hy, hn, ht]

end Codec

/-- Minimum positive bytes per residue, including one byte for q = 1. -/
def scalarWidth (q : Nat) := (q-1).log2 / 8 + 1

private theorem fits_width {q : Nat} (x : Fin q) : x.val < 256 ^ scalarWidth q := by
  have h : x.val ≤ q-1 := by omega
  have hw : x.val < 2 ^ ((q-1).log2 + 1) := Nat.lt_of_le_of_lt h Nat.lt_log2_self
  change x.val < (2^8) ^ scalarWidth q
  rw [← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by unfold scalarWidth; omega))

private def putNat : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, x => UInt8.ofNat x :: putNat n (x/256)

private def readNat : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs)
  | _+1, [] => none
  | n+1, b::bs => (readNat n bs).map fun (x, rest) => (b.toNat + 256*x, rest)

private theorem putNat_length (n x : Nat) : (putNat n x).length = n := by
  induction n generalizing x <;> simp [putNat, *]

private theorem readNat_putNat (n x : Nat) (rest : List UInt8) (h : x < 256^n) :
    readNat n (putNat n x ++ rest) = some (x, rest) := by
  induction n generalizing x with
  | zero => simp at h; simp [h, putNat, readNat]
  | succ n ih =>
    have h' : x / 256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact h
    rw [putNat, List.cons_append, readNat, ih _ h']
    change some ((UInt8.ofNat x).toNat + 256*(x/256), rest) = _
    rw [UInt8.toNat_ofNat', show 2^8 = 256 from rfl, Nat.mod_add_div]

private theorem putNat_readNat (n : Nat) (bs : List UInt8) (x : Nat) (rest : List UInt8)
    (h : readNat n bs = some (x, rest)) : bs = putNat n x ++ rest := by
  induction n generalizing bs x with
  | zero => rw [readNat] at h; cases h; rfl
  | succ n ih =>
    cases bs with
    | nil => simp [readNat] at h
    | cons b bs =>
      rw [readNat] at h
      obtain ⟨⟨y, tail⟩, hy, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hb : b.toNat < 256 := b.toNat_lt
      have hd : (b.toNat + 256*y)/256 = y := by omega
      have hl : UInt8.ofNat (b.toNat + 256*y) = b := by
        rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', show 2^8 = 256 from rfl]
        omega
      rw [putNat, hd, hl, List.cons_append, ih _ _ hy]

private def scalar (q : Nat) : Codec (Fin q) where
  width := scalarWidth q
  valid _ := True
  put x := putNat (scalarWidth q) x.val
  read bytes := do
    let (x, rest) ← readNat (scalarWidth q) bytes
    if h : x < q then some (⟨x,h⟩, rest) else none
  length x _ := putNat_length _ _
  read_put x rest _ := by
    rw [readNat_putNat _ _ _ (fits_width x)]
    simp [x.isLt]
  put_read bytes x rest h := by
    obtain ⟨⟨y, tail⟩, hy, he⟩ := Option.bind_eq_some_iff.mp h
    change (if hy : y < q then some (⟨y,hy⟩, tail) else none) = some (x, rest) at he
    split at he
    · cases he; exact ⟨trivial, putNat_readNat _ _ _ _ hy⟩
    · contradiction

variable {q : Nat} (p : Params q)

private def ringElement (q : Nat) : Codec (R q) :=
  ((scalar q).pair (scalar q)).record
    (fun (x,y) => ⟨x,y⟩) (fun r => (r.re, r.im)) (fun _ => rfl) (fun _ => rfl)

/-- The public payload in (46). The trusted shape is supplied separately. -/
def encodeCommitment (cm : R q) : ByteArray :=
  ((ringElement q).put cm).toByteArray

def decodeCommitment (q : Nat) (bytes : ByteArray) : Option (R q) :=
  if bytes.size = 2 * scalarWidth q then
    match (ringElement q).read bytes.data.toList with
    | some (cm, []) => some cm
    | _ => none
  else none

theorem decode_encode_commitment (cm : R q) :
    decodeCommitment q (encodeCommitment cm) = some cm := by
  have hv : (ringElement q).valid cm := ⟨trivial, trivial⟩
  have hs := (ringElement q).read_put cm [] hv
  rw [List.append_nil] at hs
  have len : (ringElement q).width = 2 * scalarWidth q := by rw [Nat.two_mul]; rfl
  rw [decodeCommitment, encodeCommitment, List.size_toByteArray, (ringElement q).length _ hv,
    len, ite_eq_left rfl, List.toList_data_toByteArray, hs]

theorem encode_decode_commitment (bytes : ByteArray) (cm : R q)
    (h : decodeCommitment q bytes = some cm) : encodeCommitment cm = bytes := by
  unfold decodeCommitment at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next x hx =>
    cases h
    have he := ((ringElement q).put_read _ _ _ hx).2
    rw [List.append_nil] at he
    rw [encodeCommitment, ← he]
    exact ByteArray.ext (by simp [List.data_toByteArray])

private def rangeMessage (q : Nat) : Codec (RangeMsg q) :=
  ((scalar q).pair (scalar q)).record
    (fun (x,y) => ⟨x,y⟩) (fun r => (r.linear, r.quadratic)) (fun _ => rfl) (fun _ => rfl)

private def fusedMessage (q : Nat) : Codec (FusedMsg q) :=
  ((scalar q).pair ((scalar q).pair (scalar q))).record
    (fun (x,y,z) => ⟨x,y,z⟩) (fun r => (r.constant, r.quadratic, r.cubic))
    (fun _ => rfl) (fun _ => rfl)

private def proofCodec : Codec (Proof q) :=
  let ring := ringElement q
  let rings := ring.many (fun _ => ⟨trivial,trivial⟩) (2^p.tail)
  let range := (rangeMessage q).many (fun _ => ⟨trivial,trivial⟩) (p.tail+2)
  let fused := (fusedMessage q).many (fun _ => ⟨trivial,trivial,trivial⟩) (p.tail+2)
  let rounds := (range.pair (scalar q)).pair (fused.pair (scalar q))
  let terminal := rings.pair (ring.pair ring)
  ((ring.pair rings).pair (rounds.pair terminal)).record
    (fun ((o,ts), ((rs,s), (fs,w)), (es,z0,z1)) => ⟨o,ts,rs,s,fs,w,⟨es,z0,z1⟩⟩)
    (fun π => ((π.opening, π.images), ((π.range, π.sClaim), (π.fused, π.wClaim)),
      (π.terminal.partials, π.terminal.z0, π.terminal.z1)))
    (fun _ => rfl) (fun _ => rfl)

/-- The count constraints for the four repeated message types. -/
def Valid (π : Proof q) : Prop :=
  π.range.length = p.tail + 2 ∧ π.fused.length = p.tail + 2 ∧
    π.images.length = 2^p.tail ∧ π.terminal.partials.length = 2^p.tail

instance (π : Proof q) : Decidable (Valid p π) := by unfold Valid; infer_instance

private theorem codec_valid (π : Proof q) : (proofCodec p).valid π ↔ Valid p π := by
  change (((True ∧ True) ∧ π.images.length = 2^p.tail) ∧
    (((π.range.length = p.tail + 2 ∧ True) ∧ (π.fused.length = p.tail + 2 ∧ True)) ∧
      (π.terminal.partials.length = 2^p.tail ∧ ((True ∧ True) ∧ (True ∧ True))))) ↔ _
  simp [Valid, and_assoc, and_comm]

/-- Byte count before inspecting the input. The two lists of ring elements
contribute four scalars per block and the sum-checks five per variable. -/
def byteSize := (4 * 2^p.tail + 5 * (p.tail+2) + 8) * scalarWidth q

private theorem codec_width : (proofCodec p).width = byteSize p := by
  let w := scalarWidth q
  change (w+w + 2^p.tail*(w+w)) +
    (((p.tail+2)*(w+w)+w + ((p.tail+2)*(w+(w+w))+w)) +
     (2^p.tail*(w+w) + ((w+w)+(w+w)))) = (4 * 2^p.tail + 5 * (p.tail+2) + 8) * w
  grind

/-- Encoding rejects a mismatched shape instead of omitting or padding
prover messages. -/
def encode (π : Proof q) : Option ByteArray :=
  if Valid p π then some ((proofCodec p).put π).toByteArray else none

/-- Preflight the exact size, then require the parser to consume every byte. -/
def decode (bytes : ByteArray) : Option (Proof q) :=
  if bytes.size = byteSize p then
    match (proofCodec p).read bytes.data.toList with
    | some (π, []) => some π
    | _ => none
  else none

theorem decode_wrong_size (bytes : ByteArray) (h : bytes.size ≠ byteSize p) :
    decode p bytes = none := by rw [decode, ite_eq_right h]

theorem encode_exists (π : Proof q) : (∃ bytes, encode p π = some bytes) ↔ Valid p π := by
  unfold encode
  split <;> simp_all

theorem encode_size (π : Proof q) (bytes : ByteArray) (h : encode p π = some bytes) :
    bytes.size = byteSize p := by
  unfold encode at h
  split at h
  · next hv =>
    cases h
    rw [List.size_toByteArray, (proofCodec p).length _ ((codec_valid p π).mpr hv), codec_width]
  · contradiction

theorem decode_encode (π : Proof q) (bytes : ByteArray) (h : encode p π = some bytes) :
    decode p bytes = some π := by
  rw [decode, ite_eq_left (encode_size p π bytes h)]
  unfold encode at h
  split at h
  · next hv =>
    cases h
    have hs := (proofCodec p).read_put π [] ((codec_valid p π).mpr hv)
    rw [List.append_nil] at hs
    rw [List.toList_data_toByteArray, hs]
  · contradiction

theorem encode_decode (bytes : ByteArray) (π : Proof q) (h : decode p bytes = some π) :
    encode p π = some bytes := by
  unfold decode at h
  split at h
  · split at h
    · next x hx =>
      cases h
      obtain ⟨hv, he⟩ := (proofCodec p).put_read _ _ _ hx
      rw [List.append_nil] at he
      rw [encode, ite_eq_left ((codec_valid p _).mp hv), ← he]
      exact congrArg some (ByteArray.ext (by simp [List.data_toByteArray]))
    · contradiction
  · contradiction

variable [NeZero q]

/-- Typed acceptance guarantees that the proof has a canonical encoding. -/
theorem encode_of_verify (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (π : Proof q)
    (h : p.verify cm r v d π = true) : ∃ bytes, encode p π = some bytes :=
  (encode_exists p π).mpr (p.accepted_shape cm r v d π h).2

/-- Encoding an honest proof requires matching dimensions only. The response
bound is checked by verification. -/
theorem encode_prove (f : Nat → Fin q) (r : Point q) (d : Coins q) (h : p.Fits r d) :
    ∃ bytes, encode p (p.prove f r d) = some bytes := by
  apply (encode_exists p _).mpr
  have hr := (checkRange_lengths _ _ _ _ _ (p.range_complete f r d h)).2
  have hf := p.fused_complete f r d h
  unfold Params.verifyFused at hf
  have hu := checkFused_length _ _ _ _ _ _ hf
  refine ⟨hr.trans h.2.2.2.2.1, ?_, ?_, ?_⟩
  · simpa [Point.coords, h.2.2.2.2.2] using hu
  · simp [Params.prove, Terminal.images]
  · simp [Params.prove, Terminal.prove, Terminal.partials]

def verifyBytes (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (bytes : ByteArray) : Bool :=
  (decode p bytes).any (p.verify cm r v d)

theorem verifyBytes_encode (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (π : Proof q)
    (bytes : ByteArray) (h : encode p π = some bytes) :
    verifyBytes p cm r v d bytes = p.verify cm r v d π := by
  rw [verifyBytes, decode_encode p π bytes h]
  rfl

/-- Accepted bytes are exactly canonical encodings of accepted typed proofs. -/
theorem verifyBytes_iff (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (bytes : ByteArray) :
    verifyBytes p cm r v d bytes = true ↔
    ∃ π, encode p π = some bytes ∧ p.verify cm r v d π = true := by
  constructor
  · unfold verifyBytes
    cases he : decode p bytes with
    | none => simp
    | some π => exact fun h => ⟨π, encode_decode p bytes π he, h⟩
  · rintro ⟨π, he, hv⟩
    exact (verifyBytes_encode p cm r v d π bytes he).trans hv

/-! ## Noninteractive opening

A fixed-width little-endian nonce precedes the raw proof. Its width and
range are determined by the trusted attempt budget. Even a one-attempt
budget uses one byte, necessarily zero.
-/

variable {σ : Type} (o : Oracle q σ)

def openingSize := scalarWidth o.tries + byteSize p

def encodeOpening (a : Opening q) : Option ByteArray :=
  if h : a.nonce < o.tries then
    (encode p a.proof).map fun bs =>
      ((scalar o.tries).put ⟨a.nonce, h⟩ ++ bs.data.toList).toByteArray
  else none

def decodeOpening (bytes : ByteArray) : Option (Opening q) :=
  if bytes.size = openingSize p o then do
    let (k, tail) ← (scalar o.tries).read bytes.data.toList
    let π ← decode p tail.toByteArray
    return ⟨k.val, π⟩
  else none

omit [NeZero q] in
theorem decode_encode_opening (a : Opening q) (bytes : ByteArray)
    (h : encodeOpening p o a = some bytes) : decodeOpening p o bytes = some a := by
  unfold encodeOpening at h
  split at h <;> try contradiction
  next hn =>
    obtain ⟨bs, he, rfl⟩ := Option.map_eq_some_iff.mp h
    let k : Fin o.tries := ⟨a.nonce, hn⟩
    have len : ((scalar o.tries).put k).length = scalarWidth o.tries :=
      (scalar o.tries).length k trivial
    have heq : bs.data.toList.toByteArray = bs := ByteArray.ext (by simp [List.data_toByteArray])
    rw [decodeOpening, ite_eq_left (by
      rw [List.size_toByteArray, List.length_append, len, Array.length_toList,
        ByteArray.size_data, encode_size p _ _ he]; rfl),
      List.toList_data_toByteArray, (scalar o.tries).read_put k _ trivial]
    simp [heq, decode_encode _ _ _ he, k]

omit [NeZero q] in
theorem encode_decode_opening (bytes : ByteArray) (a : Opening q)
    (h : decodeOpening p o bytes = some a) : encodeOpening p o a = some bytes := by
  unfold decodeOpening at h
  split at h <;> try contradiction
  obtain ⟨⟨k, tail⟩, hk, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨π, he, ha⟩ := Option.bind_eq_some_iff.mp hs
  cases ha
  have hx := ((scalar o.tries).put_read _ _ _ hk).2
  simp only [encodeOpening, k.isLt, ↓reduceDIte, encode_decode p _ _ he, Option.map_some,
    List.toList_data_toByteArray, ← hx]
  exact congrArg some (ByteArray.ext (by simp [List.data_toByteArray]))

/-- Opening generation and encoding of all prover messages. -/
def openBytes? (f : Nat → Fin q) (r : Point q) : Option ByteArray :=
  (p.open? o f r).bind (encodeOpening p o)

def verifyOpeningBytes (cm : R q) (r : Point q) (v : Fin q) (bytes : ByteArray) : Bool :=
  (decodeOpening p o bytes).any (p.verifyOpening o cm r v)

theorem verifyOpeningBytes_iff (cm : R q) (r : Point q) (v : Fin q) (bytes : ByteArray) :
    verifyOpeningBytes p o cm r v bytes = true ↔
    ∃ a, encodeOpening p o a = some bytes ∧ p.verifyOpening o cm r v a = true := by
  constructor
  · unfold verifyOpeningBytes
    cases he : decodeOpening p o bytes with
    | none => simp
    | some a => exact fun h => ⟨a, encode_decode_opening p o bytes a he, h⟩
  · rintro ⟨a, he, hv⟩
    rw [verifyOpeningBytes, decode_encode_opening p o a bytes he]
    exact hv

/-- Successful byte generation always verifies for the original commitment
and the multilinear evaluation of the input table. -/
theorem openBytes_correct (f : Nat → Fin q) (r : Point q) (bytes : ByteArray)
    (h : openBytes? p o f r = some bytes) :
    verifyOpeningBytes p o (p.commit f) r (Params.value f r) bytes = true := by
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
  exact (verifyOpeningBytes_iff _ _ _ _ _ _).mpr ⟨a, hb, p.open_correct o f r a ha⟩

/-- Serialization cannot add a new failure case for an honest transcript. -/
theorem openBytes_success (f : Nat → Fin q) (r : Point q) :
    (openBytes? p o f r).isSome = (p.open? o f r).isSome := by
  unfold openBytes?
  cases he : p.open? o f r with
  | none => rfl
  | some a =>
    have hv := p.open_correct o f r a he
    unfold Params.verifyOpening at hv
    dsimp only at hv
    split at hv <;> try contradiction
    next h =>
      have hvalid : Valid p a.proof := by
        simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.2.1.1.1.2, h.2.1.1.2, h.2.1.2, h.2.2⟩
      obtain ⟨bs, hb⟩ := (encode_exists p a.proof).mpr hvalid
      simp [encodeOpening, h.1, hb]

end Cryptix.CertiAkita.Wire
