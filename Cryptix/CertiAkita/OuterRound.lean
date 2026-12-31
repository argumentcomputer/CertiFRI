import Cryptix.CertiAkita.Fp128ExtCodec
import Cryptix.CertiAkita.ColumnWords
import Cryptix.CertiBlake2b.Proofs

/-!
# One quadratic-field outer sum-check message

The caller chooses the stage and supplies the previous transcript digest
and claim. Transmit the constant, then the coefficients from degree two
upwards, then a four-byte work nonce. A single digest must meet the work
predicate and supply two canonical residues. A failed draw aborts.
-/

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Cryptix.CertiBlake2b

inductive Stage where
  | shift | gkr2 | gkr4 | air
  deriving DecidableEq, Repr

def Stage.tag : Stage → UInt8
  | .shift => 0
  | .gkr2 => 1
  | .gkr4 => 2
  | .air => 3

def Stage.degree : Stage → Nat
  | .shift => 2
  | .gkr2 => 3
  | .gkr4 | .air => 5

def Stage.size (s : Stage) := s.degree * 32 + 4

theorem Stage.degree_le (s : Stage) : s.degree ≤ 5 := by cases s <;> decide

structure Message where
  constant : Ext
  higher : List Ext
  deriving Repr, DecidableEq

def Message.encode (m : Message) (nonce : ByteArray) :=
  Ext.encodeList (m.constant :: m.higher) ++ nonce

def Stage.parse? (s : Stage) (b : ByteArray) : Option Message := do
  if b.size != s.size then return ← none
  let c :: cs ← Ext.readList? b 0 s.degree | none
  return ⟨c, cs⟩

/-- Canonical field coordinates, the exact stage degree and no trailing data. -/
theorem Stage.parse_iff (s : Stage) (b : ByteArray) (m : Message) :
    s.parse? b = some m ↔ m.higher.length + 1 = s.degree ∧
      ∃ nonce : ByteArray, nonce.size = 4 ∧ b = m.encode nonce := by
  constructor
  · intro h
    unfold parse? at h
    split at h
    · contradiction
    next hsize =>
      have hs : b.size = s.degree * 32 + 4 := by simpa [size] using hsize
      obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
      cases xs with
      | nil => contradiction
      | cons a as =>
        change some (Message.mk a as) = some m at h
        cases h
        obtain ⟨hl,he⟩ := (Ext.readList_iff _ _ _ _).mp hxs
        rw [Nat.zero_add] at he
        refine ⟨hl, b.extract (s.degree * 32) b.size, by rw [ByteArray.size_extract]; omega, ?_⟩
        unfold Message.encode
        dsimp only
        rw [← he, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
          Nat.max_eq_right (by omega), ByteArray.extract_zero_size]
  · rintro ⟨hl, nonce, hn, rfl⟩
    have h : Ext.readList? (m.encode nonce) 0 s.degree = some (m.constant :: m.higher) := by
      rw [Ext.readList_iff, Nat.zero_add]
      refine ⟨hl, ByteArray.extract_append_eq_left ?_⟩
      rw [Ext.encodeList_size, List.length_cons, hl]
    have hs : (m.encode nonce).size = s.size := by
      rw [Message.encode, ByteArray.size_append, hn, Ext.encodeList_size, List.length_cons, hl]
      rfl
    simp [parse?, hs, h]

def horner (r : Ext) : List Ext → Ext
  | [] => 0
  | c :: cs => c + r * horner r cs

/-- The missing linear coefficient enforces g(0) + g(1) = claim. -/
def Message.linear (m : Message) (claim : Ext) :=
  claim - (m.constant + m.constant) - horner 1 m.higher

def Message.next (m : Message) (claim r : Ext) :=
  horner r (m.constant :: m.linear claim :: m.higher)

/-- Little-endian 128-bit slots 0 and 1 give the coordinates. The top
12 bits of slot 2 must be zero. Slot 3 is unrestricted. -/
def draw? (d : Digest64) : Option Ext :=
  let w := Qrom.unpack d
  if w.2.2.1.val < 2^116 then
    if h : w.1.val < q then
      if h' : w.2.1.val < q then some ⟨⟨_,h⟩, ⟨_,h'⟩⟩ else none
    else none
  else none

structure Request where
  stage : Stage
  link : Digest64
  claim : Ext
  packet : ByteArray

def personal := "Ix-Akita-Q2-SC01".toUTF8

theorem personal_size : personal.size = 16 := by decide +kernel

def Request.input (x : Request) :=
  (ByteArray.mk #[x.stage.tag]) ++ (x.link.toBytes ++ (x.claim.encode ++ x.packet))

private theorem split {a b c d : ByteArray} (h : a ++ b = c ++ d) (sz : a.size = c.size) :
    a = c ∧ b = d := by
  have e := ByteArray.append_inj_left h sz
  exact ⟨e, (ByteArray.append_right_inj c).mp (e ▸ h)⟩

/-- The byte key binds the stage, link, claim, coefficients and nonce.
This is a framing property before applying the hash. -/
theorem Request.input_injective {x y : Request} (h : x.input = y.input) : x = y := by
  obtain ⟨ht,h⟩ := split h rfl
  obtain ⟨hl,h⟩ := split h (by rw [Digest64.toBytes_size, Digest64.toBytes_size])
  obtain ⟨hc,hb⟩ := split h (by rw [Ext.encode_size, Ext.encode_size])
  have e : x.stage = y.stage := by
    revert ht
    cases x.stage <;> cases y.stage <;> decide
  have l := Digest64.toBytes_injective hl
  have c := Ext.encode_injective hc
  cases x; cases y
  congr

def Request.reply? (x : Request) (d : Digest64) : Option (Ext × Ext) := do
  let m ← x.stage.parse? x.packet
  let r ← draw? d
  return (r, m.next x.claim r)

end Cryptix.CertiAkita.OuterRound
