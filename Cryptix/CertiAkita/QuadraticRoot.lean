import Cryptix.CertiAkita.AirGrid
import Cryptix.CertiAkita.AirRequest
import Cryptix.CertiAkita.Fp128Fold

/-!
# The first quadratic opening message at a 14-coordinate AIR point

Keep the fp128_dense commitment and the same low-bit-first axes. Contract
the pack and position coordinates in the quadratic field before taking
real and imaginary parts. Each part then uses one copy of the original
D, H₁, H₂ maps on the same setup stream. The 16 pairs are serialized in
coefficient order, real part first.

This candidate message needs authentication by a subsequent folding
protocol. The local relation below checks a supplied grid and point.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticRoot

open OuterAir

structure Point where
  coords : List Ext
  size : coords.length = 14
  deriving DecidableEq, Repr

namespace Point

def ofCoords? (xs : List Ext) : Option Point :=
  if h : xs.length = 14 then some ⟨xs,h⟩ else none

theorem ofCoords_iff (xs : List Ext) (r : Point) :
    ofCoords? xs = some r ↔ xs = r.coords := by
  cases r with
  | mk ys h =>
    unfold ofCoords?
    split
    · simp
    · constructor
      · intro e; contradiction
      · rintro rfl; contradiction

def pack (r : Point) := r.coords.take 3
def tail (r : Point) := (r.coords.drop 3).take 6
def pos (r : Point) := (r.coords.drop 9).take 2
def blocks (r : Point) := r.coords.drop 11

@[simp] theorem pack_length (r : Point) : r.pack.length = 3 := by simp [pack, r.size]
@[simp] theorem tail_length (r : Point) : r.tail.length = 6 := by simp [tail, r.size]
@[simp] theorem pos_length (r : Point) : r.pos.length = 2 := by simp [pos, r.size]
@[simp] theorem blocks_length (r : Point) : r.blocks.length = 3 := by simp [blocks, r.size]

theorem split_coords (r : Point) : r.pack ++ r.tail ++ r.pos ++ r.blocks = r.coords := by
  unfold pack tail pos blocks
  rw [List.append_assoc, List.append_assoc,
    show r.coords.drop 11 = (r.coords.drop 9).drop 2 by rw [List.drop_drop],
    List.take_append_drop,
    show r.coords.drop 9 = (r.coords.drop 3).drop 6 by rw [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

end Point

abbrev Setup := Vector F 65536
abbrev Message := Vector Ext 16
abbrev Partials := Vector Ext 512
abbrev LimbDigits := Fin 344 → Poly q 64

structure Digits where
  re : LimbDigits
  im : LimbDigits

/-- Partial for coefficient k of block b. The pair (b,j) selects one
of the 32 columns and (k,u) selects one of the 512 rows. -/
def partialAt (g : Grid) (r : Point) (b k : Nat) : Ext :=
  eval r.pos fun j =>
    eval r.pack fun u => Ext.embed (g.toArray[(4*b+j)*512 + (8*k+u)]?.getD 0)

def partials (g : Grid) (r : Point) : Partials :=
  Vector.ofFn fun i => partialAt g r (i.val/64) (i.val%64)

def digits (es : Partials) : Digits :=
  ⟨outerDigits (es.map Ext.re), outerDigits (es.map Ext.im)⟩

/-- A pair of columns at identical offsets in the two D inputs. -/
def decoded (x : Digits) (b k : Nat) : Ext :=
  ⟨decodedPartial x.re b k, decodedPartial x.im b k⟩

def scalar (r : Point) (x : Digits) : Ext :=
  eval r.blocks (fun b => eval r.tail (decoded x b))

theorem decoded_digits (es : Partials) (b : Fin 8) (k : Fin 64) :
    decoded (digits es) b.val k.val = es.get ⟨b.val*64+k.val, by omega⟩ := by
  simp only [decoded, digits, decodedPartial, b.isLt, k.isLt, ↓reduceDIte,
    outerDigits_recompose, Vector.get, Vector.toArray_map, Array.getElem_map]
  rfl

theorem decoded_partials (g : Grid) (r : Point) (b : Fin 8) (k : Fin 64) :
    decoded (digits (partials g r)) b.val k.val = partialAt g r b.val k.val := by
  rw [decoded_digits, partials, get_ofFn]
  simp only [show (b.val*64+k.val)/64 = b.val by omega,
    show (b.val*64+k.val)%64 = k.val by omega]

/-- One ordinary D image followed by H₁ and H₂. -/
def limb (s : Setup) (x : LimbDigits) : Vector F 16 :=
  let raw := image s x (by decide)
  let first : Vector F 32 := compress (n := 256) s raw (by decide) (by decide) (by decide)
  compress (n := 256) s first (by decide) (by decide) (by decide)

def directLimb (a : Nat → F) (x : LimbDigits) : Vector F 16 :=
  let raw := directImage a x
  let first : Vector F 32 := directImage (n := 256) a (compressionDigits raw (by decide))
  directImage (n := 256) a (compressionDigits first (by decide))

theorem limb_correct (s : Setup) (a : Nat → F) (ha : ∀ i : Fin 65536, a i.val = s.get i)
    (x : LimbDigits) : limb s x = directLimb a x := by
  have h := image_correct s x (by decide) a (fun i hi => ha ⟨i, by omega⟩)
  simp only [limb, directLimb, h, compress_correct s a ha]

def message (s : Setup) (x : Digits) : Message :=
  let re := limb s x.re
  let im := limb s x.im
  Vector.ofFn fun i => ⟨re.get i, im.get i⟩

def opening (s : Setup) (g : Grid) (r : Point) : Message :=
  message s (digits (partials g r))

theorem message_correct (s : Setup) (a : Nat → F) (ha : ∀ i : Fin 65536, a i.val = s.get i)
    (x : Digits) (i : Fin 16) :
    (message s x).get i = ⟨(directLimb a x.re).get i, (directLimb a x.im).get i⟩ := by
  simp only [message, get_ofFn, limb_correct s a ha]

theorem opening_direct (s : Setup) (g : Grid) (r : Point) (i : Fin 16) :
    let x := digits (partials g r)
    (opening s g r).get i =
      ⟨(directLimb (Poly.read s.get) x.re).get i, (directLimb (Poly.read s.get) x.im).get i⟩ :=
  message_correct s _ (fun j => by simp [Poly.read]) _ i

def encode (m : Message) := Ext.encodeList m.toList

@[simp] theorem encode_size (m : Message) : (encode m).size = 512 := by simp [encode]

def decode? (b : ByteArray) : Option Message := do
  if b.size != 512 then return ← none
  let xs ← Ext.readList? b 0 16
  if h : xs.length = 16 then return ⟨xs.toArray, by simpa⟩ else none

theorem decode_iff (b : ByteArray) (m : Message) : decode? b = some m ↔ b = encode m := by
  constructor
  · intro h
    unfold decode? at h
    split at h
    · contradiction
    next hsz =>
      obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        have eq := (Ext.readList_iff ..).mp hx |>.2
        rw [show 0+16*32 = b.size by simp at hsz; omega, ByteArray.extract_zero_size] at eq
        simpa [encode] using eq
      · contradiction
  · rintro rfl
    have hx : Ext.readList? (encode m) 0 16 = some m.toList := by
      rw [Ext.readList_iff, show 0+16*32 = (encode m).size by simp, ByteArray.extract_zero_size]
      exact ⟨by simp, rfl⟩
    simp [decode?, hx, ← Vector.toList_toArray]

/-- A prover-side consistency check. Both the message and scalar must
use the same two sets of D digits at the requested AIR point. -/
def check (s : Setup) (g : Grid) (req : Request) (b : ByteArray) :=
  (Point.ofCoords? req.point).any fun r =>
    let x := digits (partials g r)
    scalar r x == req.value && b == encode (message s x)

/-- Public linear weights for (position, low coefficient) pairs.
The two coordinates of this *product* define the two carrier rows. -/
def weights (r : Point) (j u : Nat) : Ext :=
  OuterAir.eval r.pos fun i => OuterAir.eval r.pack fun v =>
    if i = j ∧ v = u then 1 else 0

inductive Side where
  | real
  | imag
  deriving DecidableEq, Repr

def Side.pick : Side → Ext → F
  | .real => Ext.re
  | .imag => Ext.im

/-- Each coordinate of each partial participates in its own linear
equation over the same folded source response. -/
def carrier (side : Side) (r : Point) (x : Fin 52 → Poly q 512) : Poly q 64 :=
  Poly.project 8 4 (fun j u => side.pick (weights r j u)) (position x)

end Cryptix.CertiAkita.Fp128.QuadraticRoot
