import CryptixProofs.CertiAkita.DirectPairReportBounded

/-!
# Shared setup shapes for observed pair evidence

The scored row contains both actual inputs, the ring dimension,
the number of columns and the bound on each coefficient difference.
The width flag ties those numbers to a single setup receipt. The
digest alternative carries both complete BLAKE2b-512 inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F K L)
open Reduction (Header)
open DigitCheck (shape Ranged)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadProduct (encodeRow encodeRow_size)
open QuadSuccessor (Columns RowConflict)
open Fold

open DigitCheck (Edge Shape)
open ExtractRegistry (blocks positions)

def setupSize (wide : Bool) := if wide then 8388608 else 4194304

def width (wide : Bool) := if wide then 1024 else 512

/-- In order, the three indices are the ring dimension, column
count, and centered coefficient bound on the difference. -/
inductive ShapeOK (wide : Bool) (radius : ℕ) : ℕ → ℕ → ℕ → Prop
  | source : ShapeOK wide radius 1024 (8*width wide) 65535
  | image : ShapeOK wide radius 256 (8*(4*width wide)) 65535
  | opening : ShapeOK wide radius 256 (8*(2*width wide)) 65535
  | digit (e : Edge) : ShapeOK wide radius 1024 (positions e) (2*radius)
  | narrow (e : Edge) : ShapeOK wide radius 256 (8*(16*blocks ⟨e,wide⟩)) 15
  | sourceZ : ShapeOK wide radius 1024 (8*width wide)
      (32768*QuadSuccessor.span + width wide*64*32768)
  | childZ : ShapeOK wide radius 1024 1024
      (8*Fold.span5 + blocks ⟨.first,wide⟩*64*8)
  | firstBits : ShapeOK wide radius 32 1024 1
  | secondBits : ShapeOK wide radius 16 256 1

theorem ShapeOK.room {wide : Bool} {radius d n bound : ℕ}
    (ok : ShapeOK wide radius d n bound) : n*d ≤ setupSize wide := by
  cases ok with
  | digit e | narrow e => cases wide <;> cases e <;> decide +kernel
  | _ => cases wide <;> decide +kernel

theorem shape_size (a : Profile) : setupSize (shape .first a).wide = a.capacity := by
  cases a <;> rfl

def HashScore (tag left right : ByteArray) : Prop :=
  (tag = foldTag ∨ tag = rootTag ∨ tag = "IX.Akita.PFold02".toUTF8) ∧ HashHit tag left right

def RowScore (s : Array F) (radius : ℕ) (wide : Bool) {d n : ℕ}
    (bound : ℕ) (left right : Columns d n) : Prop :=
  QuadSetup.Receipt (setupSize wide) s ∧ ShapeOK wide radius d n bound ∧
    SharedRow s left right bound

inductive Output where
  | digest (tag left right : ByteArray)
  | row (wide : Bool) (d n bound : ℕ) (left right : Columns d n)

def Score (s : Array F) (radius : ℕ) : Output → Prop
  | .digest tag left right => HashScore tag left right
  | .row wide _ _ bound left right => RowScore s radius wide bound left right

def RowTarget (s : Array F) (radius : ℕ) :=
  ∃ wide d n bound, QuadSetup.Receipt (setupSize wide) s ∧ ShapeOK wide radius d n bound ∧
    ∃ left right : Columns d n, SharedRow s left right bound

def HashTarget := ∃ tag left right, HashScore tag left right

def Target (s : Array F) (radius : ℕ) := HashTarget ∨ RowTarget s radius

theorem target_iff (s : Array F) (radius : ℕ) :
    Target s radius ↔ ∃ out, Score s radius out := by
  constructor
  · rintro (⟨tag,l,r,hit⟩|⟨wide,d,n,b,pin,ok,l,r,hit⟩)
    · exact ⟨.digest tag l r,hit⟩
    · exact ⟨.row wide d n b l r,pin,ok,hit⟩
  · rintro ⟨out,hit⟩
    cases out with
    | digest tag l r => exact .inl ⟨tag,l,r,hit⟩
    | row wide d n b l r =>
      change RowScore s radius wide b l r at hit
      exact .inr ⟨wide,d,n,b,hit.1,hit.2.1,l,r,hit.2.2⟩

theorem score_row {s : Array F} {radius : ℕ} {wide : Bool} {d n bound : ℕ}
    {u v : Columns d n} (pin : QuadSetup.Receipt (setupSize wide) s)
    (ok : ShapeOK wide radius d n bound) (hit : SharedRow s u v bound) :
    RowTarget s radius :=
  ⟨wide,d,n,bound,pin,ok,u,v,hit⟩

theorem score_path {s : Array F} {radius : ℕ} {wide : Bool} {w bound : ℕ}
    {u v : QuadSuccessor.Path w} (pin : QuadSetup.Receipt (setupSize wide) s)
    (ok : ShapeOK wide radius 256 (8*w) bound) (hit : PathRows s u v bound) :
    RowTarget s radius := by
  rcases hit with main|first|second
  · exact score_row pin ok main
  · exact score_row pin .firstBits first
  · exact score_row pin .secondBits second

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
