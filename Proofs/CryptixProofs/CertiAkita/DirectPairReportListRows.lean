import CryptixProofs.CertiAkita.DirectPairReportTarget

/-!
# Finite lists of actual comparison rows

The output for a path consists of its main row and two binary
compression rows. A block family contributes one output per block.
The order depends only on the supplied comparison data.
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

def Wins (s : Array F) (radius : ℕ) (xs : List Output) :=
  ∃ out ∈ xs, Score s radius out

theorem Wins.left {s : Array F} {radius : ℕ} {xs : List Output} (ys : List Output)
    (ok : Wins s radius xs) : Wins s radius (xs ++ ys) := by
  obtain ⟨o,mem,hit⟩ := ok
  exact ⟨o,List.mem_append.mpr (.inl mem),hit⟩

theorem Wins.right {s : Array F} {radius : ℕ} {ys : List Output} (xs : List Output)
    (ok : Wins s radius ys) : Wins s radius (xs ++ ys) := by
  obtain ⟨o,mem,hit⟩ := ok
  exact ⟨o,List.mem_append.mpr (.inr mem),hit⟩

def pathOutputs (wide : Bool) (bound : ℕ) {w : ℕ}
    (u v : QuadSuccessor.Path w) : List Output :=
  [.row wide 256 (8*w) bound u.main v.main,
   .row wide 32 1024 1 u.first v.first,
   .row wide 16 256 1 u.second v.second]

def blockOutputs (wide : Bool) (bound : ℕ) {m d n : ℕ}
    (u v : Fin m → Columns d n) : List Output :=
  List.ofFn fun b => .row wide d n bound (u b) (v b)

theorem path_wins {s : Array F} {radius : ℕ} {wide : Bool} {w bound : ℕ}
    {u v : QuadSuccessor.Path w}
    (pin : QuadSetup.Receipt (setupSize wide) s)
    (ok : ShapeOK wide radius 256 (8*w) bound) (hit : PathRows s u v bound) :
    Wins s radius (pathOutputs wide bound u v) := by
  rcases hit with main|first|second
  · exact ⟨_,List.Mem.head _,pin,ok,main⟩
  · exact ⟨_,List.Mem.tail _ (.head _),pin,.firstBits,first⟩
  · exact ⟨_,List.Mem.tail _ (.tail _ (.head _)),pin,.secondBits,second⟩

theorem block_wins {s : Array F} {radius : ℕ} {wide : Bool} {m d n bound : ℕ}
    {u v : Fin m → Columns d n}
    (pin : QuadSetup.Receipt (setupSize wide) s)
    (ok : ShapeOK wide radius d n bound)
    (hit : ∃ b, SharedRow s (u b) (v b) bound) :
    Wins s radius (blockOutputs wide bound u v) := by
  obtain ⟨b,hit⟩ := hit
  exact ⟨.row wide d n bound (u b) (v b),List.mem_ofFn.mpr ⟨b,rfl⟩,pin,ok,hit⟩

def digitOutputs (t : Shape) (s u v : Array F) (radius : ℕ) : List Output :=
  blockOutputs t.wide (2*radius) (ExtractRegistry.block t u) (ExtractRegistry.block t v) ++
    pathOutputs t.wide 15
      (QuadSuccessor.Radix16.path s (ExtractRegistry.images t s u) (blocks t))
      (QuadSuccessor.Radix16.path s (ExtractRegistry.images t s v) (blocks t))

theorem digit_wins (t : Shape) (s u v : Array F) {radius : ℕ}
    (pin : QuadSetup.Receipt (setupSize t.wide) s)
    (hit : ExtractRegistry.Conflict t s radius u v) :
    Wins s radius (digitOutputs t s u v radius) := by
  unfold digitOutputs
  rcases hit with ⟨b,block⟩|path
  · have ok := ShapeOK.digit (wide:=t.wide) (radius:=radius) t.edge
    apply Wins.left
    apply block_wins pin ok
    exact ⟨b,QuadCompress.matrix_read (ok.room.trans_eq pin.size.symm),block⟩
  · have ok := ShapeOK.narrow (wide:=t.wide) (radius:=radius) t.edge
    have bits := (ShapeOK.firstBits (wide:=t.wide) (radius:=radius)).room
    apply Wins.right
    apply path_wins pin ok
    exact shared_paths (ok.room.trans_eq pin.size.symm) (bits.trans_eq pin.size.symm) path

theorem digit_length (t : Shape) (s u v : Array F) (radius : ℕ) :
    (digitOutputs t s u v radius).length = blocks t + 3 := by
  simp only [digitOutputs,blockOutputs,List.length_append,List.length_ofFn]
  rfl

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
