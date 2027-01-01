import CryptixProofs.CertiAkita.DirectPairReportList
import CryptixProofs.CertiAkita.DirectSignedBranches

/-!
# Evidence from one observed signed response

The opening path and predecessor path contribute three rows each.
A seventh row compares the observed and honest responses under
the same signed tape. All seven use the setup derived for this
frame and are determined by its header and the observed arrays.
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

open Cryptix.CertiAkita.Direct.Sequential (Packet Record)
open TraceLine (Hash)

variable {κ : Type} [ShellTape κ]

def sourceOutputs (h : Header) (s cells u : Array F) : List Output :=
  let a := h.x.profile
  let w := (shape .first a).wide
  pathOutputs w 65535 (sourceH a u) (canonical₁ s h cells) ++
    (pathOutputs w 65535 (sourceF a u) (initialF a s cells) ++
      [Output.row w 1024 (8*a.width) (32768*QuadSuccessor.span + a.width*64*32768)
        (signedColumns (signedZ₁ a u)) (signedColumns (honest₁ h cells))])

def carriedOutputs (h : Second.Header) (s u v : Array F) : List Output :=
  let a := h.a
  let w := (shape .first a).wide
  pathOutputs w 15 (childH a v) (canonical₂ s h u) ++
    (pathOutputs w 15 (childF a v) (previousF a s u) ++
      [Output.row w 1024 1024 (8*span5 + Second.blocks a*64*8)
        (signedColumns (signedZ₂ v)) (signedColumns (honest₂ h u))])

theorem sourceOutputs_length (h : Header) (s cells u : Array F) :
    (sourceOutputs h s cells u).length = 7 := rfl

theorem carriedOutputs_length (h : Second.Header) (s u v : Array F) :
    (carriedOutputs h s u v).length = 7 := rfl

theorem sourceZ_shape (a : Profile) :
    ShapeOK (shape .first a).wide 8 1024 (8*a.width)
      (32768*QuadSuccessor.span + a.width*64*32768) := by
  cases a <;> exact .sourceZ

theorem childZ_shape (a : Profile) :
    ShapeOK (shape .first a).wide 8 1024 1024 (8*span5 + Second.blocks a*64*8) := by
  cases a <;> exact .childZ

private theorem z_wins {s : Array F} {wide : Bool} {n bound : ℕ} {u v : Columns 1024 n}
    (pin : QuadSetup.Receipt (setupSize wide) s) (ok : ShapeOK wide 8 1024 n bound)
    (hit : RowConflict (QuadCompress.matrix s 1024 n) u v bound) :
    Wins s 8 [Output.row wide 1024 n bound u v] :=
  ⟨_,List.Mem.head _,pin,ok,QuadCompress.matrix_read (ok.room.trans_eq pin.size.symm),hit⟩

private theorem checked_path {s : Array F} {wide : Bool} {w bound : ℕ}
    {u v : QuadSuccessor.Path w} (pin : QuadSetup.Receipt (setupSize wide) s)
    (ok : ShapeOK wide 8 256 (8*w) bound)
    (hit : RowConflict (QuadMatrixCommit.matrix s 256 w) u.main v.main bound ∨
      RowConflict (QuadCompress.matrix s 32 1024) u.first v.first 1 ∨
      RowConflict (QuadCompress.matrix s 16 256) u.second v.second 1) :
    Wins s 8 (pathOutputs wide bound u v) := by
  have bits := (ShapeOK.firstBits (wide:=wide) (radius:=8)).room
  exact path_wins pin ok
    (shared_paths (ok.room.trans_eq pin.size.symm) (bits.trans_eq pin.size.symm) hit)

variable {front : Front} {b : Packet} {H : Hash} {r : Record}

theorem source_score (g : Frame front b H r) (cells u : Array F)
    (hit : ParentCollision g cells u) :
    Wins g.table 8 (sourceOutputs g.parent g.table cells u) := by
  have pin : QuadSetup.Receipt (setupSize (shape .first g.parent.x.profile).wide) g.table := by
    rw [shape_size,g.bound]
    exact QuadSetup.derive_receipt g.setup
  have w : width (shape .first g.parent.x.profile).wide = g.parent.x.profile.width := by
    cases g.parent.x.profile <;> rfl
  dsimp only [sourceOutputs]
  rcases hit with opening|previous|response
  · apply Wins.left
    exact checked_path pin (by rw [← w]; exact .opening) opening
  · apply Wins.right
    apply Wins.left
    exact checked_path pin (by rw [← w]; exact .image) previous
  · apply Wins.right
    apply Wins.right
    rw [ResponseConflict₁,QuadMatrixCommit.matrix_eq] at response
    exact z_wins pin (sourceZ_shape _) response

theorem carried_score (g : Frame front b H r) (u v : Array F)
    (hit : ChildCollision g u v) :
    Wins g.table 8 (carriedOutputs g.child g.table u v) := by
  have pin : QuadSetup.Receipt (setupSize (shape .first g.child.a).wide) g.table := by
    rw [shape_size,g.profile]
    exact QuadSetup.derive_receipt g.setup
  have half : Second.blocks g.child.a / 2 = blocks (shape .second g.child.a) := by
    cases g.child.a <;> rfl
  dsimp only [carriedOutputs]
  rcases hit with opening|previous|response
  · apply Wins.left
    exact checked_path pin (by rw [half]; exact .narrow .second) opening
  · apply Wins.right
    apply Wins.left
    exact checked_path pin (.narrow .first) previous
  · apply Wins.right
    apply Wins.right
    exact z_wins pin (childZ_shape _) response

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
