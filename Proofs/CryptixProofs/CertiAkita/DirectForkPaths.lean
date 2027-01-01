import CryptixProofs.CertiAkita.DirectForkPathsWords

/-!
# Recovering the previous commitment from a canonical image path

The two compressed rows are checked by recomposition and exact
re-encoding. The canonicality test uses only the supplied tail vector.
Once the path equations hold, it is equivalent to equality with the
canonical path on the recomposed images. The predecessor vector is
needed only in the final step identifying those images.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F K L scalar)
open QuadSuccessor (Path)
open QuadSuccessor.Radix16 (path planes outer)
open Direct.Tail (blocks blockProduct)
open Direct.Tail.Rows (pathF decodedT offset)

variable {a : Profile} {s u : Array F} {cm : Image}

private theorem first_value (eq : (pathF a u).Equations s cm)
    (main : (pathF a u).main = planes (imageWords a u) (blocks a)) :
    bitWords u (offset a+0) 256 = outer s (imageWords a u) (blocks a) := by
  apply Vector.ext
  intro i hi
  let j : Fin 256 := ⟨i,hi⟩
  have value := eq.first j
  rw [main] at value
  have lhs := bitWords_eq (by decide : 1024*32 = 128*256) u (offset a+0) j
  have rhs := Poly.Packed.row_correct (QuadMatrixCommit.matrix s 256 (16*blocks a))
    (planes (imageWords a u) (blocks a)) 0 j
  exact QuadField.scalar_injective ((lhs.trans value).trans (congrArg scalar rhs.symm))

private theorem second_value (eq : (pathF a u).Equations s cm) {raw : Vector F 256}
    (first : (pathF a u).first = QuadCompress.digits 32 1024 raw) :
    bitWords u (offset a+65536) 32 = QuadCompress.first s raw := by
  apply Vector.ext
  intro i hi
  let j : Fin 32 := ⟨i,hi⟩
  have value := eq.second j
  rw [first] at value
  have lhs := bitWords_eq (by decide : 256*16 = 128*32) u (offset a+65536) j
  have rhs := QuadCompress.row_action s 1024 raw j
  exact QuadField.scalar_injective ((lhs.trans value).trans (congrArg scalar rhs.symm))

private theorem path_eq {w : ℕ} {x y : Path w} (main : x.main = y.main)
    (first : x.first = y.first) (second : x.second = y.second) : x = y := by
  cases x
  cases y
  dsimp only at main first second
  cases main
  cases first
  cases second
  rfl

theorem normal_path_iff (eq : (pathF a u).Equations s cm) :
    Normal a u ↔ pathF a u = path s (imageWords a u) (blocks a) := by
  constructor
  · intro ok
    have first := ok.first.trans (congrArg (QuadCompress.digits 32 1024)
      (first_value eq ok.main))
    have second := ok.second.trans (congrArg (QuadCompress.digits 16 256)
      (second_value eq first))
    exact path_eq ok.main first second
  · intro same
    have main := congrArg Path.main same
    have first := congrArg Path.first same
    have second := congrArg Path.second same
    exact ⟨main,first.trans (congrArg (QuadCompress.digits 32 1024)
      (first_value eq main).symm),second.trans (congrArg (QuadCompress.digits 16 256)
      (second_value eq first).symm)⟩

theorem normal_exact (eq : (pathF a u).Equations s cm) :
    normal a u = true ↔ pathF a u = path s (imageWords a u) (blocks a) :=
  (normal_iff a u).trans (normal_path_iff eq)

theorem image_commit (a : Profile) (s u v : Array F) {cm : Image}
    (len : v.size = Second.active a) (eq : (pathF a u).Equations s cm)
    (same : ∀ b : Fin (blocks a), ∀ j : Fin 1024,
      decodedT a u b.val j = algebraMap K L (scalar (blockProduct s v b.val j)))
    (normal : Normal a u) :
    ExtractRegistry.commit (DigitCheck.shape .second a) s v = cm := by
  have canon := (normal_path_iff eq).mp normal
  rw [imageWords_eq a s u v same] at canon
  rw [canon] at eq
  rw [Direct.Tail.commit_eq a s v len]
  have honest := QuadSuccessor.Radix16.path_equations s (Direct.Tail.liveImages a s v) (blocks a)
  apply Vector.ext
  intro i hi
  let j : Fin 16 := ⟨i,hi⟩
  exact (honest.payload j).symm.trans (eq.payload j)

theorem image_commit_checked (a : Profile) (s u v : Array F) {cm : Image}
    (len : v.size = Second.active a) (eq : (pathF a u).Equations s cm)
    (same : ∀ b : Fin (blocks a), ∀ j : Fin 1024,
      decodedT a u b.val j = algebraMap K L (scalar (blockProduct s v b.val j)))
    (ok : normal a u = true) :
    ExtractRegistry.commit (DigitCheck.shape .second a) s v = cm :=
  image_commit a s u v len eq same ((normal_iff a u).mp ok)

end Cryptix.CertiAkita.Direct.Fork
