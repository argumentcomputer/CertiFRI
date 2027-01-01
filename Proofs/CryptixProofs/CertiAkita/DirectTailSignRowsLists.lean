import CryptixProofs.CertiAkita.DirectTailSignRowsShape

/-!
# Candidate lists from one or two signed observations

One observation supplies the three predecessor path rows and the
response row. Two observations supply the previous digit comparison
and the three opening path rows. Every candidate uses both actual
column families. The bounds depend only on the public profile.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open DigitCheck (shape)
open QuadSuccessor (Path)
open Product.Physical
open Product.Fold (signedColumns)
open Rows (pathF honestF pathH storedZ)

def pathRows (a : Profile) (main bits : ℕ) {w : ℕ} (x y : Path w) : List Pair.Output :=
  let wide := (shape .second a).wide
  [.row wide 256 (8*w) main x.main y.main,
   .row wide 32 1024 bits x.first y.first,
   .row wide 16 256 bits x.second y.second]

def soloRows (a : Profile) (s v u : Array F) (ch : ℕ → QuadShell.Challenge) : List Pair.Output :=
  pathRows a (R a+8) (R a+1) (pathF a u) (honestF a s v) ++
    [.row (shape .second a).wide 1024 256 (R a+height a)
      (storedZ u) (signedColumns (signedResponse a v ch))]

def twinRows (a : Profile) (s v u v' u' : Array F) : List Pair.Output :=
  Pair.digitOutputs (shape .second a) s v v' 8 ++
    pathRows a (2*R a) (2*R a) (pathH a u) (pathH a u')

theorem solo_length (a : Profile) (s v u : Array F) (ch : ℕ → QuadShell.Challenge) :
    (soloRows a s v u ch).length = 4 := rfl

theorem twin_length (a : Profile) (s v u v' u' : Array F) :
    (twinRows a s v u v' u').length = ExtractRegistry.blocks (shape .second a) + 6 := by
  rw [twinRows,List.length_append,Pair.digit_length]
  rfl

theorem twin_limit (a : Profile) (s v u v' u' : Array F) :
    (twinRows a s v u v' u').length ≤ 134 := by
  rw [twin_length]
  cases a <;> decide +kernel

private theorem path_fits {a : Profile} {main bits w : ℕ} (x y : Path w)
    (mainShape : RowShape a 256 (8*w) main) (first : RowShape a 32 1024 bits)
    (second : RowShape a 16 256 bits) : Pair.Wire.Covered (pathRows a main bits x y) := by
  unfold pathRows
  refine Pair.Wire.Covered.cons ?_ (Pair.Wire.Covered.cons ?_
    (Pair.Wire.Covered.cons ?_ Pair.Wire.empty))
  · exact mainShape.fits
  · exact first.fits
  · exact second.fits

theorem solo_fits (a : Profile) (s v u : Array F) (ch : ℕ → QuadShell.Challenge) :
    Pair.Wire.Covered (soloRows a s v u ch) := by
  unfold soloRows
  apply Pair.Wire.Covered.append
  · exact path_fits _ _ .image .imageFirst .imageSecond
  · exact Pair.Wire.Covered.cons (RowShape.response (a:=a)).fits Pair.Wire.empty

theorem twin_fits (a : Profile) (s v u v' u' : Array F) :
    Pair.Wire.Covered (twinRows a s v u v' u') := by
  unfold twinRows
  exact Pair.Wire.Covered.append (Pair.Wire.digits _ s v v')
    (path_fits _ _ .opening .openingFirst .openingSecond)

end Cryptix.CertiAkita.Direct.Tail.Sign
