import Cryptix.CertiAkita.DirectTailBase
import Cryptix.CertiAkita.QuadSuccessorRadix

/-!
# Canonicality of the image path carried by the packed tail

Recompose each scalar from its stored planes and compare all planes
to the canonical expansion of that scalar. The check reads only the
observed array, with the same zero extension as the commitment.
Length, matrix equations and setup checks remain separate.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F p)
open QuadSuccessor (Columns Path)
open QuadSuccessor.Radix16 (planes)

def imageStart (a : Profile) := 1024+16*Direct.Tail.blocks a

def imageValue (a : Profile) (u : Array F) (i : Nat) : F :=
  Gadget.decode (Fin.ofNat p 16) 32 fun k =>
    u.getD ((imageStart a+32*(i/256)+k)*256+i%256) 0

def imageWords (a : Profile) (u : Array F) : Array F :=
  Array.ofFn fun i : Fin (Direct.Tail.blocks a*1024) => imageValue a u i.val

def bitWords (u : Array F) (start count : Nat) : Vector F count :=
  Vector.ofFn fun i => Gadget.decode (Fin.ofNat p 2) 128 fun k =>
    u.getD (start+k*count+i.val) 0

def sameColumns {d n : Nat} (x y : Columns d n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange d).all fun j => decide (x i j = y i j)

def normalPath (n : Nat) (path : Path (16*n)) (main : Array F)
    (first : Vector F 256) (second : Vector F 32) : Bool :=
  sameColumns path.first (QuadCompress.digits 32 1024 first) &&
  sameColumns path.second (QuadCompress.digits 16 256 second) &&
  sameColumns path.main (planes main n)

end Cryptix.CertiAkita.Direct.Fork
