import CryptixProofs.CertiAkita.DirectControlRowsShape

/-!
# Six concrete candidates per retained lane

The three F rows and three H rows always fit the existing output
wires. Finite verification on these candidates is equivalent to
the two path comparisons under the same pinned setup.
-/

namespace Cryptix.CertiAkita.Direct.Control.Rows

open QuadField (F scalar)
open QuadSuccessor (Columns)
open DigitCheck (shape)
open Product.Physical
open Tail (blocks)
open Tail.Sign (OneScore OneProgram)
open Tail.Rows (pathF pathH PathDisagreement HConflict)
open Fork.Tail (Index Changed)
open TraceLine (Hash)

open Tail.Sign (pathRows)

def verifyShape (a : Profile) (d n b : ℕ) : Bool :=
  decide (b = limit a ∧
    ((d = 256 ∧ n = 8*(16*blocks a)) ∨ (d = 256 ∧ n = 8*(2*blocks a)) ∨
      (d = 32 ∧ n = 1024) ∨ (d = 16 ∧ n = 256)))

theorem verifyShape_iff (a : Profile) (d n b : ℕ) :
    verifyShape a d n b = true ↔ Shape a d n b := by
  rw [verifyShape,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .image
    · exact .opening
    · exact .first
    · exact .second
  · intro ok
    cases ok <;> simp

def verify (a : Profile) (s : Array F) : Pair.Output → Bool
  | .digest _ _ _ => false
  | .row wide d n b x y =>
    decide (wide = (shape .second a).wide) && verifyShape a d n b && Pair.Check.row s b x y

variable {a : Profile} {s : Array F}

theorem verify_iff (pin : QuadSetup.Receipt a.capacity s) (item : Pair.Output) :
    verify a s item = true ↔ Raw a s item := by
  cases item with
  | digest => simp [verify,Raw]
  | row wide d n b x y =>
    simp only [verify,Raw,Bool.and_eq_true,decide_eq_true_eq,verifyShape_iff]
    constructor
    · rintro ⟨⟨flag,ok⟩,checked⟩
      exact ⟨flag,pin,ok,(Pair.Check.row_iff _ _ _ _ (ok.room.trans_eq pin.size.symm)).mp checked⟩
    · rintro ⟨flag,_,ok,hit⟩
      exact ⟨⟨flag,ok⟩,(Pair.Check.row_iff _ _ _ _ (ok.room.trans_eq pin.size.symm)).mpr hit⟩

def candidates (a : Profile) (u v : Array F) :=
  pathRows a (limit a) (limit a) (pathF a u) (pathF a v) ++
    pathRows a (limit a) (limit a) (pathH a u) (pathH a v)

theorem candidates_length (a : Profile) (u v : Array F) :
    (candidates a u v).length = 6 := rfl

private theorem path_fits {w : ℕ} (x y : QuadSuccessor.Path w)
    (main : Shape a 256 (8*w) (limit a)) :
    Pair.Wire.Covered (pathRows a (limit a) (limit a) x y) := by
  unfold pathRows
  refine Pair.Wire.Covered.cons ?_ (Pair.Wire.Covered.cons ?_
    (Pair.Wire.Covered.cons ?_ Pair.Wire.empty))
  · exact main.fits
  · exact (Shape.first (a:=a)).fits
  · exact (Shape.second (a:=a)).fits

theorem candidates_fit (a : Profile) (u v : Array F) : Pair.Wire.Covered (candidates a u v) :=
  Pair.Wire.Covered.append (path_fits _ _ .image) (path_fits _ _ .opening)

private theorem path_iff {w : ℕ} (x y : QuadSuccessor.Path w)
    (pin : QuadSetup.Receipt a.capacity s) (main : Shape a 256 (8*w) (limit a)) :
    (∃ o ∈ pathRows a (limit a) (limit a) x y, Raw a s o) ↔
      PathDisagreement s x y (limit a) (limit a) := by
  constructor
  · rintro ⟨o,mem,hit⟩
    simp only [pathRows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit.2.2.2
    · exact .inr (.inl hit.2.2.2)
    · exact .inr (.inr hit.2.2.2)
  · rintro (first|second|third)
    · exact ⟨_,List.Mem.head _,rfl,pin,main,first⟩
    · exact ⟨_,List.Mem.tail _ (.head _),rfl,pin,.first,second⟩
    · exact ⟨_,List.Mem.tail _ (.tail _ (.head _)),rfl,pin,.second,third⟩

private theorem append_iff (xs ys : List Pair.Output) :
    (∃ o ∈ xs ++ ys, Raw a s o) ↔ (∃ o ∈ xs, Raw a s o) ∨ (∃ o ∈ ys, Raw a s o) := by
  constructor
  · rintro ⟨o,mem,hit⟩
    exact (List.mem_append.mp mem).imp (fun l => ⟨o,l,hit⟩) (fun r => ⟨o,r,hit⟩)
  · rintro (⟨o,mem,hit⟩|⟨o,mem,hit⟩)
    · exact ⟨o,List.mem_append.mpr (.inl mem),hit⟩
    · exact ⟨o,List.mem_append.mpr (.inr mem),hit⟩

theorem candidates_iff (pin : QuadSetup.Receipt a.capacity s) (u v : Array F) :
    (∃ o ∈ candidates a u v, Raw a s o) ↔ Changed a s u v := by
  rw [candidates,append_iff,path_iff _ _ pin .image,path_iff _ _ pin .opening]
  rfl

def lane (a : Profile) (s u v : Array F) : Option Pair.Output :=
  (candidates a u v).find? (verify a s)

theorem lane_none (pin : QuadSetup.Receipt a.capacity s) (u v : Array F) :
    lane a s u v = none ↔ ¬Changed a s u v := by
  rw [lane,List.find?_eq_none,← candidates_iff pin]
  simp only [verify_iff pin,not_exists,not_and]

theorem lane_some (pin : QuadSetup.Receipt a.capacity s) {u v : Array F} {o : Pair.Output}
    (ok : lane a s u v = some o) : Raw a s o :=
  (verify_iff pin _).mp (List.find?_some ok)

end Cryptix.CertiAkita.Direct.Control.Rows
