import CryptixProofs.CertiAkita.DirectPairReportRows

/-!
# Which checked rows can disagree in each observed pair

The source comparison uses balanced radix-65536 digits in both
matrix products. For a carried comparison, two predecessor vectors
bounded by 8 give a difference bounded by 16, and two narrow
radix-16 paths give a difference bounded by 15. Every binary row
uses the unit difference bound.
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

open QuadMatrixCommit (digits)
open ExtractRegistry (blocks positions)

def initialBlock (a : Profile) (cells : Array F) (b : Fin a.width) :=
  digits cells 1024 a.width (b.val*a.width)

def initialRows (a : Profile) (s cells u cells' u' : Array F) : Prop :=
  (∃ b, SharedRow s (initialBlock a cells b) (initialBlock a cells' b) 65535) ∨
    PathRows s (initialF a s cells) (initialF a s cells') 65535 ∨
    PathRows s (sourceH a u) (sourceH a u') 65535

def childRows (a : Profile) (s u v u' v' : Array F) : Prop :=
  let t := shape .first a
  (∃ b, SharedRow s (ExtractRegistry.block t u b) (ExtractRegistry.block t u' b) 16) ∨
    PathRows s (previousF a s u) (previousF a s u') 15 ∨
    PathRows s (childH a v) (childH a v') 15

private theorem widths (a : Profile) :
    8*a.width*1024 ≤ a.capacity ∧
    8*(2*a.width)*256 ≤ a.capacity ∧
    positions (shape .first a).edge*1024 ≤ a.capacity ∧
    8*(16*blocks (shape .first a))*256 ≤ a.capacity ∧
    8*(16*(Second.blocks a/2))*256 ≤ a.capacity := by
  cases a <;> decide +kernel

theorem initial_rows {a : Profile} {s cells u cells' u' : Array F}
    (size : s.size = a.capacity)
    (hit : Disagreement a s cells cells' ∨
      QuadSuccessor.Path.Conflict s (sourceH a u) (sourceH a u')) :
    initialRows a s cells u cells' u' := by
  have inner := (widths a).1.trans_eq size.symm
  have partials := (widths a).2.1.trans_eq size.symm
  have outer := (geometry a).2.2.2.1.trans_eq size.symm
  have bits := (geometry a).2.2.2.2.1.trans_eq size.symm
  rcases hit with (matrix|binary)|path
  · rcases matrix with ⟨b,ne,eq⟩|⟨ne,eq⟩
    · exact .inl ⟨b,shared_digits inner ne eq⟩
    · exact .inr (.inl (.inl (shared_digits outer ne eq)))
  · rcases binary with left|right
    · exact .inr (.inl (.inr (.inl (shared_bits bits left))))
    · exact .inr (.inl (.inr (.inr (shared_bits ((by decide : 256*16 ≤ 32768).trans bits) right))))
  · exact .inr (.inr (shared_paths partials bits path))

theorem child_rows {a : Profile} {s u v u' v' : Array F}
    (size : s.size = a.capacity)
    (hit : ExtractRegistry.Conflict (shape .first a) s 8 u u' ∨
      NarrowConflict s (childH a v) (childH a v')) :
    childRows a s u v u' v' := by
  have inner := (widths a).2.2.1.trans_eq size.symm
  have outer := (widths a).2.2.2.1.trans_eq size.symm
  have partials := (widths a).2.2.2.2.trans_eq size.symm
  have bits := (geometry a).2.2.2.2.1.trans_eq size.symm
  rcases hit with (⟨b,row⟩|previous)|path
  · exact .inl ⟨b,QuadCompress.matrix_read inner,row⟩
  · exact .inr (.inl (shared_paths outer bits previous))
  · exact .inr (.inr (shared_paths partials bits path))

theorem initial_report {x : Input} {s cells u cells' u' : Array F} {h k : Header}
    (bad : initialBad x s h k cells u cells' u') :
    initialHash x h k ∨ initialRows x.profile s cells u cells' u' :=
  bad.2.2.2.imp_right (initial_rows (QuadSetup.derive_size bad.1))

theorem child_report {x : Input} {s u v u' v' : Array F} {h k : Second.Header}
    (bad : childBad x s h k u v u' v') :
    childHash h k ∨ childRows x.profile s u v u' v' :=
  bad.2.2.2.imp_right (child_rows (QuadSetup.derive_size bad.1))

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
