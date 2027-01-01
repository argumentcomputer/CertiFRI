import CryptixProofs.CertiAkita.DirectFoldRecompose

/-!
# Same-setup alternatives for the four hidden image paths

A different checked opening under the same payload produces an
explicit disagreement in one of the three shared matrices. For
the carried path both main inputs use signed nibbles. This gives
a difference radius of 15, with radius 1 on both binary matrices.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open QuadSuccessor (Columns balanced negativeBit decodeBits load Each)
open QuadSuccessor.Radix16 (part project scalar_project small small_iff)
open QuadField (scalar)

open QuadSuccessor (Path RowConflict)
open QuadSuccessor.Radix16 (small_difference planes_small)
open ExtractRegistry (images blocks)

variable {w : ℕ} {s : Array F} {cm : Image} {p q : QuadSuccessor.Path w}

def NarrowConflict (s : Array F) (p q : QuadSuccessor.Path w) :=
  RowConflict (QuadMatrixCommit.matrix s 256 w) p.main q.main 15 ∨
  RowConflict (QuadCompress.matrix s 32 1024) p.first q.first 1 ∨
  RowConflict (QuadCompress.matrix s 16 256) p.second q.second 1

theorem Checked.compare (hp : Checked p s cm) (hq : Checked q s cm) :
    p = q ∨ QuadSuccessor.Path.Conflict s p q :=
  QuadSuccessor.Path.binding hp.ranges hq.ranges hp.equations hq.equations

theorem Checked.narrow (hp : Checked p s cm) (hq : Checked q s cm)
    (sp : Each small p.main) (sq : Each small q.main) : p = q ∨ NarrowConflict s p q := by
  rcases hp.compare hq with same|main|bits
  · exact .inl same
  · exact .inr (.inl ⟨main.different,main.same,small_difference sp sq⟩)
  · exact .inr (.inr bits)

theorem child_main_small (a : Profile) (v : Array F) (range : Ranged (shape .second a) v) :
    Each small (childF a v).main ∧ Each small (childH a v).main := by
  have room : ((5*1024*4+64*Second.blocks a)+128*Second.blocks a)*256 ≤
      4*(shape .second a).rows := by cases a <;> decide +kernel
  have first := child_width a
  have second := half_width a
  constructor
  · intro j k
    apply (QuadSuccessor.Radix16.small_iff _).mpr
    exact range.1 ((5*1024*4+64*Second.blocks a)*256+j.val*256+k.val) (by omega)
  · intro j k
    apply (QuadSuccessor.Radix16.small_iff _).mpr
    exact range.1 (5*1024*4*256+j.val*256+k.val) (by omega)

def initialF (a : Profile) (s cells : Array F) :=
  QuadSuccessor.Path.canonical s (QuadMatrixCommit.images s cells a.width a.width) (4*a.width)

def previousF (a : Profile) (s u : Array F) :=
  let t := shape .first a
  QuadSuccessor.Radix16.path s (images t s u) (blocks t)

theorem initial_checked {x : Input} {cells : Array F} (ok : commit? x s cells = some cm) :
    Checked (initialF x.profile s cells) s cm := by
  rw [← (commit_iff.mp ok).2.2.2]
  exact ⟨QuadSuccessor.Path.canonical_ranged ..,QuadSuccessor.Path.canonical_eqns ..⟩

theorem previous_checked (a : Profile) {u : Array F}
    (ok : ExtractRegistry.commit (shape .first a) s u = cm) :
    Checked (previousF a s u) s cm := by
  rw [← ok]
  exact ⟨QuadSuccessor.Radix16.path_ranged ..,QuadSuccessor.Radix16.path_equations ..⟩

variable {front : Front} {b : Packet} {H : Hash} {r : Record}
    {g : Frame front b H r} {u v : Array F}

theorem Frame.left_shape (g : Frame front b H r) (ran : Ran (pipeline front) b H r) :
    r.left.schema = shape .first g.parent.x.profile := by
  have pick := ran.1
  rw [Sequential.select,g.entered,Option.map_some] at pick
  rw [← Option.some.inj pick,g.bound]
  rfl

theorem Frame.right_shape (g : Frame front b H r) (ran : Ran (pipeline front) b H r) :
    r.right.schema = shape .second g.child.a := by
  have pick := ran.2.2.1
  rw [Sequential.select,g.joined,Option.map_some] at pick
  rw [← Option.some.inj pick,g.profile]
  rfl

theorem ParentReport.checked (report : ParentReport g u) (run : Ran (pipeline front) b H r) :
    Checked (sourceF g.parent.x.profile u) g.table g.parent.cm ∧
      Checked (sourceH g.parent.x.profile u) g.table g.parent.opening :=
  source_checked _ _ _ report.paths (g.left_shape run ▸ report.values.signed)

theorem ChildReport.checked (report : ChildReport g v) (run : Ran (pipeline front) b H r) :
    Checked (childF g.child.a v) g.table g.child.previous.cm ∧
      Checked (childH g.child.a v) g.table g.child.opening :=
  child_checked _ _ _ report.paths (g.right_shape run ▸ report.values.signed)

end Cryptix.CertiAkita.Direct.Product.Fold
