import CryptixProofs.CertiAkita.DirectTailBindingRows

/-!
# Binding alternatives for the packed-tail commitment

Two distinct matching arrays determine a disagreement in an identity
row, the eight-plane row or one of the two negative binary rows. For
the shared-row statement the setup must cover the longest prefix. A
setup receipt supplies that condition. No assumed security estimate
enters these deterministic implications.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (F)
open QuadSuccessor (Columns RowConflict)
open Product.Physical.Pair (SharedRow)

def Conflict (a : Profile) (s u v : Array F) :=
  (∃ b : Fin (commitRows a), RowConflict (QuadCompress.matrix s 256 256)
    (commitBlock u b.val) (commitBlock v b.val) (2*(2^53-1))) ∨
  RowConflict (QuadCompress.matrix s 256 (8*commitRows a))
    (expanded a s u) (expanded a s v) 65535 ∨
  RowConflict (QuadCompress.matrix s 32 1024) (firstBits a s u) (firstBits a s v) 1 ∨
  RowConflict (QuadCompress.matrix s 16 256) (secondBits a s u) (secondBits a s v) 1

def SharedConflict (a : Profile) (s u v : Array F) :=
  (∃ b : Fin (commitRows a), SharedRow s
    (commitBlock u b.val) (commitBlock v b.val) (2*(2^53-1))) ∨
  SharedRow s (expanded a s u) (expanded a s v) 65535 ∨
  SharedRow s (firstBits a s u) (firstBits a s v) 1 ∨
  SharedRow s (secondBits a s u) (secondBits a s v) 1

variable {a : Profile} {s u v : Array F} {cm : Image}

theorem binding (left : Matches a s cm u) (right : Matches a s cm v) (ne : u ≠ v) :
    Conflict a s u v := by
  obtain ⟨lu,wu,pu⟩ := left
  obtain ⟨lv,wv,pv⟩ := right
  by_cases outer : commitRow a s u = commitRow a s v
  · obtain ⟨b,diff⟩ := different_block lu lv ne
    by_cases eq : ∀ k : Fin 256,
        Poly.action (QuadCompress.matrix s 256 256) (commitBlock u b.val) 0 k =
        Poly.action (QuadCompress.matrix s 256 256) (commitBlock v b.val) 0 k
    · exact .inl ⟨b,diff,funext eq,commit_difference wu wv b.val⟩
    · have distinct : expanded a s u ≠ expanded a s v := fun same => eq (expanded_same same b)
      exact .inr (.inl (expanded_conflict distinct outer))
  · by_cases mid : QuadCompress.first s (commitRow a s u) = QuadCompress.first s (commitRow a s v)
    · exact .inr (.inr (.inl (binary_conflict (by decide : 1024*32 = 128*256) outer mid)))
    · exact .inr (.inr (.inr (binary_conflict (by decide : 256*16 = 128*32)
        mid (pu.trans pv.symm))))

private theorem shared {d n r : ℕ} {x y : Columns d n} (room : n*d ≤ s.size)
    (hit : RowConflict (QuadCompress.matrix s d n) x y r) : SharedRow s x y r :=
  ⟨QuadCompress.matrix_read room,hit⟩

theorem Conflict.sharedRows (hit : Conflict a s u v) (room : 8*commitRows a*256 ≤ s.size) :
    SharedConflict a s u v := by
  have first := (commit_shape a).2.2.2.1.trans room
  rcases hit with ⟨b,h⟩|h|h|h
  · exact .inl ⟨b,shared first h⟩
  · exact .inr (.inl (shared room h))
  · exact .inr (.inr (.inl (shared (by omega) h)))
  · exact .inr (.inr (.inr (shared (by omega) h)))

theorem binding_shared (room : 8*commitRows a*256 ≤ s.size)
    (left : Matches a s cm u) (right : Matches a s cm v) (ne : u ≠ v) :
    SharedConflict a s u v :=
  (binding left right ne).sharedRows room

theorem binding_receipt (pin : QuadSetup.Receipt a.capacity s)
    (left : Matches a s cm u) (right : Matches a s cm v) (ne : u ≠ v) :
    SharedConflict a s u v :=
  binding_shared ((commit_shape a).2.2.2.2.trans_eq pin.size.symm) left right ne

open ExtractRegistry (Basis World)
open OracleSplit (hide)

theorem Route.binding_seen {W : Type} (r : Route W) (x : Input) (s : Array F)
    (read : Basis W → Array F) (pin : QuadSetup.Receipt x.profile.capacity s)
    {l t : World W} (left : r.Seen x s read l) (right : r.Seen x s read t)
    (same : r.key l = r.key t) (different : read l.2 ≠ read t.2) :
    hide region l.1 = hide region t.1 ∧ SharedConflict x.profile s (read l.2) (read t.2) := by
  obtain ⟨outside,one,two,diff⟩ := r.same_commit x s read left right same different
  exact ⟨outside,binding_receipt pin one two diff⟩

end Cryptix.CertiAkita.Direct.Tail.Replay
