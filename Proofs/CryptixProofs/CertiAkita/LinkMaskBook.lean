import CryptixProofs.CertiAkita.LinkMaskOverlay

/-!
# Masking leaves the absorption sequence unchanged

Only the final counter stream can switch domains. The digest used
to select the stream is precisely the original final step output.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical


variable {M W : Type} {k : ℕ}

theorem book_overlay (color : Color) (H : Oracle M k) (G : Frozen k)
    (fs : Steps M) (ms : List M) (d : Digest64) :
    book (overlay color H G) fs ms d = book H fs ms d := by
  induction fs generalizing ms d with
  | nil => rfl
  | cons f fs ih => rw [book,book,overlay_step,ih]

theorem hit_overlay_red (test : List M → Row k → Prop) (fs : W → Steps M) (d : Digest64)
    (w : W) {color : Color} (H : Oracle M k) (G : Frozen k)
    (red : color (book H (fs w) [] d).2 = 0) :
    hit test fs d w (overlay color H G) ↔ hit test fs d w H := by
  simp only [hit,book_overlay,overlay_red H G red]

theorem hit_overlay_frozen (test : List M → Row k → Prop) (fs : W → Steps M) (d : Digest64)
    (w : W) {color : Color} (H : Oracle M k) (G : Frozen k)
    (other : color (book H (fs w) [] d).2 ≠ 0) :
    hit test fs d w (overlay color H G) ↔
      test (book H (fs w) [] d).1 (fun i => G ((book H (fs w) [] d).2,i)) := by
  simp only [hit,book_overlay,overlay_frozen H G other]

end Cryptix.CertiAkita.Qrom.Chain
