import CryptixProofs.CertiAkita.DirectFoldBaseRows

/-!
# Canonical paths for both partial-evaluation vectors

Store the real quarter and then the imaginary quarter for each
block. The first path uses eight signed radix-65536 digits per
coordinate. The carried path uses 32 signed radix-16 digits.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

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

open QuadField (p)
open QuadPartial (plane)
open QuadSuccessor (Path)
open QuadSuccessor.Radix16 (outer)

def serial {n : ℕ} (v : Fin n → Fin 256 → L) :=
  Array.ofFn fun k : Fin (n*2*256) =>
    plane (v ⟨k.val/512,by omega⟩ ⟨k.val%256,by omega⟩) ⟨k.val/256%2,by omega⟩

theorem serial_at {n : ℕ} (v : Fin n → Fin 256 → L) (b : Fin n) (t : Fin 2) (j : Fin 256) :
    (serial v).getD ((2*b.val+t.val)*256+j.val) 0 = plane (v b j) t := by
  have valid : (2*b.val+t.val)*256+j.val < n*2*256 := by omega
  simp only [serial,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left valid,
    Option.getD_some]
  congr 2 <;> first | omega | (apply Fin.ext; dsimp only; omega)

theorem coordinates (z : L) :
    algebraMap K L (scalar (plane z 0)) + model QuadField.u * algebraMap K L (scalar (plane z 1)) = z := by
  have eq := QuadPartial.coordinates z
  rw [Fin.sum_univ_two] at eq
  simpa only [QuadPartial.beta,Fin.val_zero,Fin.val_one,ite_true,one_mul,
    ite_eq_right (show ¬ (1:ℕ) = 0 by decide),QuadField.model_u] using eq

def ref₁ (h : Header) (cells : Array F) :=
  serial (MLE.planes h.x.profile cells (h.q.point.map model))

def ref₂ (h : Second.Header) (u : Array F) :=
  serial (previousPlanes h.a u (h.previous.point.map model))

def payload₁ (s : Array F) (h : Header) (cells : Array F) :=
  QuadCompress.compress s (QuadMatrixCommit.row s (ref₁ h cells) 256 (2*h.x.profile.width) 0)

def payload₂ (s : Array F) (h : Second.Header) (u : Array F) :=
  QuadCompress.compress s (outer s (ref₂ h u) (Second.blocks h.a/2))

def canonical₁ (s : Array F) (h : Header) (cells : Array F) :=
  Path.canonical s (ref₁ h cells) (2*h.x.profile.width)

def canonical₂ (s : Array F) (h : Second.Header) (u : Array F) :=
  QuadSuccessor.Radix16.path s (ref₂ h u) (Second.blocks h.a/2)

theorem valid₁ (s : Array F) (h : Header) (cells : Array F) :
    Checked (canonical₁ s h cells) s (payload₁ s h cells) :=
  ⟨Path.canonical_ranged ..,Path.canonical_eqns ..⟩

theorem valid₂ (s : Array F) (h : Second.Header) (u : Array F) :
    Checked (canonical₂ s h u) s (payload₂ s h u) :=
  ⟨QuadSuccessor.Radix16.path_ranged ..,QuadSuccessor.Radix16.path_equations ..⟩

private theorem gadget_sum (b : F) (n : ℕ) (f : ℕ → F) :
    algebraMap K L (scalar (Gadget.decode b n f)) =
      ∑ i : Fin n, algebraMap K L (scalar b) ^ i.val * algebraMap K L (scalar (f i.val)) := by
  induction n generalizing f with
  | zero => simp [Gadget.decode]
  | succ n ih =>
    rw [Gadget.decode,QuadField.scalar_add,QuadField.scalar_mul,map_add,map_mul,ih,
      Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.val_succ,pow_succ',mul_assoc]

theorem radix₁₆ (x : F) :
    (∑ i : Fin 32, (16 : L)^i.val * algebraMap K L (scalar (Gadget.balanced 8 32 x i.val))) =
      algebraMap K L (scalar x) := by
  have z := gadget_sum (Fin.ofNat p (2*8)) 32 (Gadget.balanced 8 32 x)
  rw [Gadget.decode_balanced 8 32 _ (by decide) (by decide +kernel),
    show scalar (Fin.ofNat p (2*8)) = 16 from rfl,map_ofNat] at z
  exact z.symm

end Cryptix.CertiAkita.Direct.Product.Fold
