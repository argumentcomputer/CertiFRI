import CryptixProofs.CertiAkita.DirectFoldPhysical

/-!
# From the projected binary equations to actual carried paths

The main columns and both signed bit matrices are loaded at their
physical offsets. All three matrices have exactly the rows needed
by the existing successor binding lemma.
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

def path (t : Shape) (u v : Array F) (w start fst snd : ℕ) : QuadSuccessor.Path w :=
  ⟨load v (start*256),load u (4*t.rows+fst),load u (4*t.rows+snd)⟩

structure Checked {w : ℕ} (p : QuadSuccessor.Path w) (s : Array F) (cm : Image) : Prop where
  ranges : p.Ranged
  equations : p.Equations s cm

theorem checked {t : Shape} {s u v : Array F} {fst snd start count w : ℕ}
    {cm : Image} {action : Fin 256 → L}
    (eq : BinaryEquations t u s fst snd cm action)
    (bits : BinaryRanged t u fst snd)
    (width : count = 8*w)
    (reads : ∀ i, action i = rowAction s v start count i)
    (bounds : ∀ k, k < (start+count)*256 → balanced (v.getD k 0) = true) :
    Checked (path t u v w start fst snd) s cm := by
  subst count
  refine ⟨⟨?_,bits.left,bits.right⟩,⟨?_,eq.compressed,eq.payload⟩⟩
  · intro j k
    exact bounds (start*256+j.val*256+k.val) (by omega)
  · intro i
    apply (algebraMap K L).injective
    have d := (eq.decoded i).trans (reads i)
    rw [path,QuadMatrixCommit.matrix_eq]
    exact d

def sourceF (a : Profile) (u : Array F) :=
  let t := shape .first a
  path t u (packedWords t u) (4*a.width) (112*a.width) 0 65536

def sourceH (a : Profile) (u : Array F) :=
  let t := shape .first a
  path t u (packedWords t u) (2*a.width) (96*a.width) 32768 69632

def childF (a : Profile) (v : Array F) :=
  path (shape .second a) v v (16*ExtractRegistry.blocks (shape .first a))
    (5*1024*4+64*Second.blocks a) 0 65536

def childH (a : Profile) (v : Array F) :=
  path (shape .second a) v v (16*(Second.blocks a/2)) (5*1024*4) 32768 69632

theorem source_checked (h : Header) (s u : Array F) (paths : SourcePaths h s u)
    (range : Ranged (shape .first h.x.profile) u) :
    Checked (sourceF h.x.profile u) s h.cm ∧
    Checked (sourceH h.x.profile u) s h.opening := by
  let a := h.x.profile
  have room : (112*a.width+32*a.width)*256 ≤ (shape .first a).rows := by
    rw [(DigitCheck.first_shape a).2.2.2.1];omega
  have room' : (96*a.width+16*a.width)*256 ≤ (shape .first a).rows := by
    generalize a = a'
    cases a' <;> decide +kernel
  obtain ⟨lo,hi⟩ := binary_ranges range
  constructor
  · exact checked paths.1 lo (by omega : 32*a.width = 8*(4*a.width))
      (source_action a s u _ _ room) (fun _ hk => packed_range range (hk.trans_le room))
  · exact checked paths.2 hi (by omega : 16*a.width = 8*(2*a.width))
      (source_action a s u _ _ room') (fun _ hk => packed_range range (hk.trans_le room'))

theorem child_width (a : Profile) :
    128*Second.blocks a = 8*(16*ExtractRegistry.blocks (shape .first a)) := by
  cases a <;> decide +kernel

theorem half_width (a : Profile) :
    64*Second.blocks a = 8*(16*(Second.blocks a/2)) := by
  cases a <;> decide +kernel

theorem child_checked (h : Second.Header) (s v : Array F) (paths : ChildPaths h s v)
    (range : Ranged (shape .second h.a) v) :
    Checked (childF h.a v) s h.previous.cm ∧
    Checked (childH h.a v) s h.opening := by
  let a := h.a
  have room : ((5*1024*4+64*Second.blocks a)+128*Second.blocks a)*256 ≤
      4*(shape .second a).rows := by
    generalize a = a'
    cases a' <;> decide +kernel
  have room' : (5*1024*4+64*Second.blocks a)*256 ≤ 4*(shape .second a).rows := by
    generalize a = a'
    cases a' <;> decide +kernel
  obtain ⟨lo,hi⟩ := binary_ranges range
  constructor
  · exact checked paths.1 lo (child_width a) (child_action a s v _ _ room)
      (fun _ hk => carried_range range (hk.trans_le room))
  · exact checked paths.2 hi (half_width a)
      (child_action a s v _ _ room') (fun _ hk => carried_range range (hk.trans_le room'))

end Cryptix.CertiAkita.Direct.Product.Fold
