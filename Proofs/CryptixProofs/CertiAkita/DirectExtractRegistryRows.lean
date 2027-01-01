import CryptixProofs.CertiAkita.DirectSequenceQrom
import CryptixProofs.CertiAkita.QuadSuccessorRadixBinding

/-!
# Shared-setup alternatives for both direct hidden arrays

The first carry uses 1,024 positions per block, the second 256.
Both feed exactly the same radix-16 outer row and two binary paths.
This comparison takes an explicit *weak* input bound, distinct from
the signed nibble range established by the direct sum-checks.
-/
noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry
open scoped Classical

open DigitCheck (Edge Shape Ticket)
open QuadField (p F scalar)
open Cryptix.CertiAkita.Direct.Sequential (Record Book Packet Ran Owed Conclusions Surround)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

open QuadSuccessor (Columns RowConflict)

def positions (e : Edge) : ℕ := match e with
  | .first => 1024
  | .second => 256

def blocks (s : Shape) : ℕ := match s.edge with
  | .first => if s.wide then 256 else 128
  | .second => if s.wide then 128 else 64

theorem capacity (s : Shape) :
    s.active ≤ blocks s * positions s.edge * 1024 ∧
    blocks s * positions s.edge * 1024 = 2^(s.n+2) ∧
    positions s.edge * 1024 ≤ (if s.wide then 8388608 else 4194304) ∧
    32 * blocks s * 1024 ≤ (if s.wide then 8388608 else 4194304) := by
  obtain ⟨e,b⟩ := s
  cases e <;> cases b <;> decide +kernel

def matrix (s : Shape) (setup : Array F) : RingMatrix p 1024 1 (positions s.edge) :=
  Poly.setupMatrix (fun i => setup.getD i 0) 1024 1 (positions s.edge)

def block (s : Shape) (u : Array F) (b : Fin (blocks s)) : Columns 1024 (positions s.edge) :=
  fun j k => u.getD ((b.val*positions s.edge+j.val)*1024+k.val) 0

def images (s : Shape) (setup u : Array F) : Array F :=
  (Vector.ofFn fun b : Fin (blocks s) =>
    Poly.Packed.row (matrix s setup 0) (block s u b)).flatten.toArray

def commit (s : Shape) (setup u : Array F) : Image :=
  QuadCompress.compress setup (QuadSuccessor.Radix16.outer setup (images s setup u) (blocks s))

def Bounded (radius : ℕ) (u : Array F) :=
  ∀ i, (scalar (u.getD i 0)).valMinAbs.natAbs ≤ radius

def Matches (s : Shape) (setup : Array F) (radius : ℕ) (cm : Image) (u : Array F) :=
  u.size = s.active ∧ Bounded radius u ∧ commit s setup u = cm

def Conflict (s : Shape) (setup : Array F) (radius : ℕ) (u v : Array F) :=
  (∃ b, RowConflict (matrix s setup) (block s u b) (block s v b) (2*radius)) ∨
  QuadSuccessor.Radix16.PathConflict setup (images s setup u) (images s setup v) (blocks s)

variable {s : Shape} {setup u v : Array F} {radius : ℕ} {cm : Image}

private theorem blocks_eq (hu : u.size = s.active) (hv : v.size = s.active)
    (same : ∀ b, block s u b = block s v b) : u = v := by
  apply Array.ext (hu.trans hv.symm)
  intro i hi hj
  have fit := (hi.trans_eq hu).trans_le (capacity s).1
  obtain ⟨⟨⟨b,j⟩,k⟩,addr⟩ :=
    (QuadMatrixCommit.grid (positions s.edge) (blocks s)).surjective ⟨i,fit⟩
  have idx := congrArg Fin.val addr
  rw [QuadMatrixCommit.grid_index] at idx
  have entry := congrFun (congrFun (same b) j) k
  rw [block,block,idx,← Array.getElem_eq_getD (h:=hi),← Array.getElem_eq_getD (h:=hj)] at entry
  exact entry

theorem images_at (s : Shape) (setup u : Array F) (b : Fin (blocks s)) (k : Fin 1024) :
    (images s setup u).getD (b.val*1024+k.val) 0 =
    Poly.action (matrix s setup) (block s u b) 0 k := by
  have len : (images s setup u).size = blocks s * 1024 := Vector.size_toArray _
  have lt : b.val*1024+k.val < (images s setup u).size := by omega
  rw [← Array.getElem_eq_getD (h:=lt)]
  simp only [images,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (b.val*1024+k.val)/1024 = b.val by omega,
    show (b.val*1024+k.val)%1024 = k.val by omega]
  exact Poly.Packed.row_correct _ _ 0 k

theorem binding (room : 2*(2*radius) < p)
    (left : Matches s setup radius cm u) (right : Matches s setup radius cm v)
    (ne : u ≠ v) : Conflict s setup radius u v := by
  obtain ⟨lu,bu,pu⟩ := left
  obtain ⟨lv,bv,pv⟩ := right
  unfold commit at pu pv
  rcases QuadSuccessor.Radix16.path_cases pu pv with eq | hit
  · left
    have diff : ¬∀ b, block s u b = block s v b := fun e => ne (blocks_eq lu lv e)
    obtain ⟨b,distinct⟩ := not_forall.mp diff
    refine ⟨b,distinct,?_,?_⟩
    · funext k
      rw [← images_at,← images_at]
      let j : Fin (4*blocks s) := ⟨(b.val*1024+k.val)/256,by omega⟩
      let r : Fin 256 := ⟨k.val%256,by omega⟩
      have addr : j.val*256+r.val = b.val*1024+k.val := by dsimp [j,r];omega
      have value := QuadSuccessor.Radix16.recover_at eq j r
      rwa [addr] at value
    · intro j k
      apply QuadSuccessor.diff_le room
      let i := (b.val * positions s.edge+j.val)*1024+k.val
      have a := bu i
      have d := bv i
      change ((scalar (u.getD i 0)).valMinAbs - (scalar (v.getD i 0)).valMinAbs).natAbs ≤ _
      omega
  · exact .inr hit

end Cryptix.CertiAkita.Direct.ExtractRegistry
