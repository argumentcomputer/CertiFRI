import CryptixProofs.CertiAkita.DirectFoldReport
import CryptixProofs.CertiAkita.DirectExtractRegistryRows
import CryptixProofs.CertiAkita.QuadSuccessorRadixBinding

/-!
# Returning the two outer actions to base-field columns

There are four signed digits per compact source coordinate and
one per carried coordinate. Outside the range of physical image
rows the expansion by 2184 must never be used.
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

def packedWords (t : Shape) (u : Array F) :=
  Array.ofFn fun i : Fin t.rows => project (part u i.val)

theorem packed_at (t : Shape) (u : Array F) {i : ℕ} (h : i < t.rows) :
    (packedWords t u).getD i 0 = project (part u i) := by
  simp only [packedWords,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left h,Option.getD_some]

theorem signed_eq (t : Shape) (u : Array F) {i : ℕ} (h : i < t.rows) :
    signed u i = cell (packedWords t u) i := by
  rw [signed,cell,packed_at _ _ h,scalar_project,QuadSuccessor.Nibble.project]
  simp only [cell,part,Reduction.Projection.scalar,QuadField.model_embed,QuadField.scalar_nat,
    Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,map_add,map_ofNat,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  norm_num
  ring

theorem packed_range {t : Shape} {u : Array F} (hit : Ranged t u)
    {i : ℕ} (h : i < t.rows) : balanced ((packedWords t u).getD i 0) = true := by
  rw [packed_at _ _ h,QuadSuccessor.Nibble.balanced_project]
  refine ⟨_,scalar_project _,fun j => (QuadSuccessor.Nibble.roots _).mpr ?_⟩
  exact hit.1 _ (by omega)

theorem carried_range {t : Shape} {u : Array F} (hit : Ranged t u)
    {i : ℕ} (h : i < 4*t.rows) : balanced (u.getD i 0) = true := by
  have bound := QuadSuccessor.Radix16.small_bound ((QuadSuccessor.Radix16.small_iff _).mpr (hit.1 i h))
  exact (QuadSuccessor.balanced_iff _).mpr (by omega)

def rowAction (s v : Array F) (start count : ℕ) (i : Fin 256) :=
  algebraMap K L (scalar (Poly.action (QuadCompress.matrix s 256 count)
    (load v (start*256)) 0 i))

theorem action_eq (s v : Array F) (start count : ℕ) (i : Fin 256) (x : Panel)
    (reads : ∀ j : Fin count, ∀ k : Fin 256,
      x (start+j.val) k = cell v ((start+j.val)*256+k.val)) :
    pathAction s start count i x = rowAction s v start count i := by
  rw [pathAction_apply,rowAction,QuadMatrixCommit.action_field,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have read (k : Fin 256) :
      x (start+j.val) k =
        algebraMap K L (scalar (load v (start*256) (n:=count) j k)) := by
    rw [reads,cell,load,Nat.add_mul]
  have mat (k : Fin 256) : setupBlock s j.val k =
      algebraMap K L (scalar (QuadCompress.matrix s 256 count 0 j k)) := by
    rw [setupBlock,QuadField.model_embed,QuadCompress.matrix_eq,Nat.mul_comm j.val]
    by_cases valid : 256*j.val+k.val < s.size
    · rw [getElem!_pos s _ valid,Array.getElem_eq_getD 0]
    · rw [getElem!_neg s _ valid,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega)]
      rfl
  rw [QuadTrace.convolution,QuadTrace.convolution,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold QuadTrace.convolutionTerm
  split <;> simp only [read,mat,QuadProduct.lift,map_neg,map_mul]

theorem source_action (a : Profile) (s u : Array F) (start count : ℕ)
    (fit : (start+count)*256 ≤ (shape .first a).rows) (i : Fin 256) :
    sourceAction a s u start count i =
      rowAction s (packedWords (shape .first a) u) start count i := by
  apply action_eq
  intro j k
  have room := (shape .first a).fits.1
  rw [compact_at _ _ _ _ _ (DigitCheck.first_shape a).1 (by omega),signed_eq (shape .first a) _ (by omega)]

theorem child_action (a : Profile) (s u : Array F) (start count : ℕ)
    (fit : (start+count)*256 ≤ 4*(shape .second a).rows) (i : Fin 256) :
    childAction a s u start count i = rowAction s u start count i := by
  apply action_eq
  intro j k
  have room := (shape .second a).fits.2.1
  unfold Shape.active at room
  exact plain_at _ _ _ _ (by omega)

end Cryptix.CertiAkita.Direct.Product.Fold
