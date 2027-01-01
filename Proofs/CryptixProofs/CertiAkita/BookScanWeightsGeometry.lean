import CryptixProofs.CertiAkita.BookScanWeightsTable

/-!
# Pinned setup lane geometry

Every active view is a matrix prefix in common coefficient rings.
The Z, E and T segments occupy consecutive, non-overlapping ranges
and every logical B slice fits its physical matrix.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookScan.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_zero scalar_add scalar_one scalar_sub)
open BookRhs (basis)
open BookSetup (ratio aColumns bColumns bStride dColumns nSlices)
open BookOracle (Plan high)

open BookSetup (need maxBlocks aCount bCount dCount)
open BookWire (Profile)

def Geometry (p : Plan) : Prop :=
  (0 < ratio p ∧ 0 < aColumns p ∧ 0 < bColumns p ∧ 0 < p.width) ∧
  (aColumns p * p.shape.depth * ratio p = p.zLen / p.width ∧
   p.zLen / p.width + dColumns p = (p.zLen + p.eLen) / p.width ∧
   (p.zLen + p.eLen) / p.width + p.shape.blocks * bStride p = p.body / p.width) ∧
  (startBlock p 0 = 0 ∧ startBlock p (nSlices p) = p.shape.blocks ∧
   ∀ s : Fin (nSlices p), startBlock p s.val ≤ startBlock p (s.val+1) ∧
     startBlock p (s.val+1) ≤ p.shape.blocks ∧
     startBlock p (s.val+1) - startBlock p s.val ≤ maxBlocks p) ∧
  (aCount p = p.innerRows * (ratio p * aColumns p) * p.width ∧
   bCount p = p.rhs.cmRows * bColumns p * p.width ∧
   dCount p = dColumns p * p.width) ∧
  need p / p.width = max (p.innerRows * (ratio p * aColumns p))
    (max (p.rhs.cmRows * bColumns p) (dColumns p))

instance geometryDecidable (p : Plan) : Decidable (Geometry p) := by
  unfold Geometry
  infer_instance

theorem pinned (profile : Profile) :
    (List.range (BookOracle.shapes profile).size).all (fun i =>
      match BookOracle.plan? profile i with
      | none => false
      | some p => decide (Geometry p)) = true := by
  cases profile <;> decide +kernel

theorem geometry {profile : Profile} {i : ℕ} {p : Plan}
    (selected : BookOracle.plan? profile i = some p) : Geometry p := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp selected
  have size := (Array.getElem?_eq_some_iff.mp read).choose
  have ok := List.all_eq_true.mp (pinned profile) i (List.mem_range.mpr size)
  rw [selected] at ok
  exact of_decide_eq_true ok

def Active (p : Plan) (i : ℕ) : Prop :=
  i / (ratio p * aColumns p) < p.innerRows ∨ i / bColumns p < p.rhs.cmRows ∨ i < dColumns p

theorem Geometry.active_iff {p : Plan} (h : Geometry p) (i : ℕ) :
    Active p i ↔ i < need p / p.width := by
  rw [Active,Nat.div_lt_iff_lt_mul (Nat.mul_pos h.1.1 h.1.2.1),
    Nat.div_lt_iff_lt_mul h.1.2.2.1,h.2.2.2.2,lt_max_iff,lt_max_iff]

theorem pair_lt {i n j m : ℕ} (hi : i < n) (hj : j < m) : i*m+j < n*m := by
  have le := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at le
  exact (Nat.add_lt_add_left hj _).trans_le le

theorem Geometry.slice {p : Plan} (h : Geometry p) {s : ℕ} (hs : s < nSlices p) :
    startBlock p s ≤ startBlock p (s+1) ∧
    startBlock p (s+1) ≤ p.shape.blocks ∧
    (startBlock p (s+1) - startBlock p s) * bStride p ≤ bColumns p := by
  obtain ⟨lo,hi,count⟩ := h.2.2.1.2.2 ⟨s,hs⟩
  exact ⟨lo,hi,Nat.mul_le_mul_right _ count⟩

structure Covered (p : Plan) (e : Book.Equation) (setup : Array F) : Prop where
  shape : Geometry p
  enough : need p ≤ setup.size
  whole : need p % p.width = 0
  kernel_size : (prepare p e).kernel.size = p.width
  body : p.body / p.width ≤ 2^(high e.body.challenges p.level.lowBits).size
  rows : 1 + p.innerRows + nSlices p * p.rhs.cmRows < 2^e.stage.prepared.tau1.size

theorem coverage {profile : Profile} {i : ℕ} {p : Plan} {e : Book.Equation} {setup : Array F}
    (selected : BookOracle.plan? profile i = some p)
    (fit : fits p (prepare p e) setup = true) : Covered p e setup := by
  rw [fits,decide_eq_true_iff] at fit
  obtain ⟨enough,whole,kernelSize,_,_,addr,rowBound⟩ := fit
  simp only [prepare,eqs_size] at addr rowBound
  refine ⟨geometry selected,enough,whole,kernelSize,?_,rowBound⟩
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm]
  exact addr

end Cryptix.CertiAkita.BookScan.Model
