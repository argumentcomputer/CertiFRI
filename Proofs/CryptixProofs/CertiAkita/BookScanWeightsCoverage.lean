import CryptixProofs.CertiAkita.BookScanWeightsGeometry

/-!
# Coverage of the public setup and active lane addresses

The physical matrix prefixes cover precisely the scanned common
rings. Every scalar offset has a unique ring and coefficient index,
including the last partial slice of B. All activated Boolean-table
accesses are in range in the Z, E and T segments.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookScan.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_zero scalar_add scalar_one scalar_sub)
open BookRhs (basis)
open BookSetup (ratio aColumns bColumns bStride dColumns nSlices)
open BookOracle (Plan high)

open BookSetup (need)

variable {p : Plan} {e : Book.Equation} {setup : Array F}
  {i j r s col digit lane : ℕ}

theorem Covered.setup_cell (h : Covered p e setup)
    (hi : Active p i) (hj : j < p.width) :
    i < need p / p.width ∧ j < (prepare p e).kernel.size ∧
      i * p.width + j < need p ∧ i * p.width + j < setup.size := by
  have live := (h.shape.active_iff i).mp hi
  have inRange := (pair_lt live hj).trans_le (Nat.div_mul_le_self _ _)
  exact ⟨live,h.kernel_size.symm ▸ hj,inRange,inRange.trans_le h.enough⟩

theorem Covered.coefficient (h : Covered p e setup) {k : ℕ} (hk : k < need p) :
    Active p (k / p.width) ∧ k % p.width < p.width ∧
      k / p.width * p.width + k % p.width = k := by
  have pos := h.shape.1.2.2.2
  refine ⟨(h.shape.active_iff _).mpr ?_,Nat.mod_lt _ pos,?_⟩
  · rw [Nat.div_lt_iff_lt_mul pos,Nat.div_mul_self_eq_mod_sub_self,h.whole,Nat.sub_zero]
    exact hk
  · rw [Nat.mul_comm,Nat.div_add_mod]

theorem coefficient_inverse (i : ℕ) (hj : j < p.width) :
    (i * p.width + j) / p.width = i ∧ (i * p.width + j) % p.width = j := by
  have pos : 0 < p.width := (Nat.zero_le _).trans_lt hj
  constructor
  · rw [Nat.add_comm,Nat.mul_comm i,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hj,
      Nat.zero_add]
  · rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]

theorem Covered.z_bound (h : Covered p e setup) (hc : col < aColumns p)
    (hd : digit < p.shape.depth) (hl : lane < ratio p) :
    (col * p.shape.depth + digit) * ratio p + lane < p.zLen / p.width ∧
    (col * p.shape.depth + digit) * ratio p + lane <
      2^(high e.body.challenges p.level.lowBits).size := by
  have bound := pair_lt (pair_lt hc hd) hl
  obtain ⟨z,eLen,t⟩ := h.shape.2.1
  rw [z] at bound
  refine ⟨bound,bound.trans_le (le_trans ?_ h.body)⟩
  rw [← t,← eLen]
  exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem Covered.e_bound (h : Covered p e setup) (hi : i < dColumns p) :
    p.zLen / p.width + i < (p.zLen + p.eLen) / p.width ∧
    p.zLen / p.width + i < 2^(high e.body.challenges p.level.lowBits).size := by
  obtain ⟨_,eLen,t⟩ := h.shape.2.1
  have bound := Nat.add_lt_add_left hi (p.zLen / p.width)
  rw [eLen] at bound
  refine ⟨bound,bound.trans_le (le_trans ?_ h.body)⟩
  rw [← t]
  exact Nat.le_add_right _ _

theorem Covered.t_bound (h : Covered p e setup) (hs : s < nSlices p)
    (hc : col < (startBlock p (s+1) - startBlock p s) * bStride p) :
    col < bColumns p ∧
    (p.zLen+p.eLen)/p.width + startBlock p s * bStride p + col < p.body / p.width ∧
    (p.zLen+p.eLen)/p.width + startBlock p s * bStride p + col <
      2^(high e.body.challenges p.level.lowBits).size := by
  obtain ⟨le,hi,cols⟩ := h.shape.slice hs
  have off := Nat.add_lt_add_left hc (startBlock p s * bStride p)
  rw [← Nat.add_mul,Nat.add_sub_of_le le] at off
  have bound := Nat.add_lt_add_left (off.trans_le (Nat.mul_le_mul_right (bStride p) hi))
    ((p.zLen+p.eLen)/p.width)
  rw [← Nat.add_assoc,h.shape.2.1.2.2] at bound
  exact ⟨hc.trans_le cols,bound,bound.trans_le h.body⟩

theorem Covered.a_bound (h : Covered p e setup)
    (active : i / (ratio p * aColumns p) < p.innerRows) :
    i / ratio p % aColumns p < aColumns p ∧ i % ratio p < ratio p ∧
      1 + i / (ratio p * aColumns p) < 2^e.stage.prepared.tau1.size := by
  refine ⟨Nat.mod_lt _ h.shape.1.2.1,Nat.mod_lt _ h.shape.1.1,?_⟩
  exact (Nat.add_lt_add_left active 1).trans_le
    ((Nat.le_add_right _ _).trans h.rows.le)

theorem Covered.b_bound (h : Covered p e setup) (hr : r < p.rhs.cmRows)
    (hs : s < nSlices p) :
    1+p.innerRows+s*p.rhs.cmRows+r < 2^e.stage.prepared.tau1.size := by
  rw [Nat.add_assoc]
  exact (Nat.add_lt_add_left (pair_lt hs hr) _).trans h.rows

end Cryptix.CertiAkita.BookScan.Model
