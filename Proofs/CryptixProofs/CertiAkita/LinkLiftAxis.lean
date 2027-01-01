import CryptixProofs.CertiAkita.LinkLiftAxisTarget
import CryptixProofs.CertiAkita.LinkLiftRate
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound

/-!
# Executable public axes and their weighted-opening model

The low Boolean address indexes the first axis. The high address is
the offset within a column block on the second axis. Each live block
uses the same mixer power as the corresponding target. Every remaining
entry is zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (buildEqTable)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Hop4AirSound (eqPointBitWeight buildEqTable_refines)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (ext5_toModel_zero ext5_toModel_mul)
open LinkWire (Transcript)
open LinkLift (K unflatten weighted)

abbrev Index (t : Transcript) := Fin (2^(t.nv/2))

def view (t : Transcript) (xs : Array GoldilocksExt5) (i : Index t) :=
  (xs.getD i.val GoldilocksExt5.zero).toModel

def span (t : Transcript) (o : OuterAirTransparentResult) := 2^(o.zWhir.size-t.nv/2)

def low (t : Transcript) (o : OuterAirTransparentResult) (i : Index t) :=
  eqPointBitWeight (o.zWhir.extract 0 (t.nv/2)) i.val

def high (t : Transcript) (o : OuterAirTransparentResult) (j : Index t) : Fp5Model :=
  let col := j.val / span t o
  if col < 20 then
    eqPointBitWeight (o.zWhir.extract (t.nv/2) o.zWhir.size) (j.val % span t o) *
      mixer t ^ col
  else 0

structure Receipt (t : Transcript) (o : OuterAirTransparentResult) (x : Axes) : Prop where
  domain : Domain t o
  target : LinkLift.reduce (unflatten t.moments) = mixedTarget t o
  aSize : x.a.size = 2^(t.nv/2)
  bSize : x.b.size = 2^(t.nv/2)
  left : view t x.a = low t o
  right : view t x.b = high t o

variable {t : Transcript} {o : OuterAirTransparentResult} {x : Axes}

theorem high_size (t : Transcript) (o : OuterAirTransparentResult) :
    (buildEqTable (o.zWhir.extract (t.nv/2) o.zWhir.size)).size = span t o := by
  rw [(buildEqTable_refines _).1,Array.size_extract,Nat.min_self]
  rfl

theorem low_size (h : Domain t o) :
    (buildEqTable (o.zWhir.extract 0 (t.nv/2))).size = 2^(t.nv/2) := by
  rw [(buildEqTable_refines _).1,Array.size_extract,Nat.min_eq_left h.dimensions.1,Nat.sub_zero]

private theorem build_at (p : Array GoldilocksExt5) (j : ℕ) (live : j < (buildEqTable p).size) :
    ((buildEqTable p).getD j GoldilocksExt5.zero).toModel = eqPointBitWeight p j := by
  rw [← Array.getElem_eq_getD (h := live)]
  exact (buildEqTable_refines p).2 j live

theorem high_eq (t : Transcript) (o : OuterAirTransparentResult) (j : Index t) :
    (right (buildEqTable (o.zWhir.extract (t.nv/2) o.zWhir.size)) (powers t) j.val).toModel =
      high t o j := by
  have live : j.val % span t o < (buildEqTable (o.zWhir.extract (t.nv/2) o.zWhir.size)).size := by
    rw [high_size]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases active : j.val / span t o < 20
  · simp only [right,high,high_size,ite_eq_left active,ext5_toModel_mul]
    exact congrArg₂ (· * ·) (build_at _ _ live) (power_at _ _ active)
  · simp only [right,high,high_size,ite_eq_right active,ext5_toModel_zero]

theorem axes_receipt (ok : axes? t o = some x) : Receipt t o x := by
  obtain ⟨h,target,rfl⟩ := (axes_model ..).mp ok
  refine ⟨h,target,low_size h,Array.size_ofFn,?_,?_⟩
  · funext i
    have live : i.val < (buildEqTable (o.zWhir.extract 0 (t.nv/2))).size := by
      rw [low_size h]
      exact i.isLt
    simp only [view,factors,← Array.getElem_eq_getD (h := live),(buildEqTable_refines _).2,low]
  · funext j
    simp only [view,factors,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left j.isLt,Option.getD_some]
    exact high_eq t o j

theorem Domain.cells (h : Domain t o) :
    Fintype.card (Index t) * Fintype.card (Index t) ≤ 2^32 := by
  rw [Fintype.card_fin]
  exact h.dimensions.2.2

theorem Domain.index_bound (h : Domain t o) (col : Fin 20) (i : Fin (span t o)) :
    col.val * span t o + i.val < 2^(t.nv/2) := by
  have width : (col.val+1)*span t o ≤ 20 * span t o := Nat.mul_le_mul_right _ col.isLt
  rw [Nat.succ_mul] at width
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (width.trans h.dimensions.2.1)

theorem high_live (h : Domain t o) (col : Fin 20) (i : Fin (span t o)) :
    high t o ⟨col.val * span t o + i.val,h.index_bound col i⟩ =
      eqPointBitWeight (o.zWhir.extract (t.nv/2) o.zWhir.size) i.val * mixer t ^ col.val := by
  have pos : 0 < span t o := Nat.two_pow_pos _
  have div : (col.val * span t o + i.val) / span t o = col.val := by
    rw [Nat.add_comm,Nat.mul_comm col.val,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  have rem : (col.val * span t o + i.val) % span t o = i.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  simp only [high,div,rem,ite_eq_left col.isLt]

theorem high_padding (j : Index t) (past : 20 * span t o ≤ j.val) : high t o j = 0 := by
  have ge : 20 ≤ j.val / span t o := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr past
  simp only [high,ite_eq_right (Nat.not_lt_of_ge ge)]

/-- The two-dimensional test is for fixed moments and public axes. The
fresh draw here is separate from the replayed transcript's actual r,s. -/
theorem Receipt.false_rate (h : Receipt t o x) (X : Index t → Index t → K)
    (small : ∀ i j, LinkSign.Small (4 * X i j))
    (wrong : mixedTarget t o ≠ weighted X (low t o) (high t o)) :
    FractionLE (fun z : K × K => LinkLift.eval (unflatten t.moments) z.1 z.2 =
      4 * LinkLift.separated X (view t x.a) (view t x.b) z.1 z.2)
      (130 / (Fp128.q : ℝ)) := by
  rw [h.left,h.right]
  exact LinkLift.false_opening_rate X _ _ h.domain.cells small h.domain.bounded
    (fun eq => wrong (h.target.symm.trans eq))

end Cryptix.CertiAkita.LinkAxis
