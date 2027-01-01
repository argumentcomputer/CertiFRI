import CryptixProofs.CertiAkita.QuadFoldRun
import CryptixProofs.CertiAkita.QuadPartialResponse
import CryptixProofs.CertiAkita.QuadPartialBinding
import CryptixProofs.CertiAkita.QuadLaneMask

/-!
# First-fold partial discrepancies

The coefficient-packing contraction uses four source coefficients
per carrier slot. All scalar and digit equations refer to the same
profile and point. The challenge row is computed only after the
opening image has been absorbed.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFold

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Space blake payload put put_size)
open LinkPath (Hash)
open QuadPath (channel)
open QuadRoot (Profile Packet Key Row)
open QuadProduct (encodeRow encodeRow_size)
open QuadField (F K L model)
open WideAir (Public)
open QuadShell (Challenge Valid)
open QuadLane (Pick Target rest mask draw index)
open QuadTrace (convolution)
open QuadPartial (Partial liftCarrier)
open Qrom (Prover probability xor)
open scoped Classical

structure Problem where
  profile : Profile
  cells : Array F
  point : List L
  reported : Partial profile

namespace Problem

variable (p : Problem)

def honest : Partial p.profile := QuadPartial.e p.profile p.cells p.point

def diff (i : Fin p.profile.width) := p.reported i - p.honest i

def choose : Fin p.profile.width :=
  if h : ∃ i, p.diff i ≠ 0 then Classical.choose h else ⟨0,by cases p.profile <;> decide⟩

theorem chosen (bad : p.reported ≠ p.honest) : p.diff p.choose ≠ 0 := by
  have h : ∃ i, p.diff i ≠ 0 := by
    by_contra none
    apply bad
    funext i
    exact sub_eq_zero.mp (Classical.byContradiction fun ne => none ⟨i,ne⟩ : p.diff i = 0)
  rw [choose,dite_eq_left h]
  exact Classical.choose_spec h

def term (i : Fin p.profile.width) (v : Challenge) : Fin 256 → L :=
  convolution (liftCarrier (QuadProduct.lift v.get)) (p.diff i)

def drawAt (H : Hash) (d : Digest64) (i : Fin p.profile.width) :=
  draw H d (index p.profile i)

def challenges (H : Hash) (d : Digest64) : QuadPartial.Challenges p.profile :=
  fun i => QuadProduct.lift (p.drawAt H d i).get

def Vanishes (H : Hash) (d : Digest64) :=
  (∑ i, p.term i (p.drawAt H d i)) = 0

/-- This is the partial equation for a recovered source response.
The response must still be tied to that source by extraction. -/
def Folded (H : Hash) (d : Digest64) :=
  let c := p.challenges H d
  QuadPartial.contract p.profile p.point
      (QuadPartial.G p.profile (QuadPartial.Z p.profile p.cells c)) =
    fun j => ∑ i, convolution (liftCarrier (c i)) (p.reported i) j

private theorem right_sub (c x y : Fin 256 → L) (j : Fin 256) :
    convolution c (x-y) j = convolution c x j - convolution c y j := by
  rw [convolution,convolution,convolution,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k.val ≤ j.val
  · simp only [QuadTrace.convolutionTerm,dite_eq_left h,Pi.sub_apply,mul_sub]
  · simp only [QuadTrace.convolutionTerm,dite_eq_right h,Pi.sub_apply,mul_sub,neg_sub_neg,
      neg_sub]

theorem vanishes {H : Hash} {d : Digest64} (agree : p.Folded H d) : p.Vanishes H d := by
  unfold Folded at agree
  dsimp only at agree
  rw [QuadPartial.contract_Z] at agree
  unfold Vanishes
  funext j
  rw [Finset.sum_apply,Pi.zero_apply]
  simp only [term,diff,right_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun agree.symm j)

def others (H : Hash) (d : Digest64) : Fin 256 → L :=
  ∑ i ∈ Finset.univ.erase p.choose, p.term i (p.drawAt H d i)

def Solves (H : Hash) (d : Digest64) (v : Challenge) : Prop :=
  Valid v ∧ p.term p.choose v + p.others H d = 0

theorem solves {H : Hash} {d : Digest64} (hit : p.Vanishes H d) :
    p.Solves H d (p.drawAt H d p.choose) := by
  refine ⟨QuadShell.draw_valid _,?_⟩
  unfold Vanishes at hit
  exact (Finset.add_sum_erase Finset.univ (fun i => p.term i (p.drawAt H d i)) (Finset.mem_univ p.choose)).trans hit

end Problem
end Cryptix.CertiAkita.QuadFold
