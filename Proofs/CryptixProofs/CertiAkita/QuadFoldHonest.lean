import CryptixProofs.CertiAkita.QuadFoldSecurity
import CryptixProofs.CertiAkita.QuadMatrixCommit
import CryptixProofs.CertiAkita.QuadPartialTensor

/-!
# Honest population of the root and opening equations

For a source satisfying the packet's two compressed commitments and
its evaluation, the response constructed from all sampled lanes
satisfies the equations used in the reduction. The three signed limbs
reconstruct each response coefficient. The setup and source remain
explicit arguments.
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
open QuadMatrixCommit (padded padded_at)
open QuadPartial (Response Challenges Z A G contract T e)
open QuadRootSplit (roots)

def point (out : Issue) := out.checked.request.point.toList.map model

def honest (a : Profile) (cells : Array F) (pt : List L) : Problem :=
  ⟨a,cells,pt,e a cells pt⟩

def answers (H : Hash) (out : Issue) (a : Profile) (i : Fin a.width) :=
  H (QuadLane.addr out.challenge (index a i))

def lanes (H : Hash) (out : Issue) (a : Profile) :=
  QuadPartial.draws a (answers H out a)

def response (H : Hash) (out : Issue) (a : Profile) (cells : Array F) :=
  Z a cells (lanes H out a)

theorem lane_blake (out : Issue) (a : Profile) (i : Fin a.width) :
    QuadShell.draw (answers blake out a i) = lane out.challenge (index a i) :=
  QuadLane.draw_blake ..

structure SourceData (s cells : Array F) (k : Key) (out : Issue) : Prop where
  setup : QuadSetup.derive? k.profile.capacity = some s
  fits : cells.size ≤ extent k.profile
  commitment : commitment s cells k.profile = k.row
  opening : QuadPartial.opening s k.profile (e k.profile cells (point out)) = out.opening
  value : QuadCube.evaluate k.profile.nv
    (QuadDot.embedded (QuadPartial.grid k.profile cells)) (point out) =
      model out.checked.request.value

def Limbs (a : Profile) (z : Response a) :=
  ∀ j k, (z j k).valMinAbs.natAbs ≤ a.width*64*32768 ∧ a.width*64*32768 ≤ 2^32 ∧
    (∑ i : Fin 3, (65536 : K)^i.val *
      QuadField.scalar (QuadPartial.shortDigit (z j k) i)) = z j k

theorem limbs (H : Hash) (out : Issue) (a : Profile) (cells : Array F) :
    Limbs a (response H out a cells) := by
  intro j k
  have bound := QuadPartial.draw_bound a cells (answers H out a) j k
  exact ⟨bound.1,bound.2,QuadPartial.draw_recompose a cells (answers H out a) j k⟩

variable {A : WhirHashOracle} {x : Public} {b : Packet} {H : Hash} {out : Issue}
    {k : Key} {a : LinkAxis.Axes}

theorem shape (k : Key) (s cells : Array F) (setup : QuadSetup.Receipt k.profile.capacity s)
    (fit : cells.size ≤ extent k.profile) :
    QuadMatrixCommit.Shape s cells k.profile.width k.profile.width := by
  have geometry (p : Profile) :
      0 < p.width ∧ 8*p.width*1024 ≤ p.capacity ∧ 8*(4*p.width)*256 ≤ p.capacity := by
    cases p <;> decide +kernel
  obtain ⟨pos,am,bm⟩ := geometry k.profile
  exact ⟨pos,pos,am.trans_eq setup.size.symm,bm.trans_eq setup.size.symm,fit⟩

def Honest (out : Issue) (k : Key) (H : Hash) : Prop :=
  ∀ s cells, SourceData s cells k out →
    let u := sourceRow s cells k.profile
    let z := response H out k.profile cells
    QuadSetup.Receipt k.profile.capacity s ∧
    QuadMatrixCommit.Receipt s cells k.profile.width k.profile.width u.toArray ∧
    TableOpens s k ⟨k.profile,cells⟩ ∧
    Checks s k out H (honest k.profile cells (point out)) z ∧
    QuadPartial.FirstFold s cells k.profile (point out) (lanes H out k.profile) z ∧
    Limbs k.profile z

theorem honest_of_run (r : Run A x b H out k a) : Honest out k H := by
  intro s cells data
  have setup := QuadSetup.derive_receipt data.setup
  have rows : QuadMatrixCommit.Receipt s cells k.profile.width k.profile.width
      (sourceRow s cells k.profile).toArray :=
    (QuadMatrixCommit.commit?_iff ..).mp ((QuadMatrixCommit.accepted ..).mpr
      ⟨shape k s cells setup data.fits,rfl⟩)
  have count : (point out).length = k.profile.nv := by
    rw [point,List.length_map,Array.length_toList,r.point]
  have fold := QuadPartial.first_fold s cells k.profile (point out) (lanes H out k.profile)
  have val := (QuadPartial.direct k.profile cells (point out) count).trans data.value
  have bound := limbs H out k.profile cells
  exact ⟨setup,rows,⟨rfl,data.fits,data.commitment⟩,
    ⟨rfl,data.fits,rfl,data.commitment,data.opening,val,
      fun j l => (bound j l).1.trans (bound j l).2.1,fold.image,fold.partials⟩,fold,bound⟩

end Cryptix.CertiAkita.QuadFold
