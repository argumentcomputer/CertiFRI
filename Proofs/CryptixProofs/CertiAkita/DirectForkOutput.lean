import CryptixProofs.CertiAkita.DirectForkReceiptCost

/-!
# Measured output interface of the retry controller

A reported result retains the original work word, the selected
responses and the original answers at the live lanes. In particular
the output decoder has no free access to the oracle. The lower bound
on each label's mass is an implementation obligation. The theorem
does not require the controller to know the property tested below.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)
open ExtractMeter (Strategy)
open Cryptix.CertiFRI.Oracle.Program (avg avg_mono)
open Extract (anchor anchor_nn anchor_sum average_accept)
open Shallow.ShellAdvantage.Shared (count)

abbrev Output (W : Type) (a : Profile) := W × Replies W a × (Index a → Digest64)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

def cache (a : Profile) (d : Digest64) (H : Hash) := fun i : Index a => H (addr d i)
def pack (d : Digest64) (H : Hash) (w : W) (zs : Replies W a) : Output W a :=
  (w,zs,cache a d H)

def controllerMass (H : Hash) (w : W) (zs : Replies W a) :=
  ∑ t : Delays a R, selectedWeight A Q a seed P R H t w zs

def Implements (C : Strategy (Output W a)) : Prop :=
  ∀ H w zs, controllerMass A Q a seed P R H w zs ≤
    observed C.prover C.calls H (pack a (seed w H) H w zs)

theorem by_label (f : SelectedEvent W a) :
    selectedMass A Q a seed P R f =
    avg fun H => ∑ w, ∑ zs, if f (seed w H) H w zs then
      controllerMass A Q a seed P R H w zs else 0 := by
  rw [selected_law]
  refine congrArg avg (funext fun H => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun zs _ => ?_
  unfold controllerMass
  by_cases hit : f (seed w H) H w zs <;> simp only [hit,ite_true,ite_false,Finset.sum_const_zero]

theorem controlled (C : Strategy (Output W a)) (law : Implements A Q a seed P R C)
    (f : SelectedEvent W a) (event : Output W a → Hash → Prop)
    (imp : ∀ d H w zs, f d H w zs → event (pack a d H w zs) H) :
    selectedMass A Q a seed P R f ≤ probability C.prover xor C.calls event := by
  rw [by_label,← average_accept]
  refine avg_mono fun H => ?_
  rw [← anchor_sum,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun zs _ => ?_
  let data := cache a (seed w H) H
  let q := fun z => anchor C.prover C.calls event H (w,zs,z)
  have upper : q data ≤ ∑ z, q z := Finset.single_le_sum (f:=q)
    (fun _ _ => anchor_nn ..) (Finset.mem_univ data)
  refine le_trans ?_ upper
  split
  · next yes =>
    exact (law H w zs).trans (observed_anchor C.prover C.calls
      (imp (seed w H) H w zs yes)).symm.le
  · exact anchor_nn ..

def carry (read : W → Array F) (y : Output W a) :=
  (bank a y.2.2 (read y.1) (fun i => ((y.2.1 i).1,read (y.2.1 i).2))).getD #[]

omit [Fintype W] in
theorem carry_eq (read : W → Array F) {v : Array F}
    {d : Digest64} {H : Hash} {w : W} {zs : Replies W a}
    (ok : run a read d H w zs = some v) : carry a read (pack a d H w zs) = v := by
  change (run a read d H w zs).getD #[] = _
  rw [ok,Option.getD_some]

end Cryptix.CertiAkita.Direct.Fork.Tail
