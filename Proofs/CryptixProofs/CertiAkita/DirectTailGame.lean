import CryptixProofs.CertiAkita.DirectTailMeter
import CryptixProofs.CertiAkita.DirectTailBinding

/-!
# Reduction to the four shared matrix actions of the third commitment

The score is a predicate on the two full decoded arrays. Their
length is fixed by the profile. A game limit must cover the two
new 256-dimensional matrix shapes as well as both binary stages.
The earlier profile's row game is not applied to these new shapes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)
open Product.Physical (failed failure)
open ExtractRegistry (Basis World Samples mass marginal born born_nonneg disturbance)
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost Word bits)

namespace Comparison

def values {a : Profile} (v : QuadSuccessor.Columns 1 (active a)) : Array F :=
  Array.ofFn fun i => v i 0

theorem values_cells {a : Profile} {u : Array F} (len : u.size = active a) :
    values (a:=a) (cells a u) = u := by
  apply Array.ext (by rw [values,Array.size_ofFn,len])
  intro i _ hi
  simp only [values,Array.getElem_ofFn,cells,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi,Option.getD_some]

def rowScore (a : Profile) (s : Array F) (out : Output a) :=
  SharedConflict a s (values (a:=a) out.1) (values (a:=a) out.2)

theorem covers {a : Profile} {s : Array F} (pin : QuadSetup.Receipt a.capacity s)
    {out : Output a} (ok : score a s out) : rowScore a s out := by
  obtain ⟨_,u,v,left,right,ne,rfl⟩ := ok
  simp only [rowScore,values_cells left.1,values_cells right.1]
  exact binding_receipt pin left right ne

def rowGame {W : Type} [Fintype W] {a : Profile} (s : Array F) (C : Strategy W) (D : Decoder a W) :=
  Pair.pairRun router C (fun w t => D.cpu.success (rowScore a s) (D.input w t))

def RowLimit (a : Profile) (s : Array F) (rate : Cost → ℝ) :=
  ∀ {W : Type} [Fintype W] (C : Strategy W) (D : Decoder a W) (cap : Cost),
    D.BoundedRun C cap → rowGame s C D ≤ rate cap

theorem limit {a : Profile} {s : Array F} {rate : Cost → ℝ}
    (pin : QuadSetup.Receipt a.capacity s) (ok : RowLimit a s rate) : Limit a s rate := by
  intro W inst C D cap run
  refine le_trans ?_ (ok C D cap run)
  rw [Decoder.game,rowGame,Pair.pairRun_eq,Pair.pairRun_eq]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (born_nonneg ..)
  refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun t _ => ?_
  split
  · next hit =>
    obtain ⟨tr,out,ran,result,pass⟩ := hit
    exact le_of_eq (ite_eq_left (show D.cpu.success (rowScore a s) _ _ from
      ⟨tr,out,ran,result,covers pin pass⟩)).symm
  · split <;> first | exact le_rfl | exact born_nonneg ..

end Comparison

end Cryptix.CertiAkita.Direct.Tail.Replay
