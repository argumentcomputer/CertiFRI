import CryptixProofs.CertiAkita.V7RecordView
import CryptixProofs.CertiAkita.V7RecoverTensorFrame

/-!
# Last absorption of a checked multi-arity proof

The fixed final polynomial length determines the extent of the
coefficient prefix. The arities and grinding witness use one base
field element each. All these bytes contribute to the final key.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open Physical (observed bytes)
open P3.Wire (felt_inverts)

def ending (ar : List ℕ) (π : Shard) :=
  bytes (finalMessageMulti ar π.openingProof.finalPoly) ++
    observed (.base π.openingProof.queryPowWitness)

def arityBytes (ar : List ℕ) := bytes (ar.map fun n => .base (fieldOfNat n))

theorem ending_eq (ar : List ℕ) (π : Shard) :
    ending ar π = RecoverTensor.valuesBytes π.openingProof.finalPoly ++
      (arityBytes ar ++ observed (.base π.openingProof.queryPowWitness)) := by
  rw [ending,finalMessageMulti,DrawLabel.bytes_append,ByteArray.append_assoc]
  rfl

theorem arity_size (ar : List ℕ) : (arityBytes ar).size = 8*ar.length := by
  induction ar with
  | nil => rfl
  | cons n ns ih =>
    rw [arityBytes,List.map_cons,bytes,ByteArray.size_append,Physical.base_observation]
    rw [arityBytes] at ih
    rw [ih,List.length_cons]
    omega

theorem shape_last (f : Frame) (h : f.Shape) :
    f.π.openingProof.finalPoly.size = f.params.finalPolyLen ∧
      f.π.openingProof.commitPhaseCommits.size = f.arities.length := by
  simp only [Frame.Shape,shapeOkMultiArity,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.2,h.1.1.1.1.1.1.2⟩

theorem end_size (f : Frame) (h : f.Shape) (degree : f.params.logFinalPolyLen = 8)
    (lim : f.arities.length ≤ 32) :
    (ending f.arities f.π).size ≤ 10504 := by
  rw [ending_eq f.arities f.π,ByteArray.size_append,ByteArray.size_append,RecoverTensor.values_size,
    arity_size,Physical.base_observation,(shape_last f h).1,FriParams.finalPolyLen,degree]
  omega

private theorem bytes_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a
  cases b
  simp_all

private theorem base_eq {x y : Goldilocks} (h : observed (.base x) = observed (.base y)) : x = y := by
  have eq := congrArg (fun a => a.data.toList) h
  rw [DrawLabel.base,DrawLabel.base] at eq
  have e := felt_inverts x trivial []
  rw [eq,felt_inverts y trivial,Option.some.injEq,Prod.mk.injEq] at e
  exact e.1.symm

theorem ending_inj {ar : List ℕ} {π ρ : Shard}
    (len : π.openingProof.finalPoly.size = ρ.openingProof.finalPoly.size)
    (eq : ending ar π = ending ar ρ) :
    π.openingProof.finalPoly = ρ.openingProof.finalPoly ∧
      π.openingProof.queryPowWitness = ρ.openingProof.queryPowWitness := by
  rw [ending_eq,ending_eq] at eq
  have raw := congrArg (fun a => a.data.toList) eq
  simp only [ByteArray.data_append,Array.toList_append] at raw
  have size : (RecoverTensor.valuesBytes π.openingProof.finalPoly).data.toList.length =
      (RecoverTensor.valuesBytes ρ.openingProof.finalPoly).data.toList.length := by
    rw [Array.length_toList,Array.length_toList]
    change (RecoverTensor.valuesBytes _).size = (RecoverTensor.valuesBytes _).size
    rw [RecoverTensor.values_size,RecoverTensor.values_size,len]
  have tail := List.append_inj_right raw size
  rw [List.append_cancel_left_eq] at tail
  exact ⟨RecoverTensor.valuesBytes_injective (bytes_eq (List.append_inj_left raw size)),
    base_eq (bytes_eq tail)⟩

end Cryptix.CertiAkita.V7.Recovery
