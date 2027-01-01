import CryptixProofs.CertiAkita.DirectExtractRegistryNative

/-!
# Deferred computational-basis readout during a QROM execution

A fresh register starts in a fixed basis state. After the chosen
prover step, a controlled permutation records a label. Every subsequent
prover unitary and oracle call leaves this record untouched. Label
and measurement time are fixed before sampling the oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

variable {W L : Type}

def layout (W L : Type) : Basis (W × L) ≃ Basis W × L where
  toFun a := ((a.1,a.2.1,a.2.2.1),a.2.2.2)
  invFun p := (p.1.1,p.1.2.1,p.1.2.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def slice (ψ : QState (Basis (W × L))) (l : L) : QState (Basis W) :=
  fun s => ψ ((layout W L).symm (s,l))

def embed (l : L) (ψ : QState (Basis W)) : QState (Basis (W × L)) :=
  fun s => if (layout W L s).2 = l then ψ (layout W L s).1 else 0

def liftStep (U : QState (Basis W) → QState (Basis W))
    (ψ : QState (Basis (W × L))) : QState (Basis (W × L)) :=
  fun s => U (slice ψ (layout W L s).2) (layout W L s).1

theorem slice_lift (U : QState (Basis W) → QState (Basis W))
    (ψ : QState (Basis (W × L))) (l : L) :
    slice (liftStep U ψ) l = U (slice ψ l) := rfl

theorem slice_embed (a b : L) (ψ : QState (Basis W)) :
    slice (embed a ψ) b = if b = a then ψ else 0 := by
  funext s
  simp only [slice,embed,Equiv.apply_symm_apply]
  split <;> rfl

structure Read (W L : Type) where
  round : ℕ
  blank : L
  label : Basis W → L

namespace Read

variable (r : Read W L)

def copy : Equiv.Perm (Basis (W × L)) where
  toFun s := (layout W L).symm ((layout W L s).1,
    Equiv.swap r.blank (r.label (layout W L s).1) (layout W L s).2)
  invFun s := (layout W L).symm ((layout W L s).1,
    Equiv.swap r.blank (r.label (layout W L s).1) (layout W L s).2)
  left_inv s := by simp
  right_inv s := by simp

theorem slice_copy (ψ : QState (Basis W)) (l : L) :
    slice (permUnitary r.copy (embed r.blank ψ)) l =
      proj (fun s => r.label s = l) ψ := by
  funext s
  change (if Equiv.swap r.blank (r.label s) l = r.blank then ψ s else 0) =
    (if r.label s = l then ψ s else 0)
  have same : Equiv.swap r.blank (r.label s) l = r.blank ↔ r.label s = l := by
    rw [← Equiv.eq_symm_apply]
    simp [eq_comm]
  simp only [same]

end Read

variable [Fintype W] [Fintype L]

theorem slices (ψ : QState (Basis (W × L))) :
    sqNorm ψ = ∑ l : L, sqNorm (slice ψ l) := by
  rw [sqNorm,← Equiv.sum_comp (layout W L).symm,Fintype.sum_prod_type_right]
  rfl

theorem embed_norm (l : L) (ψ : QState (Basis W)) :
    sqNorm (embed l ψ) = sqNorm ψ := by
  rw [slices,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp only [slice_embed,ite_true]
  · intro i _ ne
    rw [slice_embed,ite_eq_right ne,CertiFRI.Qrom.sqNorm_zero]

theorem lift_unitary {U : QState (Basis W) → QState (Basis W)}
    (unit : IsUnitary U) : IsUnitary (liftStep (L:=L) U) where
  map_add ψ φ := by
    funext v
    exact congrFun (unit.map_add (slice ψ (layout W L v).2) (slice φ (layout W L v).2)) _
  map_smul c ψ := by
    funext v
    exact congrFun (unit.map_smul c (slice ψ (layout W L v).2)) _
  preserve_sqNorm ψ := by
    rw [slices,slices ψ]
    simp only [slice_lift,unit.preserve_sqNorm]

omit [Fintype L] in
theorem lift_embed (l : L) {U : QState (Basis W) → QState (Basis W)}
    (unit : IsUnitary U) (ψ : QState (Basis W)) :
    liftStep U (embed l ψ) = embed l (U ψ) := by
  funext s
  simp only [liftStep,slice_embed,embed]
  split
  · rfl
  · rw [unit.map_zero];rfl

def record (r : Read W L) (A : Prover Space Digest64 W) : Prover Space Digest64 (W × L) where
  init := embed r.blank A.init
  norm := (embed_norm _ _).trans A.norm
  step i := if i = r.round then permUnitary r.copy ∘ liftStep (A.step i)
            else liftStep (A.step i)
  unitary i := by
    split
    · exact (isUnitary_permUnitary _).comp (lift_unitary (A.unitary _))
    · exact lift_unitary (A.unitary _)

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
