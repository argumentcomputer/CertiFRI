import CryptixProofs.CertiAkita.QuadSuccessorLinearDigits

/-!
# The 1,894 remaining scalar residuals

Each compressed path contributes 256 + 32 + 16 equations. Together
with the direct evaluation, the 1024 A coefficients, the 256 carrier
coefficients and the five terminal evaluations, these are exactly
the obligations left by the two range sum-checks other than binding
the vector to its public commitment.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

abbrev PathIndex := Fin 256 ⊕ Fin 32 ⊕ Fin 16
abbrev Index := PathIndex ⊕ PathIndex ⊕ Fin 1 ⊕ Fin 1024 ⊕ Fin 256 ⊕ Fin 5

def both {A B : Type} {m n : ℕ} (x : A ≃ Fin m) (y : B ≃ Fin n) :
    (A ⊕ B) ≃ Fin (m+n) :=
  (Equiv.sumCongr x y).trans finSumFinEquiv

def pathOrder : PathIndex ≃ Fin 304 :=
  both (Equiv.refl (Fin 256)) (both (Equiv.refl (Fin 32)) (Equiv.refl (Fin 16)))

def order : Index ≃ Fin 1894 :=
  both pathOrder (both pathOrder (both (Equiv.refl (Fin 1)) (both (Equiv.refl (Fin 1024))
    (both (Equiv.refl (Fin 256)) (Equiv.refl (Fin 5))))))

def rowError (s : Array F) (out : Row) {w : ℕ} (r : Path w) : PathIndex → L :=
  Sum.elim (fun j : Fin 256 => algebraMap K L (decodeBits (by decide) r.first j -
      scalar (Poly.action (QuadMatrixCommit.matrix s 256 w) r.main 0 j)))
    (Sum.elim (fun j : Fin 32 => algebraMap K L (decodeBits (by decide) r.second j -
      scalar (Poly.action (QuadCompress.matrix s 32 1024) r.first 0 j)))
      (fun j : Fin 16 => algebraMap K L
        (scalar (Poly.action (QuadCompress.matrix s 16 256) r.second 0 j) - scalar (out.get j))))

theorem row_iff (s : Array F) (out : Row) {w : ℕ} (r : Path w) :
    (∀ j, rowError s out r j = 0) ↔ r.Equations s out := by
  have cast (x y : K) : algebraMap K L (x-y) = 0 ↔ x = y := by
    rw [map_eq_zero_iff _ (algebraMap K L).injective,sub_eq_zero]
  simp only [Sum.forall,rowError,Sum.elim_inl,Sum.elim_inr,cast,QuadField.scalar_injective.eq_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.first,h.second,h.payload⟩⟩

theorem row_affine (s : Array F) (out : Row) {w N : ℕ} {r : Array F → Path w}
    (h : LinearPath N r) (j : PathIndex) : Ext N (fun u => rowError s out (r u) j) := by
  rcases j with i|i|i
  · exact Aff.embed ((bits (by decide : 1024*32 = 128*256) h.first i).sub
      (action (QuadMatrixCommit.matrix s 256 w) h.main i))
  · exact Aff.embed ((bits (by decide : 256*16 = 128*32) h.second i).sub
      (action (QuadCompress.matrix s 32 1024) h.first i))
  · exact Aff.embed ((action (QuadCompress.matrix s 16 256) h.second i).sub (Aff.const _ _ _))

structure Instance where
  setup : Array F
  key : Key
  issue : Issue
  H : Hash
  pending : Claims

namespace Instance

def profile (t : Instance) := t.key.profile

def direct (t : Instance) (u : Array F) : L :=
  recover t.profile (point t.issue) (decodeE t.profile (decode t.profile u).opening) -
    model t.issue.checked.request.value

def image (t : Instance) (u : Array F) (j : Fin 1024) : K :=
  QuadPartial.A t.setup t.profile (decodeZ (decode t.profile u).response) j -
    ∑ i, convolution (QuadPartial.iota (QuadFold.lanes t.H t.issue t.profile i))
      (decodeT t.profile (decode t.profile u).source i) j

def carrier (t : Instance) (u : Array F) (j : Fin 256) : L :=
  contract t.profile (point t.issue) (G t.profile (decodeZ (decode t.profile u).response)) j -
    ∑ i, convolution (liftCarrier (QuadFold.lanes t.H t.issue t.profile i))
      (decodeE t.profile (decode t.profile u).opening i) j

def evaluation (t : Instance) (u : Array F) (j : Fin 5) : L :=
  model (t.pending.values j) -
    Nibble.value (RangeSum.lanes t.profile u) j (t.pending.point.map model)

def error (t : Instance) (u : Array F) : Index → L :=
  Sum.elim (rowError t.setup t.key.row (decode t.profile u).source)
    (Sum.elim (rowError t.setup t.issue.opening (decode t.profile u).opening)
      (Sum.elim (fun _ => t.direct u)
        (Sum.elim (fun j => algebraMap K L (t.image u j))
          (Sum.elim (t.carrier u) (t.evaluation u)))))

def Holds (t : Instance) (u : Array F) :=
  Equations t.setup t.key t.issue t.H (decode t.profile u) ∧ Opened t.profile u t.pending

attribute [local irreducible] decode decodeE decodeT decodeZ point QuadPartial.A
  contract recover convolution G QuadFold.lanes RangeSum.lanes Nibble.value

theorem holds_iff (t : Instance) (u : Array F) : t.Holds u ↔ ∀ j, t.error u j = 0 := by
  have path {w : ℕ} (r : Path w) (s : Array F) (out : Row) := row_iff s out r
  simp only [Sum.forall] at path
  simp only [error,Sum.forall,Sum.elim_inl,Sum.elim_inr,path,image,direct,
    carrier,evaluation,map_eq_zero_iff _ (algebraMap K L).injective,sub_eq_zero]
  constructor
  · rintro ⟨h,v⟩
    exact ⟨h.source,h.opening,fun _ => h.direct,congrFun h.image,congrFun h.folded,v⟩
  · rintro ⟨f,g,d,z,c,v⟩
    exact ⟨⟨f,g,d 0,funext z,funext c⟩,v⟩

end Instance
end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
