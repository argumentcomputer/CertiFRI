import CryptixProofs.CertiAkita.DirectFoldDigits

/-!
# From the unbatched scalar to the original opening

The first image is decoded in radix 65536 after undoing the
signed-nibble translation. The second uses radix 16. Equality of
the recovered partial image to the partial evaluations of the
predecessor vector suffices for the exact requested MLE in each
case. That equality is the cross-fold consistency obligation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims)
open DigitCheck (shape)

theorem source_dimensions (a : Profile) :
    10 ≤ a.nv ∧ 2^(a.nv-(10+a.width.log2)) = a.width := by
  cases a <;> decide +kernel

theorem carried_dimensions (a : Profile) :
    10 ≤ Reduction.axes a ∧ 2^(Reduction.axes a-20) = Second.blocks a := by
  cases a <;> decide +kernel

theorem recovered₁ (h : Header) (u : Array F) (len : h.q.point.length = h.x.profile.nv) :
    contraction₁ h (compactPanel (shape .first h.x.profile) h.x.profile u) =
      MLE.recover h.x.profile (h.q.point.map model) (decoded₁ h.x.profile u) := by
  obtain ⟨wide,room⟩ := source_dimensions h.x.profile
  simp only [contraction₁,applyPoint,LinearMap.coe_mk,AddHom.coe_mk,MLE.recover]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  have block : b.val < 2^(h.q.point.drop (10+h.x.profile.width.log2)).length := by
    rw [List.length_drop,len,room];exact b.isLt
  have low : j.val < 2^((h.q.point.drop 2).take 8).length := by
    rw [List.length_take,List.length_drop,len,Nat.min_eq_left (by omega)]
    exact j.isLt
  rw [table_at _ block,table_at _ low,decoded₁_exact,List.map_take,List.map_drop,List.map_drop]

theorem recovered₂ (h : Second.Header) (u : Array F)
    (len : h.previous.point.length = Reduction.axes h.a) :
    contraction₂ h (plainPanel (shape .second h.a) u) =
      previousRecover h.a (h.previous.point.map model) (decoded₂ h.a u) := by
  obtain ⟨wide,room⟩ := carried_dimensions h.a
  simp only [contraction₂,applyPoint,LinearMap.coe_mk,AddHom.coe_mk,previousRecover]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  have block : b.val < 2^(h.previous.point.drop 20).length := by
    rw [List.length_drop,len,room];exact b.isLt
  have low : j.val < 2^((h.previous.point.drop 2).take 8).length := by
    rw [List.length_take,List.length_drop,len,Nat.min_eq_left (by omega)]
    exact j.isLt
  rw [table_at _ block,table_at _ low,decoded₂_exact,List.map_take,List.map_drop,List.map_drop]

theorem partial₁ (h : Header) (c : Claims) (s u : Array F)
    (len : h.q.point.length = h.x.profile.nv) (ok : Equations (.source h c s) u) :
    model h.q.value = MLE.recover h.x.profile (h.q.point.map model) (decoded₁ h.x.profile u) :=
  (planeSum₁ h c s u ok).symm.trans (recovered₁ h u len)

theorem partial₂ (h : Second.Header) (c : Claims) (s v : Array F)
    (len : h.previous.point.length = Reduction.axes h.a) (ok : Equations (.carried h c s) v) :
    model h.previous.value = previousRecover h.a (h.previous.point.map model) (decoded₂ h.a v) :=
  (planeSum₂ h c s v ok).symm.trans (recovered₂ h v len)

def Explains₁ (h : Header) (cells u : Array F) :=
  decoded₁ h.x.profile u = MLE.planes h.x.profile cells (h.q.point.map model)

def Explains₂ (h : Second.Header) (u v : Array F) :=
  decoded₂ h.a v = previousPlanes h.a u (h.previous.point.map model)

theorem original₁ (h : Header) (c : Claims) (s cells u : Array F)
    (len : h.q.point.length = h.x.profile.nv) (ok : Equations (.source h c s) u)
    (match₁ : Explains₁ h cells u) :
    model h.q.value = MLE.value h.x.profile cells (h.q.point.map model) := by
  unfold Explains₁ at match₁
  rw [partial₁ h c s u len ok,match₁,MLE.recover_eq _ _ _ (by rw [List.length_map,len])]

theorem original₂ (h : Second.Header) (c : Claims) (s u v : Array F)
    (len : h.previous.point.length = Reduction.axes h.a) (ok : Equations (.carried h c s) v)
    (match₂ : Explains₂ h u v) :
    TraceLine.Original u h.previous := by
  unfold Explains₂ at match₂
  rw [TraceLine.Original,partial₂ h c s v len ok,match₂,previous_eq _ _ _ len]

end Cryptix.CertiAkita.Direct.Product.Fold
