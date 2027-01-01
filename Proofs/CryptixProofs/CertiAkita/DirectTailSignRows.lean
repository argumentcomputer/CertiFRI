import CryptixProofs.CertiAkita.DirectTailSignRowsCheck
import CryptixProofs.CertiAkita.DirectTailSignRowsHits

/-!
# Normalization of signed tail evidence

The existing wire operation replaces two observed columns with
their difference and a zero second column. The score retains the
tail-specific dimensions, profile bounds and setup receipt. Both
the coefficient bound and its squared Euclidean consequence are
included in the normalized result.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (p F scalar)
open QuadSuccessor (Columns)
open DigitCheck (shape)
open Product.Physical

variable {d n : ℕ}

def Kernel (a : Profile) (s : Array F) (wide : Bool) (b : ℕ) (v : Columns d n) :=
  let M := Poly.setupMatrix (fun i => s.getD i 0) d 1 n
  wide = (shape .second a).wide ∧ QuadSetup.Receipt a.capacity s ∧ RowShape a d n b ∧
    (∀ (i : Fin n) (k : Fin d), s[i.val*d+k.val]? = some (M 0 i k)) ∧
    v ≠ 0 ∧ Poly.action M v 0 = 0 ∧
    (∀ i k, (scalar (v i k)).valMinAbs.natAbs ≤ b) ∧ Pair.energy v ≤ n*d*b^2

def kernelResult (a : Profile) (s : Array F) : Option Pair.Output → Prop
  | some (.row wide _ _ b v zero) => zero = 0 ∧ Kernel a s wide b v
  | _ => False

variable {a : Profile} {s : Array F} {wide : Bool} {b : ℕ} {x y : Columns d n}

theorem kernel_of_score (hit : RowScore a s (.row wide d n b x y)) :
    Kernel a s wide b (Pair.delta x y) := by
  obtain ⟨width,pin,ok,reads,diff,same,small⟩ := hit
  have short : ∀ i k, (scalar (Pair.delta x y i k)).valMinAbs.natAbs ≤ b := small
  refine ⟨width,pin,ok,reads,Pair.delta_ne diff,?_,short,Pair.energy_bound _ _ short⟩
  funext k
  apply QuadField.scalar_injective
  rw [Pair.delta_action,same,sub_self]
  rfl

theorem score_of_kernel (hit : Kernel a s wide b (Pair.delta x y)) :
    RowScore a s (.row wide d n b x y) := by
  obtain ⟨width,pin,ok,reads,diff,same,small,_⟩ := hit
  refine ⟨width,pin,ok,reads,?_,?_,small⟩
  · intro eq
    apply diff
    subst y
    funext i k
    apply QuadField.scalar_injective
    rw [Pair.delta,QuadField.scalar_sub,sub_self]
    rfl
  · funext k
    apply QuadField.scalar_injective
    rw [← sub_eq_zero,← Pair.delta_action,same]
    rfl

theorem normalized_iff (a : Profile) (s : Array F) (out : Pair.Output) :
    kernelResult a s (Pair.normalize (some out)) ↔ RowScore a s out := by
  cases out with
  | digest => rfl
  | row => exact ⟨fun h => score_of_kernel h.2,fun h => ⟨rfl,kernel_of_score h⟩⟩

theorem normalized {out : Pair.Output} (hit : RowScore a s out) :
    kernelResult a s (Pair.normalize (some out)) :=
  (normalized_iff ..).mpr hit

theorem verifyRow_kernel (pin : QuadSetup.Receipt a.capacity s) (out : Pair.Output) :
    verifyRow a s out = true ↔ kernelResult a s (Pair.normalize (some out)) := by
  rw [normalized_iff,verifyRow_iff pin]

theorem kernel_fits {out : Option Pair.Output} (hit : kernelResult a s out) :
    Pair.Wire.Fits out := by
  rcases out with _|(_|_)
  · exact False.elim hit
  · exact False.elim hit
  · exact hit.2.2.2.1.fits

end Cryptix.CertiAkita.Direct.Tail.Sign
