import CryptixProofs.CertiAkita.DirectPairCheck
import CryptixProofs.CertiAkita.DirectPairWire

/-!
# Fixed success relation for the shared-setup matrix game

The observed left and right columns have the same image. The
postprocessor emits their difference. A valid result is nonzero,
has zero polynomial matrix action, and satisfies the coordinate
and squared Euclidean bounds below. The alternative digest result
is kept separate and carries both complete messages.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open QuadSuccessor (Columns)
open QuadField (p scalar)
open QuadTrace (convolution convolutionTerm)

variable {d n : ℕ}

def delta (left right : Columns d n) : Columns d n :=
  fun i k => left i k - right i k

def energy (v : Columns d n) : ℕ :=
  ∑ i, ∑ k, (scalar (v i k)).valMinAbs.natAbs ^ 2

def Kernel (s : Array F) (wide : Bool) (bound : ℕ) (v : Columns d n) :=
  let M := Poly.setupMatrix (fun i => s.getD i 0) d 1 n
  QuadSetup.Receipt (setupSize wide) s ∧ ShapeOK wide 8 d n bound ∧
    (∀ (i : Fin n) (k : Fin d), s[i.val*d+k.val]? = some (M 0 i k)) ∧
    v ≠ 0 ∧ Poly.action M v 0 = 0 ∧
    (∀ i k, (scalar (v i k)).valMinAbs.natAbs ≤ bound) ∧
    energy v ≤ n*d*bound^2

theorem energy_bound (v : Columns d n) (bound : ℕ)
    (small : ∀ i k, (scalar (v i k)).valMinAbs.natAbs ≤ bound) :
    energy v ≤ n*d*bound^2 := by
  have sum : energy v ≤ ∑ _ : Fin n, ∑ _ : Fin d, bound^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    exact Nat.pow_le_pow_left (small i k) _
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc] using sum

theorem delta_ne {x y : Columns d n} (ne : x ≠ y) : delta x y ≠ 0 := by
  intro zero
  apply ne
  funext i k
  apply QuadField.scalar_injective
  have entry := congrFun (congrFun zero i) k
  have val := congrArg scalar entry
  rw [delta,QuadField.scalar_sub] at val
  exact sub_eq_zero.mp val

theorem delta_action (M : RingMatrix p d 1 n) (x y : Columns d n) (k : Fin d) :
    scalar (Poly.action M (delta x y) 0 k) =
      scalar (Poly.action M x 0 k) - scalar (Poly.action M y 0 k) := by
  rw [QuadMatrixCommit.action_field,QuadMatrixCommit.action_field,
    QuadMatrixCommit.action_field,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convolution,convolution,convolution,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold convolutionTerm
  split <;> simp only [QuadProduct.lift,delta,QuadField.scalar_sub,sub_mul]
  ring

theorem kernel_of_row {s : Array F} {wide : Bool} {bound : ℕ} {x y : Columns d n}
    (hit : RowScore s 8 wide bound x y) : Kernel s wide bound (delta x y) := by
  obtain ⟨pin,ok,reads,distinct,eq,small⟩ := hit
  have short : ∀ i k, (scalar (delta x y i k)).valMinAbs.natAbs ≤ bound := small
  refine ⟨pin,ok,reads,delta_ne distinct,?_,short,energy_bound _ _ short⟩
  funext k
  apply QuadField.scalar_injective
  rw [delta_action,eq,sub_self]
  rfl

/-- The zero second vector canonicalizes the existing result port. -/
def normalize : Option Output → Option Output
  | none => none
  | some (.digest tag l r) => some (.digest tag l r)
  | some (.row wide dim count bound x y) => some (.row wide dim count bound (delta x y) 0)

def kernelResult (s : Array F) : Option Output → Prop
  | some (.row wide _ _ bound z zero) => zero = 0 ∧ Kernel s wide bound z
  | _ => False

def hashResult : Option Output → Prop
  | some (.digest tag l r) => HashScore tag l r
  | _ => False

theorem normalize_fits (o : Option Output) : Wire.Fits (normalize o) ↔ Wire.Fits o := by
  rcases o with _|(_|_) <;> rfl

theorem normalized {s : Array F} {o : Output} (h : Score s 8 o) :
    kernelResult s (normalize (some o)) ∨ hashResult (normalize (some o)) := by
  cases o
  · exact .inr h
  · exact .inl ⟨rfl,kernel_of_row h⟩

theorem row_of_kernel {s : Array F} {wide : Bool} {bound : ℕ} {x y : Columns d n}
    (hit : Kernel s wide bound (delta x y)) : RowScore s 8 wide bound x y := by
  obtain ⟨pin,ok,reads,distinct,eq,small,_⟩ := hit
  refine ⟨pin,ok,reads,?_,?_,small⟩
  · intro same
    apply distinct
    subst y
    funext i k
    apply QuadField.scalar_injective
    rw [delta,QuadField.scalar_sub,sub_self]
    rfl
  · funext k
    apply QuadField.scalar_injective
    rw [← sub_eq_zero,← delta_action,eq]
    rfl

def solved (s : Array F) (o : Option Output) := kernelResult s o ∨ hashResult o

theorem solved_iff (s : Array F) (o : Option Output) :
    solved s (normalize o) ↔ ∃ item, o = some item ∧ Score s 8 item := by
  constructor
  · rcases o with _|(_|_)
    · exact fun h => h.elim False.elim False.elim
    · exact fun h => ⟨_,rfl,h.resolve_left (fun e => e)⟩
    · exact fun h => ⟨_,rfl,row_of_kernel (h.resolve_right (fun e => e)).2⟩
  · rintro ⟨out,rfl,hit⟩
    exact normalized hit

theorem disjoint_result {s : Array F} {o : Option Output} (hit : kernelResult s o) :
    ¬hashResult o := by
  rcases o with _|(_|_) <;> simp_all only [kernelResult,hashResult,not_false_eq_true]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
