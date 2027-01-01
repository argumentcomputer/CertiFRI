import CryptixProofs.CertiAkita.DirectControlAssemble
import CryptixProofs.CertiAkita.DirectControlProjectMass

/-!
# Producing the law of the physical retry controller

The measured word may retain the work of every preparation. The
successful projection is exact for every table, original work word
and list of retained replies. For compatibility with the existing
comparison programs a failed branch is projected to one fixed
label. This can only increase the tested event's probability.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

open Direct.Tail.Sign (atSeed)
open Fork.Tail (Later programMass)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (C : Strategy W) (R : ℕ) (later : Later W) (L : ℕ)

def reserved (C : Strategy W) (R L : ℕ) := (1+R)*(C.calls+(1592+L))

omit [Fintype W] in
theorem reserved_eq : reserved C R L = (1+R)*(C.calls+1592+L) := by
  rw [reserved,Nat.add_assoc C.calls]

omit [Fintype W] in
theorem self_le : C.calls ≤ reserved C R L := by
  rw [reserved,Nat.add_mul,one_mul]
  omega

omit [Fintype W] in
theorem old_cap : reserved C R L + width x.profile = Fork.Tail.Budget.queryCap C x.profile R L := by
  rw [reserved_eq,Fork.Tail.Budget.queryCap]

structure Controller (r : Route W) (x : Input) (s : Array F) (C : Strategy W) (R L : ℕ) where
  Z : Type
  finite : Fintype Z
  strategy : Strategy Z
  decode : Z → Option (Output W x.profile)
  calls : strategy.calls = reserved C R L
  law : Exact C (atSeed r) (Accepted r x s) R Z strategy decode

attribute [instance] Controller.finite

variable (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L)

include accept bound in
theorem available : Nonempty (Controller r x s C R L) := by
  obtain ⟨Z,finite,B,read,calls,law⟩ := compile_exact (reader r x s later L accept bound) C R
  exact ⟨⟨Z,finite,B,read,calls,law⟩⟩

def compile (accept : ∀ w p H, (later w p).run H = true ↔ r.later w H p)
    (bound : ∀ w p, (later w p).QueryBound L) : Controller r x s C R L :=
  Classical.choice (available r x s C R later L accept bound)

namespace Controller

variable {r x s C R L} (M : Controller r x s C R L)

def projection (z : M.Z) : Output W x.profile :=
  let w := C.initial.2.2
  (M.decode z).getD (w,(fun _ => (Digest64.zero,w)),(fun _ => Digest64.zero))

theorem covers : Covers r x s C R M.strategy M.projection := by
  intro H w zs
  rw [← M.law H w zs,expect_eq,expect_eq]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (Fork.Tail.observed_nn ..)
  simp only [Function.comp_apply,indicator]
  split
  · next good =>
    have eq : M.projection z = pack x.profile (atSeed r w H) H w zs := by
      rw [projection,good]
      rfl
    rw [ite_eq_left eq]
  · split <;> first | exact zero_le_one | exact le_rfl

include accept bound in
theorem histories (H : Hash) (w : W) (zs : Replies W x.profile) :
    expect M.strategy H
      (indicator (some (pack x.profile (atSeed r w H) H w zs)) ∘ M.decode) =
      programMass r x s C R later L H w zs := by
  rw [M.law,Fork.Tail.program_exact r x s C R later L accept bound]

end Controller

end Cryptix.CertiAkita.Direct.Control
