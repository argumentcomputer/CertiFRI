import CryptixProofs.CertiAkita.LinkKernelHorner

/-!
# The exact scalar sent into the quadratic link sumcheck

The constant term is the evaluation of the five rows of signed
moments. The first signed probe has exponent one in the batching
challenge, so no report shares the constant term.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_add scalar_nat scalar_zero)
open LinkWire (Transcript Receipt)


def reports (t : Transcript) (i : Fin 704) : ℤ := t.reports.getD i.val 0

def claim (t : Transcript) : K :=
  LinkSign.mix (LinkLift.eval (LinkLift.unflatten t.moments) (scalar t.r) (scalar t.s))
    (LinkSign.claimed (reports t)) (scalar t.w)

def component (t : Transcript) (k : Fin 5) : F :=
  horner t.r (t.moments.extract (k.val * LinkWire.momentCount)
    ((k.val + 1) * LinkWire.momentCount))

def constant (t : Transcript) : F :=
  (Array.ofFn (component t)).foldr (fun v acc => v + t.s * acc) 0

theorem scalar_component (t : Transcript) (len : t.moments.size = 5*127) (k : Fin 5) :
    scalar (component t k) =
      ∑ i : Fin 127, (LinkLift.unflatten t.moments k i : K) * scalar t.r ^ i.val := by
  rw [component,LinkWire.momentCount,Nat.succ_mul]
  exact horner_slice t.r (xs := t.moments) (start := k.val * 127) (n := 127) (by omega)

theorem scalar_constant (t : Transcript) (len : t.moments.size = 5*127) :
    scalar (constant t) =
      LinkLift.eval (LinkLift.unflatten t.moments) (scalar t.r) (scalar t.s) := by
  rw [constant,← Array.foldr_toList,Array.toList_ofFn]
  refine (foldr_model id t.s (component t)).trans ?_
  rw [LinkLift.eval,LinkLift.evalAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [id_eq,scalar_component t len,Finset.sum_mul]

theorem scalar_reports (t : Transcript) (len : t.reports.size = 704) :
    scalar (t.w * horner t.w t.reports) =
      ∑ i : Fin 704, scalar t.w ^ (i.val+1) * LinkSign.claimed (reports t) i := by
  rw [scalar_mul,horner_array _ len,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinkSign.claimed,reports,pow_succ]
  ring

theorem initial_eq (t : Transcript) (signs : t.reports.size = 704)
    (moments : t.moments.size = 5*127) : scalar (initial t) = claim t := by
  change scalar (constant t + t.w * horner t.w t.reports) = _
  rw [claim,LinkSign.mix,scalar_add,scalar_constant t moments,scalar_reports t signs]

theorem initial_receipt {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}
    (h : Receipt nv ctx root air wire t) : scalar (initial t) = claim t :=
  initial_eq t h.sizes.1 h.sizes.2.1

end Cryptix.CertiAkita.LinkKernel
