import CryptixProofs.CertiAkita.DirectSignedMask
import CryptixProofs.CertiAkita.QuadShellCancel

/-!
# A differing partial fixes one signed lane

With all other lanes fixed, two valid challenges solving the folded
identity at a differing block would cancel on a nonzero carrier.
The index is chosen only for unequal tables, so the definitions also
cover the empty table without a positivity hypothesis on the width.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.SignedMask

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open DigitCheck (Edge)
open QuadShell (Challenge)
open Qrom (Prover probability xor)
open scoped Classical

open QuadField (K L)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (liftCarrier)

structure Problem where
  n : ℕ
  bound : n ≤ 1024
  saved : Fin n → Fin 256 → L
  actual : Fin n → Fin 256 → L

namespace Problem

variable (p : Problem)

def Folded (e : Edge) (d : Digest64) (H : Hash) : Prop :=
  ∀ j, (∑ b : Fin p.n, convolution
    (liftCarrier (QuadProduct.lift (draw e H d (b.castLE p.bound)).get)) (p.saved b) j) =
      ∑ b : Fin p.n, convolution
        (liftCarrier (QuadProduct.lift (draw e H d (b.castLE p.bound)).get)) (p.actual b) j

def diff (b : Fin p.n) := p.saved b - p.actual b

theorem differing (bad : p.saved ≠ p.actual) : ∃ b, p.diff b ≠ 0 := by
  by_contra none
  apply bad
  funext b
  exact sub_eq_zero.mp (Classical.byContradiction fun ne => none ⟨b,ne⟩ : p.diff b = 0)

def choose (bad : p.saved ≠ p.actual) : Fin p.n := Classical.choose (p.differing bad)

theorem chosen (bad : p.saved ≠ p.actual) : p.diff (p.choose bad) ≠ 0 :=
  Classical.choose_spec (p.differing bad)

def term (b : Fin p.n) (v : Challenge) : Fin 256 → L :=
  convolution (liftCarrier (QuadProduct.lift v.get)) (p.diff b)

def others (e : Edge) (d : Digest64) (H : Hash) (b : Fin p.n) : Fin 256 → L :=
  ∑ i ∈ Finset.univ.erase b, p.term i (draw e H d (i.castLE p.bound))

def Solves (e : Edge) (d : Digest64) (H : Hash) (b : Fin p.n) (v : Challenge) : Prop :=
  QuadShell.Valid v ∧ p.term b v + p.others e d H b = 0

private theorem right_sub (x y z : Fin 256 → L) (j : Fin 256) :
    convolution x (y-z) j = convolution x y j - convolution x z j := by
  rw [convolution,convolution,convolution,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold convolutionTerm
  split <;> simp only [Pi.sub_apply,mul_sub,neg_sub_neg,neg_sub]

variable {e : Edge} {d : Digest64} {H : Hash}

theorem vanishes (agree : p.Folded e d H) :
    (∑ b : Fin p.n, p.term b (draw e H d (b.castLE p.bound))) = 0 := by
  funext j
  rw [Finset.sum_apply,Pi.zero_apply]
  simp only [term,diff,right_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (agree j)

theorem solves (b : Fin p.n) (agree : p.Folded e d H) :
    p.Solves e d H b (draw e H d (b.castLE p.bound)) := by
  refine ⟨QuadShell.draw_valid _,?_⟩
  exact (Finset.add_sum_erase Finset.univ
    (fun i => p.term i (draw e H d (i.castLE p.bound))) (Finset.mem_univ b)).trans
      (p.vanishes agree)

theorem unique {b : Fin p.n} (live : p.diff b ≠ 0) {u v : Challenge}
    (hu : p.Solves e d H b u) (hv : p.Solves e d H b v) : u = v := by
  have eq : p.term b u = p.term b v := add_right_cancel (hu.2.trans hv.2.symm)
  by_contra ne
  exact live (QuadShell.cancel hu.1 hv.1 ne eq)

def predicted (e : Edge) (d : Digest64) (H : Hash) (b : Fin p.n) : Challenge :=
  @dite Challenge (∃ v, p.Solves e d H b v) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => Vector.replicate 256 0)

theorem predicted_eq {b : Fin p.n} (live : p.diff b ≠ 0) {v : Challenge}
    (hit : p.Solves e d H b v) : v = p.predicted e d H b := by
  have ex : ∃ u, p.Solves e d H b u := ⟨v,hit⟩
  rw [predicted,dite_eq_left ex]
  exact p.unique live hit (Classical.choose_spec ex)

end Problem

end Cryptix.CertiAkita.Direct.SignedMask
