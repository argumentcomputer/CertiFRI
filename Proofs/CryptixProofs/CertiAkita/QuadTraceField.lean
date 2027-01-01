import Cryptix.CertiAkita.QuadRing
import CryptixProofs.CertiAkita.QuadField
import CryptixProofs.CertiAkita.QuadTraceFlat

/-!
# Executable quadratic packing and recovery over the selected modulus

The scalar map embeds the canonical residues of p = 2¹²⁸ − 275.
Each extension slot uses the verified basis 1,u with u² = 2. The
half factor in the inverse is the executable inverse of two.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

open QuadField (K model scalar)

variable {n : ℕ}

def liftSlots (v : QuadRing.Slots n) : Slots K n :=
  fun i => (model (v i).1,model (v i).2)

def liftPacked (P : QuadRing.Packed n) : Packed K n :=
  fun a i => scalar (P a i)

theorem liftSlots_injective : Function.Injective (liftSlots (n := n)) := by
  intro x y eq
  funext i
  have both := Prod.mk.inj (congrFun eq i)
  exact Prod.ext (QuadField.model_injective both.1) (QuadField.model_injective both.2)

theorem liftPacked_injective : Function.Injective (liftPacked (n := n)) := by
  intro P Q eq
  funext a i
  exact QuadField.scalar_injective (congrFun (congrFun eq a) i)

theorem model_psi (v : QuadRing.Slots n) :
    liftPacked (QuadRing.psi v) = psi (liftSlots v) := by
  funext a i
  fin_cases a <;> rfl

theorem model_decode (P : QuadRing.Packed n) :
    liftSlots (QuadRing.decode P) = decode (liftPacked P) := by
  funext i
  apply Prod.ext
  · apply QuadraticAlgebra.ext
    · rfl
    · change scalar ((P 1 i - P 3 i)*QuadField.half) =
        (scalar (P 1 i) - scalar (P 3 i)) / 2
      rw [QuadField.scalar_mul,QuadField.scalar_sub,QuadField.scalar_half,div_eq_mul_inv]
  · apply QuadraticAlgebra.ext
    · rfl
    · change scalar ((P 1 i + P 3 i)*QuadField.half) =
        (scalar (P 1 i) + scalar (P 3 i)) / 2
      rw [QuadField.scalar_mul,QuadField.scalar_add,QuadField.scalar_half,div_eq_mul_inv]

private theorem model_fold (m : ℕ) (f : Fin m → QuadField.E) (z : QuadField.E) :
    model ((List.finRange m).foldl (fun s i => s + f i) z) =
      model z + ∑ i, model (f i) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,ih (fun i => f i.succ),
      QuadField.model_add,Fin.sum_univ_succ,add_assoc]

theorem model_dot (v w : QuadRing.Slots n) :
    model (QuadRing.dot v w) = dot (liftSlots v) (liftSlots w) := by
  refine (model_fold n (fun i => (v i).1 * (w i).1 + (v i).2 * (w i).2) 0).trans ?_
  rw [QuadField.model_zero,zero_add,dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QuadField.model_add,QuadField.model_mul,QuadField.model_mul]
  rfl

theorem model_recover (P Q : QuadRing.Packed n) :
    model (QuadRing.recover P Q) = recover (liftPacked P) (liftPacked Q) := by
  rw [QuadRing.recover,model_dot,model_decode,model_decode,recover]

theorem exec_decode_psi (v : QuadRing.Slots n) : QuadRing.decode (QuadRing.psi v) = v := by
  apply liftSlots_injective
  rw [model_decode,model_psi,decode_psi QuadField.two_ne]

theorem exec_psi_decode (P : QuadRing.Packed n) : QuadRing.psi (QuadRing.decode P) = P := by
  apply liftPacked_injective
  rw [model_psi,model_decode,psi_decode QuadField.two_ne]

theorem exec_recover_psi (v w : QuadRing.Slots n) :
    QuadRing.recover (QuadRing.psi v) (QuadRing.psi w) = QuadRing.dot v w := by
  rw [QuadRing.recover,exec_decode_psi,exec_decode_psi]

theorem model_recover_flat (hn : 0 < n) (P Q : QuadRing.Packed n) :
    model (QuadRing.recover P Q) =
      project hn (convolution (flatten (liftPacked P)) (sigmaNeg (flatten (liftPacked Q)))) := by
  rw [model_recover,normalized_flat hn QuadField.two_ne,blocks_flatten,blocks_flatten]

theorem model_psi_trace (hn : 0 < n) (v w : QuadRing.Slots n) :
    project hn (convolution (flatten (liftPacked (QuadRing.psi v)))
      (sigmaNeg (flatten (liftPacked (QuadRing.psi w))))) = model (QuadRing.dot v w) := by
  rw [model_psi,model_psi,project_psi hn QuadField.two_ne,model_dot]

end Cryptix.CertiAkita.QuadTrace
