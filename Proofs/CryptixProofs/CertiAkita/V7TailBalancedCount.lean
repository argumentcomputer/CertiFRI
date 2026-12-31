import CryptixProofs.CertiAkita.V7TailBalanced

/-!
# Exact counts on a finite tail row

There are 12,288 bits in the 24 input digests. The image keeps
28 + 187n bits. Every complete output tuple has the indicated
number of preimages, including tuples containing repeated indices.
No claim about the distribution of verifier queries enters this count.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiFRI.Oracle.Program
open Qrom.Chain (Row)
open scoped Classical

theorem input_count : Fintype.card (Row 23) = 2^12288 := by
  let e : Cryptix.CertiBlake2b.Digest64 ≃ Digest64 :=
    ⟨toP3Digest,ofP3Digest,ofP3Digest_toP3Digest,toP3Digest_ofP3Digest⟩
  unfold Row Qrom.Linked.Stream
  rw [Fintype.card_fun,Fintype.card_congr e,card_digest64,Fintype.card_fin,←pow_mul]

theorem output_count (n : ℕ) : Fintype.card (Challenges n) = 2^(28+187*n) := by
  unfold Challenges
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    ←pow_mul,Nat.mul_comm n 187,pow_add]

private theorem counts {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y} (h : Balanced f) (y : Y) [DecidablePred fun x => f x = y] :
    Fintype.card Y * Fintype.card {x // f x = y} = Fintype.card X := by
  obtain ⟨Z,_,e,h⟩ := h
  let fiber : {x // f x = y} ≃ Z := {
    toFun x := (e x.val).2
    invFun z := ⟨e.symm (y,z),by rw [←h,e.apply_symm_apply]⟩
    left_inv x := by
      apply Subtype.ext
      apply e.injective
      dsimp only
      rw [e.apply_symm_apply]
      exact Prod.ext (by rw [h,x.property]) rfl
    right_inv z := by dsimp only;rw [e.apply_symm_apply] }
  rw [Fintype.card_congr fiber,Fintype.card_congr e,Fintype.card_prod]

theorem fiber_count {n : ℕ} (le : n ≤ 32) (y : Challenges n) :
    Fintype.card {row // projection n row = y} = 2^(12288-(28+187*n)) := by
  have same := counts (balanced le) y
  rw [output_count,input_count] at same
  refine Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (28+187*n)) ?_
  rw [same,←pow_add,Nat.add_sub_of_le (by omega)]

private theorem avg_eq {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    {f : X → Y} (h : Balanced f) (g : Y → ℝ) :
    avg (fun x => g (f x)) = avg g := by
  obtain ⟨Z,_,e,h⟩ := h
  have : Nonempty Z := Nonempty.map (fun x => (e x).2) inferInstance
  let t := fun q : Y × Z => g q.1
  calc
    _ = avg (fun x => t (e x)) := by simp only [t,h]
    _ = avg t := by unfold avg;rw [Fintype.card_congr e,Equiv.sum_comp e]
    _ = _ := by rw [avg_prod];simp only [t,avg_const]

theorem independent {n : ℕ} (le : n ≤ 32)
    (f : Fin (2^28) → (Fin 187 → Fin (2^n)) → ℝ) :
    avg (fun row => f (projection n row).1 (projection n row).2) =
      avg (fun d => avg (f d)) := by
  exact (avg_eq (balanced le) (Function.uncurry f)).trans (avg_prod _)

theorem atom {n : ℕ} (le : n ≤ 32) (y : Challenges n) :
    avg (fun row => if projection n row = y then (1:ℝ) else 0) =
      1/(2:ℝ)^(28+187*n) := by
  rw [avg_eq (balanced le) (fun x => if x = y then (1:ℝ) else 0)]
  rw [avg,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ y),output_count]
  push_cast
  rfl

end Cryptix.CertiAkita.V7.Tail
