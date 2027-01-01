import CryptixProofs.CertiAkita.QuadSuccessorSumReceipt

/-!
# An affine form over the committed digit grid

An affine expression admits a public constant and one coefficient
per padded address. Arrays are accessed with the same zero-extension
convention as the one-digit commitment.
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

variable {S : Type} [CommRing S] {σ : K →+* S} {N : ℕ}

def Aff (σ : K →+* S) (N : ℕ) (f : Array F → S) :=
  ∃ (c : S) (w : Fin N → S), ∀ u : Array F, u.size ≤ N →
    f u = c + ∑ i : Fin N, w i * σ (scalar (u.getD i.val 0))

abbrev Base (N : ℕ) := Aff (RingHom.id K) N
abbrev Ext (N : ℕ) := Aff (algebraMap K L) N

namespace Aff

variable {f g : Array F → S}

theorem const (σ : K →+* S) (N : ℕ) (a : S) : Aff σ N (fun _ => a) :=
  ⟨a,fun _ => 0,fun _ _ => by simp⟩

theorem add (h : Aff σ N f) (k : Aff σ N g) : Aff σ N (fun u => f u + g u) := by
  obtain ⟨a,w,h⟩ := h
  obtain ⟨b,z,k⟩ := k
  refine ⟨a+b,fun i => w i+z i,fun u fit => ?_⟩
  simp only [h u fit,k u fit,add_mul,Finset.sum_add_distrib]
  ac_rfl

theorem neg (h : Aff σ N f) : Aff σ N (fun u => -f u) := by
  obtain ⟨a,w,h⟩ := h
  refine ⟨-a,fun i => -w i,fun u fit => ?_⟩
  simp [h u fit,Finset.sum_neg_distrib,add_comm]

theorem sub (h : Aff σ N f) (k : Aff σ N g) : Aff σ N (fun u => f u - g u) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem scale (h : Aff σ N f) (a : S) : Aff σ N (fun u => a * f u) := by
  obtain ⟨b,w,h⟩ := h
  exact ⟨a*b,fun i => a*w i,fun u fit => by
    simp only [h u fit,mul_add,Finset.mul_sum,mul_assoc]⟩

theorem mul (h : Aff σ N f) (a : S) : Aff σ N (fun u => f u * a) := by
  simp only [mul_comm _ a]
  exact h.scale a

theorem sum {I : Type} [Fintype I] (f : Array F → I → S)
    (h : ∀ i, Aff σ N (fun u => f u i)) : Aff σ N (fun u => ∑ i, f u i) := by
  unfold Aff at h
  choose c w hw using h
  refine ⟨∑ i, c i,fun j => ∑ i, w i j,fun u fit => ?_⟩
  simp only [fun i => hw i u fit,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun i j => w i j * σ (scalar (u.getD j.val 0)))]

theorem embed {z : Array F → K} (h : Base N z) :
    Ext N (fun u => algebraMap K L (z u)) := by
  obtain ⟨a,w,h⟩ := h
  refine ⟨algebraMap K L a,fun i => algebraMap K L (w i),fun u fit => ?_⟩
  simp only [h u fit,RingHom.id_apply,map_add,map_sum,map_mul]

theorem coord (N i : ℕ) : Base N (fun u => scalar (u.getD i 0)) := by
  by_cases live : i < N
  · refine ⟨0,fun j => if j.val = i then 1 else 0,fun u _ => ?_⟩
    rw [Finset.sum_eq_single_of_mem ⟨i,live⟩ (Finset.mem_univ _)]
    · simp
    · intro j _ ne
      have neq : j.val ≠ i := fun eq => ne (Fin.ext eq)
      simp only [ite_eq_right neq,zero_mul]
  · refine ⟨0,fun _ => 0,fun u fit => ?_⟩
    dsimp only
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega)]
    simp

theorem convolve_right {d : ℕ} (x : Fin d → S) (y : Array F → Fin d → S)
    (hy : ∀ k, Aff σ N (fun u => y u k)) (k : Fin d) :
    Aff σ N (fun u => convolution x (y u) k) := by
  unfold convolution
  apply sum
  intro j
  unfold convolutionTerm
  by_cases h : j.val ≤ k.val
  · simp only [dite_eq_left h]
    exact (hy j).scale _
  · simp only [dite_eq_right h]
    exact ((hy j).scale _).neg

theorem convolve_left {d : ℕ} (x : Array F → Fin d → S) (y : Fin d → S)
    (hx : ∀ k, Aff σ N (fun u => x u k)) (k : Fin d) :
    Aff σ N (fun u => convolution (x u) y k) := by
  unfold convolution
  apply sum
  intro j
  unfold convolutionTerm
  by_cases h : j.val ≤ k.val
  · simp only [dite_eq_left h]
    exact (hx _).mul _
  · simp only [dite_eq_right h]
    exact ((hx _).mul _).neg

end Aff
end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
