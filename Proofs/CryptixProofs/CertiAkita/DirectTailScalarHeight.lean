import CryptixProofs.CertiAkita.DirectTailScalarCommit

/-!
# Coefficient and energy bounds for the live response

Each input coefficient has centered magnitude at most eight.
The shell contributes at most 64 such terms per output coefficient
per live block. No distribution or independence property is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open QuadField (p scalar)
open QuadSuccessor (Columns)
open QuadSuccessor.Radix16 (planes outer)
open DigitCheck (shape)
open Product.Fold (carrierCells carrierFold signedAction)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (iota)
open QuadProduct (lift)

def laneValues (a : Profile) (ch : ℕ → QuadShell.Challenge)
    (b : Fin (blocks a)) : Fin 256 → K := lift (ch b.val).get

def signedResponse (a : Profile) (v : Array F) (ch : ℕ → QuadShell.Challenge) :=
  carrierFold 256 v (laneValues a ch)

theorem signedResponse_bound (a : Profile) (v : Array F) (ch : ℕ → QuadShell.Challenge)
    (short : ExtractRegistry.Bounded 8 v) (valid : ∀ b : Fin (blocks a), QuadShell.Valid (ch b.val))
    (i : Fin 256) (k : Fin 1024) :
    (signedResponse a v ch i k).valMinAbs.natAbs ≤ height a := by
  unfold signedResponse carrierFold
  refine (QuadPartial.center_sum _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (blocks a), (64*8 : ℕ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      exact QuadPartial.stride_height (valid b) _ (fun j => short _) k
    _ = _ := by simp [height,Nat.mul_comm]

theorem signedResponse_energy (a : Profile) (v : Array F) (ch : ℕ → QuadShell.Challenge)
    (short : ExtractRegistry.Bounded 8 v) (valid : ∀ b : Fin (blocks a), QuadShell.Valid (ch b.val)) :
    (∑ i : Fin 256, ∑ k : Fin 1024, (signedResponse a v ch i k).valMinAbs.natAbs^2) ≤
      262144*(height a)^2 := by
  calc
    _ ≤ ∑ _ : Fin 256, ∑ _ : Fin 1024, (height a)^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        Nat.pow_le_pow_left (signedResponse_bound a v ch short valid i k) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Nat.mul_assoc]

theorem sampledResponse_bound (h : Header) (v : Array F)
    (short : ExtractRegistry.Bounded 8 v) (i : Fin 256) (k : Fin 1024) :
    (signedResponse h.a v (lane (seed h)) i k).valMinAbs.natAbs ≤ height h.a :=
  signedResponse_bound h.a v _ short (fun _ => QuadShell.draw_valid _) i k

theorem response_prefix_bound (a : Profile) (v u : Array F) (ch : ℕ → QuadShell.Challenge)
    (short : ExtractRegistry.Bounded 8 v) (valid : ∀ b : Fin (blocks a), QuadShell.Valid (ch b.val))
    (stored : ∀ (i : Fin 256) (k : Fin 1024),
      scalar (u.getD (i.val*1024+k.val) 0) = signedResponse a v ch i k)
    (r : ℕ) (live : r < 262144) :
    (scalar (u.getD r 0)).valMinAbs.natAbs ≤ height a := by
  let i : Fin 256 := ⟨r/1024,by omega⟩
  let k : Fin 1024 := ⟨r%1024,by omega⟩
  have addr : i.val*1024+k.val = r := by dsimp [i,k];omega
  rw [← addr,stored]
  exact signedResponse_bound a v ch short valid i k

end Cryptix.CertiAkita.Direct.Tail
