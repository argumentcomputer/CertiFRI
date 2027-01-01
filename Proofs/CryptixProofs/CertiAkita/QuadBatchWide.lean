import CryptixProofs.CertiAkita.QuadBatch

/-!
# Wide true moments when a sign report is wrong

A differing power coefficient remains a discrepancy regardless of
the constant terms. Both constants may be arbitrary functions of
the first two challenge coordinates. Only a discrepancy consisting
solely of diagonal differences requires a bound on the true table.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadBatch

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (p K E L model)
open QuadDraw (Limited)
open LinkLift (Diagonals evalAt row)
open scoped Classical


variable {d d' : Diagonals} {v : Reports}

private theorem impossible (n : ℕ) : Limited (fun _ : L => False) n :=
  ⟨∅,by simp,fun _ h => h.elim⟩

theorem wrong_probe_rate (v : Reports) (z : Fin 704 → K) (a b : L → L → L)
    (wrong : ∃ i, (v i : K) ≠ z i) :
    FractionLE (fun u : Fin 3 → Digest64 => ∃ r s w, QuadDraw.post? u = some (r,s,w) ∧
      LinkSign.mix (a (model r) (model s)) (fun i => (v i : L)) (model w) =
      LinkSign.mix (b (model r) (model s)) (fun i => algebraMap K L (z i)) (model w))
      (834/2^280) := by
  have ne : ∃ i, (v i : L) ≠ algebraMap K L (z i) := by
    obtain ⟨i,neq⟩ := wrong
    refine ⟨i,fun eq => neq ((algebraMap K L).injective ?_)⟩
    rw [map_intCast]
    exact eq
  let miss := fun r s w : L =>
    LinkSign.mix (a r s) (fun i => (v i : L)) w =
    LinkSign.mix (b r s) (fun i => algebraMap K L (z i)) w
  have scarce (r s : L) : Limited (miss r s) 704 :=
    LinkSign.power_roots (a r s) (b r s) (fun i => (v i : L))
      (fun i => algebraMap K L (z i)) ne
  have bound := QuadDraw.post_rate (fun _ => False) (fun _ _ => False) miss
    (impossible 126) (fun _ _ => impossible 4) (fun r s _ _ => scarce r s)
  apply bound.mono_left
  rintro u ⟨r,s,w,hit,same⟩
  exact ⟨r,s,w,hit,.inr (.inr same)⟩

theorem field_post_rate' (hd : LinkLift.Bounded d) (hv : Bounded v) (z : Fin 704 → K)
    (bad : (LinkLift.Bounded d' ∧ d ≠ d') ∨ ∃ i, (v i : K) ≠ z i) :
    FractionLE (fun u : Fin 3 → Digest64 => ∃ r s w, QuadDraw.post? u = some (r,s,w) ∧
      eval d v (model r) (model s) (model w) =
        LinkSign.mix (evalAt d' (model r) (model s)) (fun i => algebraMap K L (z i)) (model w))
      (834/2^280) := by
  rcases bad with ⟨bound,ne⟩ | wrong
  · exact field_post_rate hd bound hv z (.inl ne)
  · exact wrong_probe_rate v z (evalAt d) (evalAt d') wrong

end Cryptix.CertiAkita.QuadBatch
