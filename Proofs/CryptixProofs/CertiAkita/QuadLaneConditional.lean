import CryptixProofs.CertiAkita.QuadLaneConditionalView
import CryptixProofs.CertiAkita.InputEmbed
import CryptixProofs.CertiAkita.JointSingle
import CryptixProofs.CertiAkita.JointBounds

/-!
# Prescribed lane for a seed computed from the complementary oracle

The prover can query the entire shared oracle in superposition.
After splitting the calls coherently, a fixed complementary oracle
defines both the verifier's seed function and one prescribed vector
per seed and index. Only the measured workspace selects the lane.
No additional active query or guess of the seed is charged.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadLane

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space blake payload put put_inj put_size toDigest)
open LinkPath (Hash)
open Fp128 (le le_size)
open QuadShell (Challenge)
open QuadRoot (Profile)


open LinkCoin (tagCode)
open Qrom (Prover probability xor)
open scoped Classical

private def key (z : Space) : Space ⊕ Space :=
  if tagCode z = 249 then .inl z else .inr z

private theorem undo : Function.LeftInverse (Sum.elim id id) key := by
  intro z
  by_cases lane : tagCode z = 249 <;> simp [key,lane]

private def route : Space ↪ Space ⊕ Space := ⟨key,undo.injective⟩

private def together (F G : Hash) : Hash := Sum.elim F G ∘ route

private theorem rest_together (F G : Hash) : rest (together F G) = rest G := by
  funext z
  by_cases lane : tagCode z = 249 <;>
    simp [rest,together,route,key,lane]

private theorem draw_together (F G : Hash) (d : P3.Digest64) (i : Fin 2048) :
    draw (together F G) d i = draw F d i := by
  have call : together F G (addr d i) = F (addr d i) := by
    change Sum.elim F G (key (addr d i)) = _
    simp only [key,ite_eq_left (lane_code d i),Sum.elim_inl]
  exact congrArg QuadShell.draw call

variable {W : Type} [Fintype W]

private theorem condition (C : Prover Space Digest64 W) (Q : ℕ)
    (P : W → Hash → Prop) (B : ℝ)
    (each : ∀ (G : Hash) (U : Type) [Fintype U]
      (D : Prover Space Digest64 U) (read : U → W),
      probability D xor Q (fun u F => P (read u) (together F G)) ≤ B) :
    probability C xor Q P ≤ B := by
  let D := Qrom.InputEmbed.simulator route C
  let base := addr default 0
  let S := Qrom.JointSingle.simulator D base base
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (F G : Hash) => P u.2.2 (together F G)
  have first := Qrom.InputEmbed.probability_eq route C xor Q P
  have second := Qrom.JointSingle.probability_eq D xor base base Q
    (fun w T => P w (T ∘ route))
  have bound : S.probability₂ xor Q event ≤ B := by
    apply Qrom.Joint.left_bound
    intro G
    exact each G _ (S.left xor G) (fun u => u.2.2.2.2)
  exact first.trans_le (second.trans_le bound)

theorem conditional_bound (target : Hash → Target) (seed : W → Hash → P3.Digest64)
    (index : W → Fin 2048) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      draw H (seed w (rest H)) (index w) = target (rest H) (seed w (rest H)) (index w)) ≤
      price Q := by
  apply condition C Q
  intro G U inst D read
  simp only [rest_together,draw_together]
  exact selected_bound (target (rest G)) (fun u => seed (read u) (rest G)) (index ∘ read) D Q

end Cryptix.CertiAkita.QuadLane
