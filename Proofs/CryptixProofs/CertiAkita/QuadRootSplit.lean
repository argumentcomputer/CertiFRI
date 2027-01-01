import CryptixProofs.CertiAkita.QuadRootSplitChannel
import CryptixProofs.CertiAkita.QuadRootSplitFixed
import CryptixProofs.CertiAkita.InputEmbed
import CryptixProofs.CertiAkita.JointSingle
import CryptixProofs.CertiAkita.JointBounds

/-!
# Oracle-dependent sources restricted to the commitment root domain

First route the original query coherently into one of two oracle
registers. Each register receives at most the original Q calls.
Conditioning on the root register fixes the source, while the
seven transcript callbacks still use the independent active oracle.
The prover retains both registers throughout the simulation.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadRootSplit

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space)
open LinkCoin (tagCode)
open LinkPath (Hash)
open QuadPath (channel parent drawPlace sessionPlace)
open Cryptix.CertiWHIR (WhirHashOracle)
open QuadGame (Failure OpeningError)
open QuadCheck (Packet)
open QuadColumn (Source)
open WideAir (Public)
open Qrom (Prover probability xor)
open scoped Classical

set_option exponentiation.threshold 512


private def key (z : Space) : Space ⊕ Space :=
  if tagCode z = 275 then .inr z else .inl z

private theorem undo : Function.LeftInverse (Sum.elim id id) key := by
  intro z
  by_cases isRoot : tagCode z = 275 <;> simp [key,isRoot]

private def route : Space ↪ Space ⊕ Space := ⟨key,undo.injective⟩

private theorem merge_eq (F G : Hash) : Sum.elim F G ∘ route = merge F G := by
  funext z
  change Sum.elim F G (key z) = _
  by_cases isRoot : tagCode z = 275 <;> simp [key,merge,isRoot]

variable {W : Type} [Fintype W]

private theorem condition (C : Prover Space Digest64 W) (Q : ℕ)
    (P : W → Hash → Prop) (B : ℝ)
    (fixedRoot : ∀ (G : Hash) (U : Type) [Fintype U]
      (D : Prover Space Digest64 U) (read : U → W),
      probability D xor Q (fun u F => P (read u) (merge F G)) ≤ B) :
    probability C xor Q P ≤ B := by
  let D := Qrom.InputEmbed.simulator route C
  let base := drawPlace Digest64.zero 0
  let S := Qrom.JointSingle.simulator D base base
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (F G : Hash) => P u.2.2 (Sum.elim F G ∘ route)
  have first := Qrom.InputEmbed.probability_eq route C xor Q P
  have second := Qrom.JointSingle.probability_eq D xor base base Q
    (fun w T => P w (T ∘ route))
  have bound : S.probability₂ xor Q event ≤ B := by
    apply Qrom.Joint.left_bound
    intro G
    simp only [event,merge_eq]
    exact fixedRoot G _ (S.left xor G) (fun u => u.2.2.2.2)
  exact first.trans_le (second.trans_le bound)

theorem joint (X : Hash → Source) (A : WhirHashOracle) (x : Public)
    (bytes : W → Packet) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      Failure (X (roots H)) A x (bytes w) H ∧
        ¬ OpeningError (X (roots H)) A x (bytes w) H) ≤ QuadDraw.cost Q := by
  apply condition C Q
  intro G U inst D read
  have bound := fixed (X (roots G)) A x (bytes ∘ read) D Q
  simpa only [Failure,OpeningError,roots_merge,channel_merge,Function.comp_apply] using bound

end Cryptix.CertiAkita.QuadRootSplit
