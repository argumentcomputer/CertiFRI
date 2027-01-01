import CryptixProofs.CertiAkita.DirectSignedMaskSelected

/-!
# Conditioning on the other signed lanes in one physical oracle

First fix the addresses outside this fold's personalization. This
determines a function selecting one lane for every possible seed.
A second split fixes every address except those selected lanes.
The target sees this masked oracle and the seed may depend on the
measured prover output. Both oracle splits preserve the query count.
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

open OracleSplit (Based hide join)

private def hit (e : Edge) (index : Digest64 → Fin 1024)
    (t : Target) (d : Digest64) (H : Hash) :=
  draw e H d (index d) = t d (index d)

private theorem hit_based (e : Edge) (index : Digest64 → Fin 1024)
    (t : Target) (d : Digest64) :
    Based (Chosen e index) (hit e index t d) := by
  intro H G
  have selected : Chosen e index (addr e d (index d)) := ⟨d,rfl⟩
  simp only [hit,draw,join,ite_eq_left selected]

variable {W : Type} [Fintype W]

theorem chosen_bound (e : Edge) (index : Digest64 → Fin 1024)
    (target : Hash → Target) (seed : W → Digest64)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      draw e H (seed w) (index (seed w)) =
        target (hide (Chosen e index) H) (seed w) (index (seed w))) ≤ QuadLane.price Q := by
  refine OracleSplit.lift (Chosen e index) (hit e index) (hit_based e index) Q
    (QuadLane.price Q) ?_ target (fun _ => seed) C
  intro U inst t select D
  exact selected_bound e t select (fun u => index (select u)) D Q

private def predict (e : Edge) (pick : Pick) (target : Hash → Target)
    (G : Hash) (d : Digest64) (H : Hash) :=
  draw e H d (pick G d) =
    target (join (lanes e) (hide (Chosen e (pick G)) H) G) d (pick G d)

private theorem predict_based (e : Edge) (pick : Pick) (target : Hash → Target)
    (G : Hash) (d : Digest64) :
    Based (lanes e) (predict e pick target G d) := by
  intro H A
  have same : join (lanes e) (hide (Chosen e (pick G)) (join (lanes e) H A)) G =
      join (lanes e) (hide (Chosen e (pick G)) H) G := by
    funext z
    by_cases h : lanes e z
    · simp only [join,hide,ite_eq_left h]
    · simp only [join,ite_eq_right h]
  have live : lanes e (addr e d (pick G d)) := rfl
  rw [predict,predict,same,draw,draw,join,ite_eq_left live]

theorem rejoin (e : Edge) (pick : Pick) (H : Hash) :
    join (lanes e) (hide (Chosen e (pick (rest e H))) H) (rest e H) = mask e pick H := by
  funext z
  by_cases live : lanes e z
  · exact ite_eq_left live
  · exact (ite_eq_right live).trans ((rest_off e H live).trans (mask_off e pick H live).symm)

theorem masked_bound (e : Edge) (pick : Pick) (target : Hash → Target)
    (seed : W → Hash → Digest64) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      let d := seed w (rest e H)
      let i := pick (rest e H) d
      draw e H d i = target (mask e pick H) d i) ≤ QuadLane.price Q := by
  have fixed : ∀ {U : Type} [Fintype U] (G : Hash) (select : U → Digest64)
      (D : Prover Space Digest64 U),
      probability D xor Q (fun u => predict e pick target G (select u)) ≤ QuadLane.price Q := by
    intro U inst G select D
    exact chosen_bound e (pick G) (fun other => target (join (lanes e) other G)) select D Q
  have bound := OracleSplit.lift (lanes e) (predict e pick target) (predict_based e pick target)
    Q (QuadLane.price Q) fixed id (fun G w => seed w G) C
  simp only [id_eq,predict,← show rest e = hide (lanes e) from rfl,rejoin] at bound
  exact bound

end Cryptix.CertiAkita.Direct.SignedMask
