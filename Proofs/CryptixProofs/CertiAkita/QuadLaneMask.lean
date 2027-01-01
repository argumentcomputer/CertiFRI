import CryptixProofs.CertiAkita.QuadLaneMaskView

/-!
# Prescribed challenge with all other lanes visible

The first coherent split fixes all non-lane addresses. The selected
lane of each seed is then determined before the second split. After
fixing the remaining lanes, the target is an ordinary prescribed
function and the final seed is a function of the measured output.
Neither split consumes an additional active query.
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

private def join (keep : Space → Prop) (F G : Hash) : Hash := fun z =>
  if keep z then F z else G z

private def key (keep : Space → Prop) (z : Space) : Space ⊕ Space :=
  if keep z then .inl z else .inr z

private theorem undo (keep : Space → Prop) : Function.LeftInverse (Sum.elim id id) (key keep) := by
  intro z
  by_cases h : keep z <;> simp [key,h]

private def route (keep : Space → Prop) : Space ↪ Space ⊕ Space :=
  ⟨key keep,(undo keep).injective⟩

private theorem routed (keep : Space → Prop) (F G : Hash) :
    Sum.elim F G ∘ route keep = join keep F G := by
  funext z
  change Sum.elim F G (key keep z) = _
  by_cases h : keep z <;> simp [key,join,h]

private def lanes (z : Space) := tagCode z = 249

private theorem fixed_rest (F G : Hash) : rest (join lanes F G) = rest G := by
  funext z
  by_cases h : tagCode z = 249 <;> simp [rest,join,lanes,h]

private theorem fixed_mask (pick : Pick) (F other G : Hash) :
    mask pick (join lanes (join (Chosen (pick (rest G))) F other) G) =
      mask pick (join lanes other G) := by
  funext z
  rw [mask,mask,fixed_rest,fixed_rest]
  by_cases h : Chosen (pick (rest G)) z
  · simp only [ite_eq_left h]
  · simp only [join,ite_eq_right h]

private theorem selected_draw (pick : Pick) (F other G : Hash) (d : P3.Digest64) :
    draw (join lanes (join (Chosen (pick (rest G))) F other) G) d (pick (rest G) d) =
      draw F d (pick (rest G) d) := by
  let i := pick (rest G) d
  have live : lanes (addr d i) := lane_code d i
  have selected : Chosen (pick (rest G)) (addr d i) := ⟨d,rfl⟩
  change QuadShell.draw (join lanes (join (Chosen (pick (rest G))) F other) G (addr d i)) =
    QuadShell.draw (F (addr d i))
  simp only [join,ite_eq_left live,ite_eq_left selected]

variable {W : Type} [Fintype W]

private theorem conditional (keep : Space → Prop) (C : Prover Space Digest64 W) (Q : ℕ)
    (P : W → Hash → Prop) (B : ℝ)
    (each : ∀ (G : Hash) (U : Type) [Fintype U]
      (D : Prover Space Digest64 U) (read : U → W),
      probability D xor Q (fun u F => P (read u) (join keep F G)) ≤ B) :
    probability C xor Q P ≤ B := by
  let D := Qrom.InputEmbed.simulator (route keep) C
  let base := addr default 0
  let S := Qrom.JointSingle.simulator D base base
  let event := fun (u : Qrom.JointSingle.Work Space Space Digest64 W)
      (F G : Hash) => P u.2.2 (Sum.elim F G ∘ route keep)
  have first := Qrom.InputEmbed.probability_eq (route keep) C xor Q P
  have second := Qrom.JointSingle.probability_eq D xor base base Q
    (fun w T => P w (T ∘ route keep))
  have bound : S.probability₂ xor Q event ≤ B := by
    apply Qrom.Joint.left_bound
    intro G
    simp only [event,routed]
    exact each G _ (S.left xor G) (fun u => u.2.2.2.2)
  exact first.trans_le (second.trans_le bound)

theorem masked_bound (pick : Pick) (target : Hash → Target) (seed : W → Hash → P3.Digest64)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      let d := seed w (rest H)
      let i := pick (rest H) d
      draw H d i = target (mask pick H) d i) ≤ price Q := by
  apply conditional lanes C Q
  intro G U inst D read
  apply conditional (Chosen (pick (rest G))) D Q
  intro other V inst' E read'
  simp only [fixed_rest,fixed_mask,selected_draw]
  let d := fun v => seed (read (read' v)) (rest G)
  exact selected_bound (target (mask pick (join lanes other G))) d
    (fun v => pick (rest G) (d v)) E Q

end Cryptix.CertiAkita.QuadLane
