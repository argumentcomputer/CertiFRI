import CryptixProofs.CertiAkita.TaggedLog
import CryptixProofs.CertiAkita.RoundPrefix
import CryptixProofs.CertiAkita.FusedBalance
import CryptixProofs.CertiAkita.TaggedMixRate
import CryptixProofs.CertiAkita.TaggedSecurity
import CryptixProofs.CertiAkita.Vanishing
import CryptixProofs.CertiAkita.ImagesCheck

/-!
# Tests selected by the recorded prefix

The initial images and earlier messages determine the comparison
table and the two current sum-check messages. The mixing test reads
the new mapped evaluation from its key and uses the reply only to
evaluate a fixed affine equation.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Sumcheck Cryptix.CertiFRI.Oracle

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ)

abbrev Resolver := Rows p → ℕ → Fin q

def binaryTable (w : ℕ → Fin q) (i : ℕ) : Fin q :=
  if p.layout.binary i then mapped (w i) else 0

def rangeTest (img : Entry p tries) (w : ℕ → Fin q) (before : List (Entry p tries))
    (k : Key p tries) (u : Word) : Prop :=
  mark (rangeAt (tau0View p tries img) (fun i => mapped (w i))
      (before.map (rangeView p tries)) (rangeView p tries (k,(0,0))).1) u ∨
    (fitsDraw q 1 u.2 = true ∧ vanishes (p.tail+2) (binaryTable p w)
      (before.map (fun e => digit q e.2 0)) (digit q u 0))

def publicSum (root img : Entry p tries) :=
  mle (tau1View p tries img) (Params.target (cmView p tries root) (openingView p tries root)
    (valueView p tries root) (alphaView p tries img))

def publicRow (root img : Entry p tries) :=
  p.batch (pointView p tries root) (rootView p tries root)
    (alphaView p tries img) (tau1View p tries img)

def mixingTest (root img : Entry p tries) (w : ℕ → Fin q) (rs : List (Fin q))
    (k : Key p tries) :=
  mixHit (publicSum p tries root img - publicRow p tries root img w)
    (claimView p tries (k,(0,0)) - mappedTerm rs w) (binaryTerm p rs w)

def fusedTest (root img mix : Entry p tries) (w : ℕ → Fin q) (rs : List (Fin q))
    (before : List (Entry p tries)) (k : Key p tries) :=
  let γ := gammaView p tries mix
  let a := fusedWeight rs p.layout.binary γ (zetaView p tries mix)
  let m := fun i => publicRow p tries root img (basis i)
  mark (fusedAt (p.tail+2) (publicSum p tries root img + γ * claimView p tries mix)
    w m a (before.map (fusedView p tries)) (fusedView p tries (k,(0,0))).1)

/-- Select one test by the number of preceding entries. At the images
query the commitment to the table is already in the current key. The
blank word is used only for projections that ignore the answer. -/
def prefixTest (resolve : Resolver p) :
    List (Entry p tries) → Key p tries → Word → Prop
  | [], _ => fun _ => False
  | [root], k =>
    imageHit p (cmView p tries root) (openingView p tries root) (pointView p tries root)
      (valueView p tries root) (rootView p tries root) (resolve (imagesView p tries (k,(0,0))))
  | root :: img :: rest, k =>
    let w := resolve (imagesView p tries img)
    let n := p.tail+2
    if rest.length < n then rangeTest p tries img w rest k
    else
      let rs := (rest.take n).map (fun e => digit q e.2 0)
      match rest.drop n with
      | [] => mixingTest p tries root img w rs k
      | mix :: before => fusedTest p tries root img mix w rs before k

/-- The same bound holds for arbitrary prefixes, even if they could
never occur in a well-formed proof. -/
theorem prefix_rate (hq : Nat.Prime q) (resolve : Resolver p)
    (before : List (Entry p tries)) (k : Key p tries) :
    FractionLE (prefixTest p tries resolve before k) (((p.tail : ℝ)+9)/q) := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h4 : (4 : ℝ) ≤ (p.tail : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) p.tail]
  match before with
  | [] => exact FractionLE.false.mono_right (by positivity)
  | [root] => exact imageHit_rate hq p _ _ _ _ _ _
  | root :: img :: rest =>
    rw [prefixTest]
    dsimp only
    split
    · unfold rangeTest
      refine ((mark_rate hq _).or (vanishes_rate hq _ _ _)).mono_right ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hq0.le
    · split
      · exact (mix_rate hq _ _ _).mono_right (div_le_div_of_nonneg_right (by linarith) hq0.le)
      · exact (mark_rate hq _).mono_right (div_le_div_of_nonneg_right (by linarith) hq0.le)

end Cryptix.CertiAkita.OracleReplay.Tagged
