import CryptixProofs.CertiAkita.QuadPathPostView

/-!
# The p275 post-report bound in one scalar quantum oracle

The first two absorptions select the seed and report-binding keys.
After freezing all complementary coordinates, a single recorded row
suffices for the three challenge digests. The prover may query any
of the domains in superposition before choosing the measured packet.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open Cryptix.CertiFRI.Oracle (FractionLE)
open Qrom (Prover probability xor)
open Qrom.Restriction (splice)
open scoped Classical

private def postMark (test : PostSide → Seed → Bind → Qrom.Chain.Row 2 → Prop)
    (G : PostSide) : List Key → Qrom.Chain.Row 2 → Prop
  | [.bind b,.start a] => test G a b
  | _ => fun _ => False

private theorem post_hit (test : PostSide → Seed → Bind → Qrom.Chain.Row 2 → Prop)
    (p : Input) (F : PostOracle) (G : PostSide) :
    let H := splice postPlace F G
    test (postPrior H) p.seed (boundKey H p) (postView H (d1 H p)) ↔
      let chain := Qrom.Chain.book F (steps p 0) [] p.seed.root
      postMark test G chain.1 (fun i => F (.inr (((),chain.2),i))) := by
  dsimp only
  rw [post_prior_splice,post_view_splice,d1_parent,post_parent_splice,
    boundKey,d0_parent,post_parent_splice]
  rfl

theorem second_bound {W : Type} [Fintype W]
    (test : PostSide → Seed → Bind → Qrom.Chain.Row 2 → Prop)
    (pick : W → Input) (C : Prover Space Digest64 W) (Q : ℕ) {ε : ℝ}
    (pos : 0 ≤ ε) (rare : ∀ G a b, FractionLE (test G a b) ε) :
    probability C xor Q (fun w H =>
      test (postPrior H) (pick w).seed (boundKey H (pick w)) (postView H (d1 H (pick w)))) ≤
      Qrom.Chain.price Q 3 ε := by
  have rate (G : PostSide) (ms : List Key) : FractionLE (postMark test G ms) ε := by
    unfold postMark
    split
    · exact rare G _ _
    · exact FractionLE.false.mono_right pos
  apply Qrom.Restriction.ambient_bound postPlace C Q _ _ (.inr (((),Digest64.zero),0))
  intro G U inst A read
  refine Qrom.Chain.selected_bound Key.prev 2 (postMark test G)
    (fun u => steps (pick (read u)) 0) (fun u => (pick (read u)).seed.root)
    _ A Q pos (fun ms _ => rate G ms)
    (fun u => layout (pick (read u)) 0) (fun u => steps_size (pick (read u)) 0) ?_
  intro u F hit
  exact fun _ _ _ => (post_hit test (pick (read u)) F G).mp hit

end Cryptix.CertiAkita.QuadPath
