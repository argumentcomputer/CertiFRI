import CheckV7Packed

/-!
# Joint reduction for the consecutive-word model

Charge two simulated calls for each real indexed query on the inner
side. The APQ2 script and its matrix witness still see the original
prover and actual call count. They do not run the simulation.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Packed

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64)

variable (counts : Layout k b) {W : Type} [Fintype W] (issue : W → Issue) (table : Public.Resolver)
    (Q : ℕ)

theorem price (n : ℕ) :
    21/256 * Pinned.target Q + 194/256 * (((2*Q+n+1:ℕ):ℝ)/2^128)^2 ≤
      215/256 * Combined.curve (2*Q) n := by
  have scale : Pinned.target Q ≤ Pinned.target (2*Q) := by unfold Pinned.target;gcongr;omega
  exact (add_le_add (mul_le_mul_of_nonneg_left scale (by positivity : (0:ℝ) ≤ 21/256))
    le_rfl).trans (Combined.price (2*Q) n)

variable (assigned : Public.Assigned (allow p) s table)
  (prepared : Profile.prepared k.sys b = true)
  (key : FixedKey.check (Profile.capped k.sys) b = true)
  (limit : Combined.total k.sys b (2*Q) ≤ 2^128)
include assigned prepared key limit

theorem joint (A : Qrom.Joint Public.Domain (Checked.Index k.sys b) Cryptix.CertiBlake2b.Digest64 W) :
    A.probability₂ Qrom.xor Q
      (fun w H G => failure p r f k b s init counts issue w (Sum.elim H G)) ≤
    A.probability₂ Qrom.xor Q
      (fun w H _ => Public.found s p.context table (fun x => (issue x).packet) w H) +
        215/256 * Combined.share k.sys b (2*Q) := by
  have range : 2*Q+1+Checked.usage k.sys b ≤ 2^128 := by
    unfold Combined.total Combined.checks at limit
    omega
  have inner : A.probability₂ Qrom.xor Q (fun w _ G => missing f k b init counts issue w G) ≤
      194/256 * (((2*Q+Checked.usage k.sys b+1:ℕ):ℝ)/2^128)^2 := by
    refine A.right_bound _ _ _ fun H => ?_
    exact individual f k b init counts
      (fun w : Public.Domain × Cryptix.CertiBlake2b.Digest64 × W => issue w.2.2)
      (A.right Qrom.xor Q H) Q prepared key range
  have outer := Combined.outer_bound k.sys b (allow p) s p.context table
    (fun x => (issue x).packet) A Q assigned
  refine (A.probability₂_split _ _ _ _ _ (split p r f k b s init counts issue)).trans
    ((add_le_add outer inner).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (price Q _)

theorem reduction (A : Qrom.Prover (Game.Domain k b) Cryptix.CertiBlake2b.Digest64 W) :
    Qrom.probability A Qrom.xor Q (failure p r f k b s init counts issue) ≤
      Qrom.probability A Qrom.xor Q (Game.matrix p k b s issue table) +
        215/256 * Combined.share k.sys b (2*Q) := by
  let u : Public.Domain := .inl (Public.fallback,OuterAir.Key.blank 9)
  let v := Checked.blank k.sys b
  let T := Game.Domain k b × Cryptix.CertiBlake2b.Digest64 × W
  rw [Qrom.JointSingle.probability_eq A Qrom.xor u v,Qrom.JointSingle.probability_eq A Qrom.xor u v]
  exact joint p r f k b s init counts (fun w : T => issue w.2.2) table Q
    assigned prepared key limit (Qrom.JointSingle.simulator A u v)

end Ix.Cert.Akita.Binding.Direct.Packed
