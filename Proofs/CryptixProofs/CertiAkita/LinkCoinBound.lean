import CryptixProofs.CertiAkita.LinkCoinSpace
import CryptixProofs.CertiAkita.LinkMaskAmbient
import CryptixProofs.CertiAkita.LinkMaskSelected

/-!
# Selected challenge streams in the shared digest space

The measured output selects the chain and its initial digest.
The terminal test may use the entire complementary function. Its
fraction bound is required separately for each fixed complement
and every history of the selected length.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open LinkDigest (Key Space)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Qrom.Chain (Address Row Steps copied book price)
open Qrom.Restriction (Extra splice splice_on splice_off)
open scoped Classical

variable {k : ℕ} (s : Stream k)

abbrev Side := Extra s.embed → Digest64

def On (H : Hash) : Qrom.Chain.Oracle Key k := H ∘ s.embed

def prior (H : Hash) : Side s := fun z => H z.1

def Hit (test : Side s → List Key → Row k → Prop) (fs : Steps Key)
    (start : Digest64) (H : Hash) : Prop :=
  let p := book (On s H) fs [] start
  test (prior s H) p.1 (s.view H p.2)

theorem on_splice (F : Qrom.Chain.Oracle Key k) (G : Side s) :
    On s (splice s.embed F G) = F :=
  funext (splice_on s.embed F G)

theorem prior_splice (F : Qrom.Chain.Oracle Key k) (G : Side s) :
    prior s (splice s.embed F G) = G :=
  funext fun z => splice_off s.embed F G z.1 z.2

theorem view_splice (F : Qrom.Chain.Oracle Key k) (G : Side s) (d : Digest64) :
    s.view (splice s.embed F G) d = fun i => F (.inr (((),d),i)) :=
  funext fun i => splice_on s.embed F G (.inr (((),d),i))

theorem hit_splice (test : Side s → List Key → Row k → Prop) (fs : Steps Key)
    (start : Digest64) (F : Qrom.Chain.Oracle Key k) (G : Side s) :
    Hit s test fs start (splice s.embed F G) ↔
      let p := book F fs [] start
      test G p.1 (fun i => F (.inr (((),p.2),i))) := by
  simp only [Hit,on_splice,prior_splice,view_splice]

theorem hit_bound {W : Type} [Fintype W] (test : Side s → List Key → Row k → Prop)
    (n : ℕ) (fs : W → Steps Key) (start : W → Digest64) (C : Prover Space Digest64 W)
    (Q : ℕ) {ε : ℝ} (positive : 0 ≤ ε)
    (rare : ∀ G ms, ms.length = n → FractionLE (test G ms) ε)
    (layout : ∀ w, copied Key.prev (fs w)) (size : ∀ w, (fs w).length = n) :
    probability C xor Q (fun w H => Hit s test (fs w) (start w) H) ≤ price Q (n+1) ε := by
  apply Qrom.Restriction.ambient_bound s.embed C Q _ _ (.inr (((),Digest64.zero),0))
  intro G U inst A read
  refine Qrom.Chain.selected_bound Key.prev n (test G) (fs ∘ read) (start ∘ read)
    _ A Q positive (rare G) (fun u => layout (read u)) (fun u => size (read u)) ?_
  intro u F h
  exact fun _ _ _ => (hit_splice s test (fs (read u)) (start (read u)) F G).mp h

end Cryptix.CertiAkita.LinkCoin
