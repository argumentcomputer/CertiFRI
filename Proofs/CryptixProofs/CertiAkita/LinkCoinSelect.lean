import CryptixProofs.CertiAkita.LinkCoinBound

/-!
# The seed and the bound post-report row

The first stream sees the selected seed input. The second stream
sees the binding input followed by the seed input in reverse path
order, and may inspect the entire complementary oracle. At both
lengths the measured output selects the public instance.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open LinkDigest (Key Seed Space place)
open LinkPath (Hash Input)
open Qrom (Prover probability xor)
open Qrom.Chain (Row copied price)
open scoped Classical

def d0 (H : Hash) (p : Input) := LinkPath.seedHash p (H ∘ place)

def d1 (H : Hash) (p : Input) := LinkPath.state p (H ∘ place) 0

def boundKey (H : Hash) (p : Input) : LinkDigest.Bind := ⟨d0 H p,p.reports,p.size⟩

variable {k : ℕ} {W : Type} [Fintype W]

private def firstTest (test : Seed → Row k → Prop) : List Key → Row k → Prop
  | [.start a] => test a
  | _ => fun _ => False

private def secondTest (s : Stream k) (test : Side s → Seed → LinkDigest.Bind → Row k → Prop)
    (G : Side s) : List Key → Row k → Prop
  | [.bind b,.start a] => test G a b
  | _ => fun _ => False

private theorem first_layout (p : Input) : copied Key.prev [LinkPath.beginKey p] := by
  intro f mem d
  obtain rfl := List.mem_singleton.mp mem
  rfl

theorem first_bound (s : Stream k) (test : Seed → Row k → Prop) (pick : W → Input)
    (C : Prover Space Digest64 W) (Q : ℕ) {ε : ℝ}
    (pos : 0 ≤ ε) (rare : ∀ a, FractionLE (test a) ε) :
    probability C xor Q (fun w H => test (pick w).seed (s.view H (d0 H (pick w)))) ≤
      price Q 2 ε := by
  have rate (ms : List Key) : FractionLE (firstTest test ms) ε := by
    unfold firstTest
    split
    · exact rare _
    · exact FractionLE.false.mono_right pos
  exact hit_bound s (fun _ => firstTest test) 1
    (fun w => [LinkPath.beginKey (pick w)]) (fun w => (pick w).seed.root) C Q
    pos (fun _ ms _ => rate ms) (fun w => first_layout (pick w)) (fun _ => rfl)

theorem second_bound (s : Stream k) (test : Side s → Seed → LinkDigest.Bind → Row k → Prop)
    (pick : W → Input) (C : Prover Space Digest64 W) (Q : ℕ) {ε : ℝ}
    (pos : 0 ≤ ε) (rare : ∀ G a b, FractionLE (test G a b) ε) :
    probability C xor Q (fun w H =>
      test (prior s H) (pick w).seed (boundKey H (pick w)) (s.view H (d1 H (pick w)))) ≤
      price Q 3 ε := by
  have rate (G : Side s) (ms : List Key) : FractionLE (secondTest s test G ms) ε := by
    unfold secondTest
    split
    · exact rare G _ _
    · exact FractionLE.false.mono_right pos
  exact hit_bound s (secondTest s test) 2
    (fun w => LinkPath.steps (pick w) 0) (fun w => (pick w).seed.root) C Q
    pos (fun G ms _ => rate G ms) (fun w => LinkPath.layout (pick w) 0)
    (fun w => LinkPath.steps_size (pick w) 0)

end Cryptix.CertiAkita.LinkCoin
