import CryptixProofs.CertiAkita.V7TailSampled

/-!
# A terminal stream priced by its recorded history

The test is decoded from the recorded absorb inputs and the frozen
complement alone. A guard rejects any proposed test whose uniform
fraction is too high. Reached terminal tests pass this guard by the
fixed-context counting theorem. The last 17 blocks available in the
41-counter domain are ignored here.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open PcsStep (Run Frame)
open DrawPins (Rows Shard)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open Chain (Row)
open WireHash (Right Reply Table)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript)
open PrefixPrice (physical rows Interpret)

def take (v : Row 40) : Row 23 := v ∘ Fin.castLE (by decide : 23+1 ≤ 40+1)

def checked (test : Row 23 → Prop) (v : Row 40) :=
  FractionLE test allowance ∧ test (take v)

theorem small (test : Row 23 → Prop) : FractionLE (checked test) allowance := by
  by_cases h : FractionLE test allowance
  · exact (h.comap (Balanced.precomp_injective
      (Fin.castLE_injective (by decide : 23+1 ≤ 40+1)))).mono_left fun _ hit => hit.2
  · exact (FractionLE.false.mono_right (show 0 ≤ allowance by unfold allowance; positivity)).mono_left
      fun _ hit => h hit.1

variable (sys : System5) (extra : ℕ) (r : UInt64) (n : ℕ) (W : Type)

structure History where
  steps : Side sys extra r → W → Chain.Steps (Parent sys extra)
  decode : Side sys extra r → List (Parent sys extra) → Row 23 → Prop
  copied : ∀ G w, Chain.copied (prev sys extra) (steps G w)
  size : ∀ G w, (steps G w).length = n

variable {sys extra r n W} (D : History sys extra r n W)

def History.log (G : Side sys extra r) (F : Active sys extra) (w : W) :=
  Chain.book F (D.steps G w) [] (G (seed sys extra r))

def History.mark (G : Side sys extra r) (F : Active sys extra) (w : W) :=
  let p := D.log G F w
  checked (D.decode G p.1) (fun i => F (.inr (((),p.2),i)))

attribute [local irreducible] Qrom.probability Chain.price Chain.book

theorem History.estimate [Fintype W] (P : W → PinDraw.World sys extra → Prop)
    (record : ∀ G F w, P w (world sys extra r G F) → D.mark G F w)
    (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q P ≤ Chain.price Q (n+1) allowance := by
  let x : Keys sys extra := .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned (embed sys extra r) A Qrom.xor Q _ _ x (seed ..) ?_
  intro G U _ read M
  let test := fun ms => checked (D.decode G ms)
  refine le_trans ?_ (Chain.estimate (prev sys extra) n test (D.steps G ∘ read)
    (G (seed sys extra r)) M Q (by unfold allowance; positivity)
    (fun _ _ => small _) (fun _ => D.copied _ _) (fun _ => D.size _ _))
  exact OuterAir.Paired.Public.mono M Qrom.xor Q fun u F => record G F (read u)

theorem counter (outside : Table) (G : Side sys extra r) (F : Active sys extra)
    (d : Reply) :
    Words.row (transcript sys extra r outside G F) r (toP3Digest d) =
      take (fun i => F (.inr (((),d),i))) := by
  funext j
  have a := PrefixChain.on_image sys extra r outside G F (.inr (((),d),Fin.castLE
    (by decide : 23+1 ≤ 40+1) j))
  exact (congrArg ofP3Digest a).trans (ofP3Digest_toP3Digest _)

end Cryptix.CertiAkita.V7.Tail
