import CryptixProofs.CertiAkita.V7ChainTerminal

/-!
# Tests fixed by a recorded history

The field tested at the end of the chain is read from the target
stream. Earlier challenges are recovered from their own frozen
squeeze counters and the recorded chaining states. Each test receives
one parsed history, and only a successful last draw can satisfy it.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PrefixChain

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom
open PinDraw (World Pre Valid)
open Qrom.Chain (Address Row)
open Physical (Key)

open Cryptix.CertiFRI.Oracle (FractionLE Balanced)

variable {U : Type}

def marked (P : U → Fp5Model → Prop) (input : Option U) (v : Row 40) :=
  ∃ a z, input = some a ∧ field v = some z ∧ P a z

theorem rate (P : U → Fp5Model → Prop) (input : Option U) {ε : ℝ}
    (positive : 0 ≤ ε) (small : ∀ a, FractionLE (P a) ε) :
    FractionLE (marked P input) ε := by
  cases input with
  | none =>
    refine (FractionLE.false.mono_right positive).mono_left ?_
    rintro v ⟨a,z,h,_⟩
    contradiction
  | some a =>
    have h : FractionLE (fun v : Row 40 => ∃ z, field v = some z ∧ P a z) ε :=
      (OpeningDraw.rate41 (small a)).comap (Balanced.of_equiv Qrom.ResponseEquiv.digest).postcomp
    refine h.mono_left ?_
    rintro v ⟨b,z,eq,draw,bad⟩
    cases eq
    exact ⟨z,draw,bad⟩

variable (sys : System5) (extra : ℕ) (vk : Digest64) (outside : Table)

def parse₂ (G : Side sys extra 2) : List (Parent sys extra) → Option Context
  | [two,one] => parse sys extra vk outside 2 G one two
  | _ => none

def parse₃ (G : Side sys extra 3) : List (Parent sys extra) → Option (Context × Fp5Model)
  | [three,two,one] => do
    let c ← parse sys extra vk outside 3 G one two
    let beta ← prior sys extra outside 3 G 2 (prev sys extra three)
    return (c,beta)
  | _ => none

variable (b : BatchBounds) (F : Active sys extra) (a : Sponge.Attempt)
  (fixed : FixedKey.check (Profile.capped sys) b = true)
include fixed

theorem second_hit (G : Side sys extra 2) (P : Context → Fp5Model → Prop)
    (ok : Ready sys extra b vk outside a (world sys extra 2 G F))
    (bad : P (data sys extra vk outside a (world sys extra 2 G F))
      (beta sys extra vk outside a (world sys extra 2 G F))) :
    let t := Chain.book F (steps₂ sys extra vk a) [] (G (seed sys extra 2))
    marked P (parse₂ sys extra vk outside G t.1) (fun i => F (.inr (((),t.2),i))) := by
  intro t
  exact ⟨_,_,ok.parse (by decide) fixed,ok.beta_read,bad⟩

theorem third_hit (G : Side sys extra 3) (P : Context × Fp5Model → Fp5Model → Prop)
    (ok : Ready sys extra b vk outside a (world sys extra 3 G F))
    (bad : P (data sys extra vk outside a (world sys extra 3 G F),
      beta sys extra vk outside a (world sys extra 3 G F))
      (gamma sys extra vk outside a (world sys extra 3 G F))) :
    let t := Chain.book F (steps₃ sys extra vk outside a G) [] (G (seed sys extra 3))
    marked P (parse₃ sys extra vk outside G t.1) (fun i => F (.inr (((),t.2),i))) := by
  intro t
  refine ⟨_,_,?_,ok.gamma_read,bad⟩
  change parse₃ sys extra vk outside G [x₃ sys extra vk outside a 3 G F,
    x₂ sys extra vk a 3 G F,x₁ sys extra vk a 3 G] = _
  rw [parse₃,ok.parse (by decide) fixed,ok.prior_beta (by decide)]
  rfl

end Cryptix.CertiAkita.V7.PrefixChain
