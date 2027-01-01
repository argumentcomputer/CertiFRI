import CryptixProofs.CertiAkita.DirectTailQrom
import CryptixProofs.CertiAkita.DirectPairRun

/-!
# Reversible routing for the packed-tail product domain

The selector tests exactly the sixteen personalization bytes. Each
fixed byte occupies one presence bit and eight data bits. A forward
and reverse traversal of the 144 controls, two seed flips and one
output XOR cost 291 ticks. Each routed oracle call uses this clean
XOR twice. The scratch register is initialized once for the run.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open Product.Physical.Pair
open LinkDigest (Space)
open ExtractMeter (encode Strategy)

def router : Product.Physical.Pair.Selector region where
  flag z := decide (z.personal = tag)
  correct _ := decide_eq_true_iff
  ticks := 291
  scratch := 145

def router_program : Mask.Program 145 :=
  [⟨144,by decide,Pattern.personal tag⟩]

theorem router_match (z : Space) : Mask.Program.bit (encode z) router_program = true ↔ region z := by
  simp only [router_program,Mask.Program.bit,Bool.xor_false]
  exact (Pattern.match_iff _ _).trans (Pattern.personal_hit (show tag.size = 16 by rfl) z)

theorem router_agree (z : Space) :
    Mask.Program.bit (encode z) router_program = router.flag z :=
  Bool.eq_iff_iff.mpr ((router_match z).trans (router.correct z).symm)

theorem router_steps : Mask.Program.ticks router_program = 291 := by
  simp only [Mask.Program.ticks,router_program,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Mask.Stage.ticks_eq]
  rfl

def router_impl : router.Implementation where
  program := router_program
  exact_ticks := router_steps
  clean z b := by
    have eq := Mask.Program.clean router_program (encode z) b
    rw [router_agree] at eq
    exact eq

theorem router_models : router.Models := ⟨router_impl⟩

theorem router_ticks : router.ticks = 291 := rfl

theorem router_scratch : router.scratch = 145 := rfl

theorem router_cost {W : Type} [Fintype W] (C : Strategy W) :
    (pairCost router C).calls = 2*C.calls ∧
    (pairCost router C).time = 2*(portWidth W + C.tape.length + Meter.bits W) +
      145 + C.calls*582 ∧
    (pairCost router C).width = portWidth W + 145 + Meter.bits W :=
  ⟨pairCost_calls router C,pairCost_time router C,pairCost_width router C⟩

end Cryptix.CertiAkita.Direct.Tail.Replay
