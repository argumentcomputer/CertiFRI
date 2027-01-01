import CryptixProofs.CertiAkita.DirectTailSignWitness
import CryptixProofs.CertiAkita.DirectTailSignScore

/-!
# Conditions on the observed signed comparisons

Both executions must use the claims actually derived by the
prefix reader. Only the seed and outside oracle answers are visible
to the single-lane prediction. If two different problems occupy
the same key, the public evidence consists of a seed disagreement
or rows checked on the fixed setup.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F K L model)
open LinkDigest (Space blake)
open TraceLine (Hash Claim)
open SignedMask (Problem)
open DigitCheck (shape)
open Qrom (Prover probability xor)
open ExtractRegistry (World Basis Samples Trial born mass marginal born_nonneg)
open Replay (Route Before Done Explained)
open Rows (pathF pathH decodedE decodedT)
open scoped Classical
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)

def entry (w : W) (H : Hash) (h : Header) :=
  r.pick H w = some ⟨h,r.proof w⟩ ∧ Witness x.profile s (v w) (u w) H h

def select : Selection W where
  seed := atSeed r
  read := reading r v u
  eligible ω := ∃ h, entry r x s v u ω.2.2.2 ω.1 h

def solo (w : W) (H : Hash) :=
  ∃ h, entry r x s v u w H h ∧ Local s (v w) (u w) H h

theorem classify {ω : World W} {h : Header} (setup : s.size = x.profile.capacity)
    (ok : entry r x s v u ω.2.2.2 ω.1 h) :
    solo r x s v u ω.2.2.2 ω.1 ∨ (select r x s v u).Charged ω := by
  rcases ok.2.resolve setup with localHit|folded
  · exact .inl ⟨h,ok,localHit⟩
  · right
    refine ⟨⟨h,ok⟩,?_,?_⟩
    · have a : (select r x s v u).read ω = problem h (v ω.2.2.2) (u ω.2.2.2) :=
        parsed_problem r v u ok.1
      rw [a]
      exact ok.2.disagree
    · have a : (select r x s v u).read ω = problem h (v ω.2.2.2) (u ω.2.2.2) :=
        parsed_problem r v u ok.1
      have b : ((select r x s v u).key ω).2 = seedFrom ω.1 h := parsed_seed r ok.1
      rw [a,b]
      exact folded

theorem solo_win (pin : QuadSetup.Receipt x.profile.capacity s)
    {w : W} {H : Hash} (hit : solo r x s v u w H) :
    oneScore x.profile s H ((one r x s v u w).run H) := by
  obtain ⟨h,⟨read,e⟩,bad⟩ := hit
  rw [one_run_live r x s v u read e.profile]
  apply found pin
  have fixed := e.profile
  have limit := e.cap
  rw [← fixed] at pin limit ⊢
  rcases bad with f|z
  · exact solo_F _ pin limit f
  · exact solo_Z pin limit z

theorem paired_rows {a : Profile} {s v u v' u' : Array F} {h k : Header} {G H : Hash}
    (pin : QuadSetup.Receipt a.capacity s)
    (left : Witness a s v u G h) (right : Witness a s v' u' H k)
    (same : seedMessage h = seedMessage k)
    (diff : problem h v u ≠ problem k v' u') :
    ∃ o ∈ twinRows a s v u v' u', RowScore a s o := by
  have keys := seedAddress_injective (hr:=parsed_seed_room left.canonical)
    (kr:=parsed_seed_room right.canonical) (Space.label_injective (Prod.ext rfl same))
  have prior := right.prior
  rw [← keys.1] at prior
  by_cases eq : v = v'
  · subst v'
    have l := left.eqs.opening
    have t := right.eqs.opening
    rw [left.profile] at l
    rw [right.profile,← keys.2] at t
    rcases Rows.pathH_compare a s u u' h.opening pin.size left.small right.small l t with ok|bad
    · have listed : (pathH h.a u).main = (pathH h.a u').main := by
        rw [left.profile,ok]
      exact False.elim (diff (same_problem (left.profile.trans right.profile.symm) keys.1 listed))
    · exact twin_H v v pin left.cap right.cap bad
  · exact twin_digit u u' pin (ExtractRegistry.binding (by decide +kernel) left.prior prior eq)

end Cryptix.CertiAkita.Direct.Tail.Sign
