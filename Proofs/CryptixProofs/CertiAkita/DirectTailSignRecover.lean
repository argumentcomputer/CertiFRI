import CryptixProofs.CertiAkita.DirectTailSignSelect
import CryptixProofs.CertiAkita.DirectTailEquations
import CryptixProofs.CertiAkita.DirectTailCharge

/-!
# Applying the signed comparison to the same measured opening

The earlier endpoint failure and the third-opening checks identify
the same successful packet by determinism of the physical prefix.
If the third readout agrees with the modal value at its visible key,
the energy product either hits a marked answer or establishes all
five equation families on this very readout.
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

open Replay.Route (fromWork)
open Replay (selected done_shape)
open OracleSplit (hide)

def gap (w : W) (H : Hash) :=
  Missing r.front (r.input w) x s (v w) (r.passed w H) H

def unavailable (ω : World W) :=
  gap r x s v ω.2.2.2 ω.1 ∧ ¬r.Seen x s (fromWork u) ω

variable [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)

theorem recovered {ω : World W}
    (bad : gap r x s v ω.2.2.2 ω.1)
    (seen : r.Seen x s (fromWork u) ω)
    (agree : u ω.2.2.2 = (r.samples x s (fromWork u) A Q).mode (r.key ω))
    (clean : ¬r.hit x s (fromWork u) A Q ω.2.2.2 ω.1) :
    ∃ h, entry r x s v u ω.2.2.2 ω.1 h := by
  obtain ⟨input,c,h,p,prev,done,_,matched,opened⟩ := seen
  obtain ⟨_,c',before,_,prior,wrong⟩ := bad
  have equal : c = c' := Option.some.inj (prev.symm.trans before)
  subst c'
  obtain ⟨canon,hprev,profile,cap,_⟩ := header_exact done.2.1
  rw [← profile] at cap
  rw [input] at profile canon
  have picked := selected prev done
  have key : r.key ω = (hide Replay.region ω.1,h.next) := by
    simp only [Route.key,Route.pick,picked,Option.map_some,Option.getD_some]
  rw [key] at agree
  have reg : u ω.2.2.2 = r.book x s (fromWork u) A Q (hide Replay.region ω.1) h.next := agree
  have lanes : Tail.tape (hide Replay.region ω.1) h = Tail.tape ω.1 h := tape_hide ω.1 h
  have ok : Sum.Holds h s (Tail.tape ω.1 h) (u ω.2.2.2) := by
    by_contra fail
    apply clean
    refine ⟨⟨h,r.proof ω.2.2.2⟩,p,picked,canon,?_,?_,?_⟩
    · rw [lanes]
      exact done.2.2.2
    · rw [(done_shape done).1,← reg]
      exact opened
    · dsimp only
      rw [lanes,← reg]
      exact fail
  have energy := Sum.weak_recovery h (u ω.2.2.2)
    (matched.1.trans_le (Sum.cube_room h.a).1) matched.2.1 cap ok.2
  refine ⟨h,?_,profile,canon,?_,?_,energy.2,(Rows.system_iff ..).mp ok.1⟩
  · simp only [Route.pick,Replay.choose,prev,done.2.1,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]
  · rwa [hprev]
  · rwa [hprev]

theorem classified (setup : s.size = x.profile.capacity) (ω : World W)
    (bad : gap r x s v ω.2.2.2 ω.1) :
    unavailable r x s v u ω ∨
    (r.samples x s (fromWork u) A Q).charge ω = born A Q ω ∨
    r.hit x s (fromWork u) A Q ω.2.2.2 ω.1 ∨
    solo r x s v u ω.2.2.2 ω.1 ∨ (select r x s v u).Charged ω := by
  by_cases seen : r.Seen x s (fromWork u) ω
  · right
    by_cases same : u ω.2.2.2 = (r.samples x s (fromWork u) A Q).mode (r.key ω)
    · right
      by_cases loss : r.hit x s (fromWork u) A Q ω.2.2.2 ω.1
      · exact .inl loss
      · obtain ⟨h,e⟩ := recovered r x s v u A Q bad seen same loss
        exact .inr (classify r x s v u setup e)
    · left
      rw [Samples.charge_ne _ _ same]
      exact ite_eq_left seen
  · exact .inl ⟨bad,seen⟩

end Cryptix.CertiAkita.Direct.Tail.Sign
