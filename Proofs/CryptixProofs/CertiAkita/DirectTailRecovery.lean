import CryptixProofs.CertiAkita.DirectTailReadout

/-!
# Recovering the simultaneous matrix and integer claims

The measured reader can fail to explain an endpoint. If it does
explain it, the only additional costs here are disagreement on
a visible key and the bounded physical product event. The proof
does not grant the verifier access to a recovered vector.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)
open Product.Physical (failed failure)
open ExtractRegistry (Basis World Samples mass marginal born born_nonneg disturbance)
namespace Route

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : Basis W → Array F) (A : Prover Space Digest64 W) (Q : ℕ)

def gap (w : W) (H : Hash) :=
  failure r.front x r.input r.passed w H ∧ ¬failure r.front x r.input r.backed w H

def unavailable (ω : World W) :=
  r.gap x ω.2.2.2 ω.1 ∧ ¬r.Seen x s read ω

def hit (w : W) (H : Hash) :=
  let G := hide region H
  Loss x.profile s (tape G) (r.book x s read A Q G) (r.pick G w) H

theorem hit_bound : probability A xor Q (r.hit x s read A Q) ≤ price Q :=
  joint x.profile s tape (r.book x s read A Q) r.pick A Q

theorem aligned {ω : World W} (seen : r.Seen x s read ω)
    (same : read ω.2 = (r.samples x s read A Q).mode (r.key ω))
    (gap : r.gap x ω.2.2.2 ω.1) : r.hit x s read A Q ω.2.2.2 ω.1 := by
  obtain ⟨input,c,h,p,prev,ok,k,matched,opened⟩ := seen
  obtain ⟨canon,_,prof,cap,_⟩ := header_exact ok.2.1
  rw [← prof] at cap
  rw [input] at canon
  have chosen := selected prev ok
  have keyEq : r.key ω = (hide region ω.1,h.next) := by
    simp only [key,pick,chosen,Option.map_some,Option.getD_some]
  rw [keyEq] at same
  have reg : read ω.2 = r.book x s read A Q (hide region ω.1) h.next := same
  have lanes : tape (hide region ω.1) h = tape ω.1 h := tape_hide ω.1 h
  refine ⟨⟨h,r.proof ω.2.2.2⟩,p,chosen,canon,?_,?_,?_⟩
  · rw [lanes]
    exact ok.2.2.2
  · rw [(done_shape ok).1,← reg]
    exact opened
  · dsimp only
    rw [lanes,← reg]
    intro holds
    have energy := Sum.weak_recovery h (read ω.2)
      (matched.1.trans_le (Sum.cube_room h.a).1) matched.2.1 cap holds.2
    obtain ⟨rec,ran,rfl⟩ := Sequential.ran_iff.mp prev
    exact gap.2 ⟨input,⟨rec,ran,h,s,p,read ω.2,ok,k,matched,opened,holds.1,energy⟩,gap.1.2.2⟩

def residual := mass A Q (r.unavailable x s read) + (r.samples x s read A Q).pairLoss

theorem charge :
    probability A xor Q (fun w H => r.gap x w H ∧ ¬r.hit x s read A Q w H) ≤
      r.residual x s read A Q := by
  unfold residual
  refine le_trans ?_ (add_le_add le_rfl (r.samples x s read A Q).loss_le)
  rw [marginal,mass,mass,Samples.loss,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have pos := born_nonneg A Q ω
  have cost := (r.samples x s read A Q).charge_nonneg ω
  by_cases event : r.gap x ω.2.2.2 ω.1 ∧ ¬r.hit x s read A Q ω.2.2.2 ω.1
  · rw [ite_eq_left event]
    by_cases ok : r.Seen x s read ω
    · have diff : read ω.2 ≠ (r.samples x s read A Q).mode (r.key ω) :=
        fun same => event.2 (r.aligned x s read A Q ok same event.1)
      have eq : (r.samples x s read A Q).charge ω = born A Q ω := by
        rw [Samples.charge_ne _ _ diff]
        exact ite_eq_left ok
      rw [eq]
      split <;> exact le_add_of_nonneg_left (by first | exact pos | exact le_rfl)
    · rw [ite_eq_left (show r.unavailable x s read ω from ⟨event.1,ok⟩)]
      exact le_add_of_nonneg_right cost
  · rw [ite_eq_right event]
    split <;> exact add_nonneg (by first | exact pos | exact le_rfl) cost

theorem measured :
    probability A xor Q (failure r.front x r.input r.passed) ≤
      probability A xor Q (failure r.front x r.input r.backed) +
      (r.residual x s read A Q + price Q) := by
  apply le_trans (Qrom.probability_split A xor Q _ _ (r.gap x) (fun w H yes => by
    by_cases good : failure r.front x r.input r.backed w H
    · exact .inl good
    · exact .inr ⟨yes,good⟩))
  apply add_le_add le_rfl
  exact (Qrom.probability_split A xor Q _ _ _ (fun w H ok => by
    by_cases bad : r.hit x s read A Q w H
    · exact .inr bad
    · exact .inl ⟨ok,bad⟩)).trans
      (add_le_add (r.charge x s read A Q) (r.hit_bound x s read A Q))

end Route

end Cryptix.CertiAkita.Direct.Tail.Replay
