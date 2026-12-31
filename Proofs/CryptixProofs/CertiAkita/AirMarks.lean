import CryptixProofs.CertiAkita.AirReplay
import CryptixProofs.CertiAkita.AirWeights
import CryptixProofs.CertiAkita.AirDegree
import CryptixProofs.CertiAkita.AirSum
import CryptixProofs.CertiAkita.OuterV2Security

/-!
# Marked answers for the reduction to a single opening

All marks are determined by a fixed reference trace and statement
together with the current request. Tree, coordinate, mixing, sum-check
and column draws share the same reversible oracle operation.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

set_option exponentiation.threshold 512

variable {n : ℕ}

def tree (n : ℕ) (ctx : Context) (t : Trace) :=
  V2.leaves ctx (groups n t)

def realLeaf (ctx : Context) (t : Trace) (h : Head n) :=
  evaluate h.state.point (tree n ctx t)

def atColumn (xs : List Ext) : Values := fun i => xs[i]?.getD 0

def batchMark (p : List Ext) (t : Trace) (xs : List Ext) (d : Digest64) : Prop :=
  (∃ j < 32, atColumn xs j ≠ row p t j) ∧
    ∃ r, OuterRound.draw? d = some r ∧
      eval (powers 5 r) (atColumn xs) = eval (powers 5 r) (row p t)

def mark (ctx : Context) (t : Trace) : Key n → Digest64 → Prop
  | .tree k => V2.mark (fun _ => tree n ctx t) k
  | .draw h _ past _ _ =>
    if past.length = n then mixed n t past (realLeaf ctx t h) h.state.node
    else lost n t past
  | .sc h ys _ lam k => k.mark (fun _ => summand ctx h ys lam t)
  | .batch _ _ point _ targets _ _ => batchMark point t targets

theorem mark_rate (ctx : Context) (t : Trace) (k : Key n) :
    FractionLE (mark ctx t k) (31 / 2^268) := by
  have rate : (5:ℝ) / 2^268 ≤ 31 / 2^268 := by gcongr; norm_num
  cases k with
  | tree k => exact (V2.mark_rate _ k).mono_right rate
  | draw h link past bound nonce =>
    rw [mark]
    split
    · next len => exact mixed_rate _ _ _ len _ _
    · exact lost_rate _ _ _ (by omega)
  | sc h ys len lam k =>
    exact (OuterRound.Key.mark_rate (fun _ => summand ctx h ys lam t)
      (fun _ => lowDegree ctx h ys lam t) k).mono_right rate
  | batch h link point len targets width nonce =>
    by_cases bad : ∃ j < 32, atColumn targets j ≠ row point t j
    · exact (powers_rate _ _ bad).mono_left fun _ h => h.2
    · exact (FractionLE.false.mono_left (fun _ h => bad h.1)).mono_right (by positivity)

/-- Only queries reached on this actual execution need be clean. -/
def Clean {α : Type} (ctx : Context) (t : Trace) (H : Oracle n) (c : Program n α) : Prop :=
  ∀ k d, (k,d) ∈ OracleReplay.trace H c → ¬mark ctx t k d

namespace Clean

variable {ctx : Context} {t : Trace} {H : Oracle n} {α β : Type}

theorem next {a : Steps n α} {f : α → Steps n β} {out : β}
    (clean : Clean ctx t H (Program.next a f))
    (run : (Program.next a f).run H = some out) :
    ∃ v, a.run H = some v ∧ Clean ctx t H a ∧ Clean ctx t H (f v) ∧
      (f v).run H = some out := by
  rw [Program.next_run] at run
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp run
  unfold Clean at *
  rw [Program.next, OracleReplay.trace_bind, hv] at clean
  exact ⟨v,hv,fun k d m => clean k d (List.mem_append_left _ m),
    fun k d m => clean k d (List.mem_append_right _ m),hr⟩

theorem draw {h : Head n} {p : Packet} {c : Cursor} {d : Digest64} {r : Ext}
    (clean : Clean ctx t H (Program.draw h p c))
    (run : (Program.draw h p c).run H = some (d,r)) :
    OuterRound.draw? d = some r ∧
      (c.past.length = n → ¬mixed n t c.past (realLeaf ctx t h) h.state.node d) ∧
      (c.past.length ≠ n → ¬lost n t c.past d) := by
  unfold Program.draw at clean run
  split at run
  · next bound =>
    rw [dite_eq_left bound] at clean
    cases hn : V2.nonce? p.nonces (4*c.past.length) with
    | none => rw [hn] at run; contradiction
    | some nonce =>
      rw [hn] at clean run
      let k := Key.draw h c.link c.past bound nonce
      have no := clean k (H k) List.mem_cons_self
      change ((OuterRound.draw? (H k)).bind fun x => some (H k,x)) = some (d,r) at run
      obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp run
      cases e
      unfold k at no
      rw [mark] at no
      exact ⟨hx,fun he => by rwa [ite_eq_left he] at no,
        fun he => by rwa [ite_eq_right he] at no⟩
  · contradiction

/-- If every residual is zero at the selected test point, a clean
sampling path implies every gate was zero on the original Boolean rows. -/
theorem weights {h : Head n} {p : Packet} {k : ℕ} {c out : Cursor}
    (len : c.past.length + k = n)
    (clean : Clean ctx t H (Program.weights h p k c))
    (run : (Program.weights h p k c).run H = some out)
    (dead : ¬Live n t out.past) : ¬Live n t c.past := by
  induction k generalizing c with
  | zero =>
    change some c = some out at run
    cases run
    exact dead
  | succ k ih =>
    rw [Program.weights] at clean run
    obtain ⟨⟨d,r⟩,hd,first,rest,hr⟩ := clean.next run
    obtain ⟨drawn,_,no⟩ := first.draw hd
    have ok := ih (by simp only [List.length_append, List.length_singleton]; omega) rest hr
    exact fun live => no (by omega) ⟨live,r,drawn,ok⟩

end Clean

end Cryptix.CertiAkita.OuterAir
