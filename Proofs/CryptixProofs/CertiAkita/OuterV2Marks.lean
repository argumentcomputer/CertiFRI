import CryptixProofs.CertiAkita.OuterV2Replay
import CryptixProofs.CertiAkita.OuterCoins
import CryptixProofs.CertiAkita.OuterReference
import CryptixProofs.CertiAkita.OuterSecurity

/-!
# A single marked-answer predicate for the entire GKR tree

The reference table is fixed for each public anchor before the oracle
is sampled. The layer index selects the appropriate table. A false node
can agree after mixing, a sum-check can agree after an update, or a
wrong child tuple can fold to correct evaluations. All have the same
per-key upper bound in the full 512-bit answer space.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace trace_bind)

set_option exponentiation.threshold 512

abbrev Tables := Digest64 → ℕ → Node

/-- Reduce away the four-way layers below a given child table. -/
def below (f : ℕ → Node) : ℕ → ℕ → Node
  | 0 => f
  | k+1 => parent .four (below f k)

def Layer.rows (l : Layer) (t : Tables) := below (t l.anchor) l.remain

def Layer.sums (l : Layer) (t : Tables) (lam : Ext) : OuterRound.Tables :=
  fun _ => summand l.fan l.point lam (l.rows t)

/-- First fold. For a four-way gate the two resulting pairs must
coincide simultaneously to repair a false tuple at this step. -/
def lowMark : Children → Children → Digest64 → Prop
  | .two a b, .two a' b' => pairMark a b a' b'
  | .four a b c d, .four a' b' c' d' => quadMark a b c d a' b' c' d'
  | _, _ => fun _ => False

def highMark (lo : Digest64) : Children → Children → Digest64 → Prop
  | .four a b c d, .four a' b' c' d' =>
    let x := (OuterRound.draw? lo).getD 0
    pairMark (foldPair x a b) (foldPair x c d) (foldPair x a' b') (foldPair x c' d')
  | _, _ => fun _ => False

def mark (t : Tables) : Key → Digest64 → Prop
  | .mc l _ v _ => mixMark v (evaluate l.point (parent l.fan (l.rows t)))
  | .sc l lam k => k.mark (l.sums t lam)
  | .lo l _ _ c _ => lowMark c (atChildren c.fan l.point (l.rows t))
  | .hi l lo c _ => highMark lo c (atChildren c.fan l.point (l.rows t))

theorem mark_rate (t : Tables) (k : Key) : FractionLE (mark t k) (5 / 2^268) := by
  cases k with
  | mc => exact mixMark_rate _ _
  | sc l lam k =>
    apply OuterRound.Key.mark_rate
    intro _
    have h := lowDegree l.fan l.point lam (l.rows t)
    rw [l.size] at h
    exact h
  | lo l link v c nonce =>
    cases c with
    | two => exact pairMark_rate _ _ _ _
    | four => exact quadMark_rate _ _ _ _ _ _ _ _
  | hi l lo c nonce =>
    cases c with
    | two => exact FractionLE.false.mono_right (by positivity)
    | four => exact pairMark_rate _ _ _ _

/-- No marked answer on the actual verifier trace, repetitions included. -/
def Clean {α : Type} (t : Tables) (H : Oracle) (c : Program α) : Prop :=
  ∀ k d, (k,d) ∈ trace H c → ¬mark t k d

namespace Clean

variable {t : Tables} {H : Oracle} {α : Type}

theorem first {k : Key} {f : Digest64 → Program α}
    (h : Clean t H (OracleComp.queryBind k f)) :
    ¬mark t k (H k) ∧ Clean t H (f (H k)) := by
  unfold Clean at *
  rw [trace] at h
  exact ⟨h _ _ List.mem_cons_self, fun x y e => h x y (List.mem_cons_of_mem _ e)⟩

theorem next {a : Program (Option α)} {f : α → Steps} {out : State}
    (h : Clean t H (Program.next a f)) (run : (Program.next a f).run H = some out) :
    ∃ v, a.run H = some v ∧ Clean t H a ∧ Clean t H (f v) ∧ (f v).run H = some out := by
  rw [Program.next_run] at run
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp run
  unfold Clean at *
  rw [Program.next, trace_bind, hv] at h
  exact ⟨v,hv,fun k d m => h k d (List.mem_append_left _ m),
    fun k d m => h k d (List.mem_append_right _ m),hr⟩

/-- Transport the sum-check argument through the injection of its
requests into the single oracle. The challenge at every step is the
one that the full verifier actually consumed. -/
theorem chain {l : Layer} {lam : Ext} {c : OuterRound.Claim} {out : OuterRound.Result}
    (h : Clean t H (Program.lift (.sc l lam) (c.program l.fan.stage l.n)))
    (run : (Program.lift (.sc l lam) (c.program l.fan.stage l.n)).run H = some out)
    (good : out.value = summand l.fan l.point lam (l.rows t) out.point) :
    c.initial = mix lam (evaluate l.point (parent l.fan (l.rows t))) := by
  rw [Program.lift_run, OuterRound.Claim.program_run] at run
  have sum := summand_sum l.fan l.point lam (l.rows t)
  rw [l.size] at sum
  rw [← sum]
  by_contra wrong
  obtain ⟨k,d,mem,m⟩ := c.miss_mark (l.sums t lam) _
    ⟨wrong,out,run,good⟩
  apply h (.sc l lam k) d _ m
  rw [Program.lift_trace]
  exact List.mem_map.mpr ⟨(k,d),mem,rfl⟩

end Clean

end Cryptix.CertiAkita.OuterGkr.V2
