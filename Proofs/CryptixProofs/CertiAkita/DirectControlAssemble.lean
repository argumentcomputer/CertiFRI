import CryptixProofs.CertiAkita.DirectControlFixedLaw

/-!
# Exact law of the complete reported word

A rejected anchor or exhausted budget returns no result. A successful
word retains the anchor work label, every chosen neighboring reply
and the original lane answers. Its probability is computed before
discarding any of the work used during the retries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)
open Extract (anchor)
open Fork.Tail (observed_anchor cache)
variable {W : Type} {a : Profile} {seed : Selector W} {P : W → Hash → Prop} {q : ℕ}
    (j : Judge a seed P q)
variable [Fintype W] (C : Strategy W)

def useTicket (v : Verdict a W) : Ticket a :=
  v.2.getD (Digest64.zero,fun _ => Digest64.zero)

def release (v : Verdict a W) (zs : Option (Replies W a)) : Option (Output W a) :=
  match v.2, zs with
  | some t, some replies => some (v.1,replies,t.2)
  | _,_ => none

def assemble (T : Law (Ticket a) (Option (Replies W a))) : Law Unit (Option (Output W a)) :=
  fun _ H f => issued j C () H fun v => T (useTicket v) H (f ∘ release v)

theorem assemble_can {n : ℕ} {T : Law (Ticket a) (Option (Replies W a))}
    (has : Can n T) : Can (C.calls+q+n) (assemble j C T) :=
  (can_issue j C).thenDo
    (has.map (fun i : Unit × Verdict a W => useTicket i.2) (fun i => release i.2))

def indicator {Y : Type} (u : Y) (v : Y) : ℝ := if v = u then 1 else 0

omit [Fintype W] in
theorem other (w t : W) (off : t ≠ w) (key : Option (Ticket a)) (zs : Replies W a)
    (d : Digest64) (H : Hash) :
    indicator (some (pack a d H w zs)) ∘ release (t,key) = fun _ => 0 := by
  funext y
  cases key <;> cases y <;> simp [indicator,release,pack,off]

omit [Fintype W] in
theorem own (w : W) (zs : Replies W a) (d : Digest64) (H : Hash) :
    indicator (some (pack a d H w zs)) ∘ release (w,some (ticket a H d)) =
      fun out => if out = some zs then 1 else 0 := by
  funext y
  cases y <;> simp [indicator,release,ticket,pack]

omit [Fintype W] in
theorem skipped (w : W) (zs : Replies W a) (d : Digest64) (H : Hash) :
    indicator (some (pack a d H w zs)) ∘ release (w,none) = fun _ => 0 := by
  funext y
  cases y <;> simp [indicator,release]

theorem assemble_exact {n : ℕ} {T : Law (Ticket a) (Option (Replies W a))}
    (has : Can n T) (R : ℕ) (rates : RunFamily C seed P R T) (H : Hash) (w : W)
    (zs : Replies W a) :
    assemble j C T () H (indicator (some (pack a (seed w H) H w zs))) =
      controllerMass C.prover C.calls a seed P R H w zs := by
  rw [assemble,issued,expect_eq,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · rw [controller_wait,Judge.out_eq]
    by_cases yes : P w H
    · rw [ite_eq_left yes,observed_anchor _ _ yes,own]
      exact congrArg (observed C.prover C.calls H w * ·) (rates H (seed w H) zs)
    · have zero : anchor C.prover C.calls P H w = 0 := by
        by_contra nz
        exact yes (Extract.anchor_ok _ _ _ _ _ nz)
      rw [ite_eq_right yes,skipped,has.constant,zero,mul_zero,zero_mul]
  · intro t _ off
    rw [other w t off,has.constant,mul_zero]

def Exact (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)
    (Z : Type) [Fintype Z] (B : Strategy Z) (out : Z → Option (Output W a)) :=
  ∀ H w zs, expect B H (indicator (some (pack a (seed w H) H w zs)) ∘ out) =
    controllerMass C.prover C.calls a seed P R H w zs

include j in
theorem compile_exact (R : ℕ) :
    ∃ (Z : Type) (_ : Fintype Z) (B : Strategy Z) (out : Z → Option (Output W a)),
      B.calls = (1+R)*(C.calls+q) ∧ Exact C seed P R Z B out := by
  obtain ⟨T,can,rates⟩ := compile_family j C R
  obtain ⟨B,law⟩ := assemble_can j C can
  refine ⟨B.mem,B.finite,B.circuit (),B.read (),?_,?_⟩
  · rw [B.calls,Nat.add_mul,Nat.one_mul]
  intro H w zs
  rw [← assemble_exact j C can R rates H w zs,← law]
  rfl

end Cryptix.CertiAkita.Direct.Control
