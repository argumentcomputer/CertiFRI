import CryptixProofs.CertiAkita.WeightedExecution

/-!
# Transport between the two executable WHIR loop conventions

The weighted verifier stores the running claim before the cursor and
challenger. The shared round extraction theorems put it after them.
Permute only the loop state. Both successful iterations and early exits
retain their original control flow.
-/

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Execution

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines

abbrev Suffix := Digest64 × Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5
abbrev WeightedState := GoldilocksExt5 × TwoCursor × V7Challenger × Suffix
abbrev OrdinaryState := TwoCursor × V7Challenger × GoldilocksExt5 × Suffix

def toOrdinary (s : WeightedState) : OrdinaryState := (s.2.1,s.2.2.1,s.1,s.2.2.2)
def toWeighted (s : OrdinaryState) : WeightedState := (s.2.2.1,s.1,s.2.1,s.2.2.2)

def reorder : ForInStep WeightedState → ForInStep OrdinaryState
  | .yield s => .yield (toOrdinary s)
  | .done s => .done (toOrdinary s)

def translated (f : ℕ → WeightedState → Option (ForInStep WeightedState))
    (j : ℕ) (s : OrdinaryState) : Option (ForInStep OrdinaryState) :=
  (f j (toWeighted s)).map reorder

theorem translate {f : ℕ → WeightedState → Option (ForInStep WeightedState)}
    {xs : List ℕ} {start stop : WeightedState}
    (run : forIn (m := Option) xs start f = some stop) :
    forIn (m := Option) xs (toOrdinary start) (translated f) = some (toOrdinary stop) := by
  induction xs generalizing start with
  | nil =>
    simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at run ⊢
    exact congrArg toOrdinary run
  | cons x xs ih =>
    rw [List.forIn_cons] at run ⊢
    obtain ⟨next,h,run⟩ := Option.bind_eq_some_iff.mp run
    have eq : translated f x (toOrdinary start) = some (reorder next) := by
      unfold translated
      rw [show toWeighted (toOrdinary start) = start from rfl,h]
      rfl
    rw [eq]
    cases next with
    | done s =>
      change some s = some stop at run
      cases run
      rfl
    | yield s => exact ih (start := s) run

theorem map_bind {α β γ : Type} (g : β → γ) (a : Option α) (f : α → Option β) :
    (a >>= f).map g = (a >>= fun x => (f x).map g) := by cases a <;> rfl

theorem map_branch {α β : Type} (g : α → β) (b : Bool) (x y : Option α) :
    (if b then x else y).map g = (if b then x.map g else y.map g) := by
  cases b <;> rfl

theorem map_return {α β : Type} (g : α → β) (x : α) : (pure x : Option α).map g = pure (g x) := rfl

theorem range_eq {n : ℕ} (h : 1 ≤ n) :
    List.range n = List.range' 0 (n-1) ++ [n-1] := by
  conv_lhs => rw [show n = (n-1)+1 by omega, List.range_succ]
  rw [List.range_eq_range']

end Cryptix.CertiAkita.BlindedHop.Weighted.Execution
