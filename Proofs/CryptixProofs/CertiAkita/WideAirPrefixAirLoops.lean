import CryptixProofs.CertiAkita.WideAirPrefixGkr

/-!
# AIR and shift histories on the same verifier cursor

The AIR and shift loops store the challenger, cursor and claim in
different tuple orders. Both project onto the round relation used
by the GKR sumchecks. The τ sequence records every sampled field.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Ext5Air (macroRowOfArray)
open Cryptix.CertiWHIR.Blake2b512Air (shiftInOfArray)
open WideAir (Public Shape Obligations prepareWith)
open Gkr (E State Values Reads Rounds)

abbrev Tau := V7Challenger × Values
abbrev AirStep := V7Challenger × E × TwoCursor × Values
abbrev ShiftStep := V7Challenger × TwoCursor × E × Values

def tauStep (H : WhirHashOracle) (_ : Nat) (s : Tau) : Option (ForInStep Tau) := do
  let p ← sampleChallengeExt5With H s.1
  pure (.yield (p.1,s.2.push p.2))

def airStep (H : WhirHashOracle) (_ : Nat) (s : AirStep) : Option (ForInStep AirStep) := do
  let p ← recvSumcheckPolyWith H 5 s.2.1 s.2.2.1 s.1
  pure (.yield (p.2.1,p.2.2.2,p.1,s.2.2.2.push p.2.2.1))

def shiftStep (H : WhirHashOracle) (_ : Nat) (s : ShiftStep) : Option (ForInStep ShiftStep) := do
  let p ← recvSumcheckPolyWith H 2 s.2.2.1 s.2.1 s.1
  pure (.yield (p.2.1,p.1,p.2.2.2,s.2.2.2.push p.2.2.1))

inductive Draws (H : WhirHashOracle) : Nat → Tau → Tau → Prop where
  | nil (s) : Draws H 0 s s
  | cons {n : Nat} {s t : Tau} {ch : V7Challenger} {x : E} :
      sampleChallengeExt5With H s.1 = some (ch,x) →
      Draws H n (ch,s.2.push x) t → Draws H (n+1) s t

private theorem range_eq {A : Type} (n : Nat) (s : A) (step : Nat → A → Option (ForInStep A)) :
    forIn (m := Option) [0:n] s step = forIn (m := Option) (List.range' 0 n 1) s step := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have size : ([0:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  rw [size]

variable {H : WhirHashOracle} {n : Nat}

theorem tau_trace {s t : Tau} (ok : forIn (m := Option) [0:n] s (tauStep H) = some t) :
    Draws H n s t := by
  have all : ∀ (k j : Nat) (a : Tau),
      forIn (m := Option) (List.range' j k 1) a (tauStep H) = some t → Draws H k a t := by
    intro k
    induction k with
    | zero =>
      intro j a h
      rw [List.range'_zero,List.forIn_nil] at h
      obtain rfl := Option.some.inj h
      exact .nil _
    | succ k ih =>
      intro j a h
      rw [List.range'_succ,List.forIn_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨next,step,rest⟩
      unfold tauStep at step
      rcases Option.bind_eq_some_iff.mp step with ⟨⟨ch,x⟩,hit,eq⟩
      have yieldEq := Option.some.inj eq
      subst next
      exact .cons hit (ih (j+1) _ rest)
  rw [range_eq] at ok
  exact all n 0 _ ok

theorem Draws.size {s t : Tau} (path : Draws H n s t) : t.2.size = s.2.size + n := by
  induction path with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Array.size_push] at ih
    omega

def fromAir (s : AirStep) : Gkr.Round := (s.2.2.1,s.1,s.2.1,s.2.2.2)
def fromShift (s : ShiftStep) : Gkr.Round := (s.2.1,s.1,s.2.2.1,s.2.2.2)

theorem air_trace {s t : AirStep} (ok : forIn (m := Option) [0:n] s (airStep H) = some t) :
    Rounds H 5 n (fromAir s) (fromAir t) := by
  have all : ∀ (k j : Nat) (a : AirStep),
      forIn (m := Option) (List.range' j k 1) a (airStep H) = some t →
        Rounds H 5 k (fromAir a) (fromAir t) := by
    intro k
    induction k with
    | zero =>
      intro j a h
      rw [List.range'_zero,List.forIn_nil] at h
      obtain rfl := Option.some.inj h
      exact .nil _
    | succ k ih =>
      intro j a h
      rw [List.range'_succ,List.forIn_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨next,step,rest⟩
      unfold airStep at step
      rcases Option.bind_eq_some_iff.mp step with ⟨⟨c',ch',r,v⟩,hit,eq⟩
      have yieldEq := Option.some.inj eq
      subst next
      exact .cons hit (ih (j+1) (ch',v,c',a.2.2.2.push r) rest)
  rw [range_eq] at ok
  exact all n 0 _ ok

theorem shift_trace {s t : ShiftStep} (ok : forIn (m := Option) [0:n] s (shiftStep H) = some t) :
    Rounds H 2 n (fromShift s) (fromShift t) := by
  have all : ∀ (k j : Nat) (a : ShiftStep),
      forIn (m := Option) (List.range' j k 1) a (shiftStep H) = some t →
        Rounds H 2 k (fromShift a) (fromShift t) := by
    intro k
    induction k with
    | zero =>
      intro j a h
      rw [List.range'_zero,List.forIn_nil] at h
      obtain rfl := Option.some.inj h
      exact .nil _
    | succ k ih =>
      intro j a h
      rw [List.range'_succ,List.forIn_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨next,step,rest⟩
      unfold shiftStep at step
      rcases Option.bind_eq_some_iff.mp step with ⟨⟨c',ch',r,v⟩,hit,eq⟩
      have yieldEq := Option.some.inj eq
      subst next
      exact .cons hit (ih (j+1) (ch',c',v,a.2.2.2.push r) rest)
  rw [range_eq] at ok
  exact all n 0 _ ok

end Cryptix.CertiAkita.WideAirPrefix
