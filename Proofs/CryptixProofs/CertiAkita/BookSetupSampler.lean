import Cryptix.CertiAkita.BookSetup

/-!
# Two equivalent bounded page samplers

The large reader starts with a fresh array and stops at its size limit.
The terminal reader appends to a shared array and keeps a page-local
counter. Both skip precisely the failed candidates in enumeration order.
-/

namespace Cryptix.CertiAkita.BookSetup

open Fp128 (F)

theorem range_loop {A : Type} (n : Nat) (init : A)
    (step : Nat → A → Option (ForInStep A)) :
    forIn [:n] init step = forIn (List.range n) init step := by
  have len : ([:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  rw [Std.Legacy.Range.forIn_eq_forIn_range',List.range_eq_range',len]

private def freshStep (read : Nat → Option F) (limit i : Nat) (a : Array F) :
    Option (ForInStep (Array F)) :=
  match read i with
  | some x =>
    let a := a.push x
    if a.size == limit then pure (.done a) else pure (.yield a)
  | _ => pure (.yield a)

private def countedStep (read : Nat → Option F) (limit i : Nat) (s : Array F × Nat) :
    Option (ForInStep (Array F × Nat)) :=
  match read i with
  | some x =>
    let a := s.1.push x
    let count := s.2 + 1
    if count == limit then pure (.done (a,count)) else pure (.yield (a,count))
  | _ => pure (.yield (s.1,s.2))

private theorem push_append (a : Array F) (x : F) (xs : List F) :
    a.push x ++ xs.toArray = a ++ (x :: xs).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem sample_both (read : Nat → Option F) (limit : Nat)
    (ns : List Nat) (a out : Array F) (n : Nat) (room : a.size + n + 1 = limit) :
    let xs := (ns.filterMap read).take (n+1)
    forIn ns a (freshStep read limit) = some (a ++ xs.toArray) ∧
    forIn ns (out,a.size) (countedStep read limit) =
      some (out ++ xs.toArray,a.size + xs.length) := by
  induction ns generalizing a out n with
  | nil => simp
  | cons i ns ih =>
    dsimp only
    rw [List.forIn_cons,List.forIn_cons]
    cases hit : read i with
    | none =>
      rw [List.filterMap_cons_none hit]
      simp only [freshStep,countedStep,hit,pure_bind]
      exact ih a out n room
    | some x =>
      rw [List.filterMap_cons_some hit,List.take_succ_cons]
      cases n with
      | zero =>
        have last : a.size + 1 = limit := room
        simp [freshStep,countedStep,hit,last]
      | succ n =>
        have more : a.size + 1 ≠ limit := by omega
        have next := ih (a.push x) (out.push x) n (by rw [Array.size_push]; omega)
        simp only [freshStep,countedStep,hit,Array.size_push,beq_iff_eq,more,↓reduceIte,
          pure_bind]
        dsimp only at next
        rw [Array.size_push,push_append,push_append] at next
        rw [List.length_cons,show a.size + ((ns.filterMap read).take (n+1)).length.succ =
          a.size + 1 + ((ns.filterMap read).take (n+1)).length by omega]
        exact next

/-- The third argument is the maximum number of candidates, independent
of the number actually consumed before the loop stops. -/
def fresh (read : Nat → Option F) (limit count : Nat) : Option (Array F) :=
  forIn [:count] (Array.mkEmpty limit) (freshStep read limit)

def counted (read : Nat → Option F) (limit count : Nat) (out : Array F) :
    Option (Array F × Nat) :=
  forIn [:count] (out,0) (countedStep read limit)

theorem fresh_loop (f : Nat → Option F) (limit n : Nat) :
    fresh f limit n = forIn [:n] (Array.mkEmpty limit) (fun j out =>
      match f j with
      | some x =>
        let out := out.push x
        if out.size == limit then pure (.done out) else pure (.yield out)
      | _ => pure (.yield out)) := by
  unfold fresh
  apply congrArg (fun g : Nat → Array F → Option (ForInStep (Array F)) =>
    forIn [:n] (Array.mkEmpty limit) g)
  funext j out
  cases h : f j <;> simp [freshStep,h]

theorem counted_loop (f : Nat → Option F) (limit n : Nat) (out : Array F) :
    counted f limit n out = forIn [:n] (out,0) (fun j s =>
      match f j with
      | some x =>
        let a := s.1.push x
        let k := s.2 + 1
        if k == limit then pure (.done (a,k)) else pure (.yield (a,k))
      | _ => pure (.yield (s.1,s.2))) := by
  unfold counted
  apply congrArg (fun g : Nat → Array F × Nat → Option (ForInStep (Array F × Nat)) =>
    forIn [:n] (out,0) g)
  funext j s
  cases h : f j <;> simp [countedStep,h]

theorem sample (read : Nat → Option F) (limit count : Nat)
    (out : Array F) (positive : 0 < limit) :
    let xs := ((List.range count).filterMap read).take limit
    fresh read limit count = some xs.toArray ∧
      counted read limit count out = some (out ++ xs.toArray,xs.length) := by
  cases limit with
  | zero => omega
  | succ n =>
    have h := sample_both read (n+1) (List.range count) #[] out n (by simp)
    rw [fresh,counted,range_loop,range_loop]
    simpa using h

end Cryptix.CertiAkita.BookSetup
