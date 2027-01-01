import CryptixProofs.CertiAkita.BookFirstFrames

/-!
# Reading each sumcheck body and grinding its challenge

The claim header is absorbed once before the loop. A successful
loop contains exactly one field frame and one matching challenge
draw per round. The last cursor follows the final draw.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)


inductive Receipt (degree bits : ℕ) : Cursor → List (Array F) → List F → Cursor → Prop
  | nil (c) : Receipt degree bits c [] [] c
  | cons {c u v t : Cursor} {body : Array F} {r : F} {bs : List (Array F)} {rs : List F} :
      FieldsTrace degree c body u →
      ScalarTrace bits u r v →
      Receipt degree bits v bs rs t →
      Receipt degree bits c (body :: bs) (r :: rs) t

def Received (n degree bits : ℕ) (claim : F) (c : Cursor) (r : Rounds) : Prop :=
  r.bodies.size = n ∧ r.challenges.size = n ∧
    Receipt degree bits (c.feed (le 16 claim.val)) r.bodies.toList r.challenges.toList r.remaining

abbrev RoundState := Cursor × Array (Array F) × Array F

def receiveStep (degree bits : ℕ) (_ : ℕ) (s : RoundState) :
    Option (ForInStep RoundState) := do
  let (body,next) ← fields? degree s.1
  let (r,next) ← scalar? bits next
  pure (.yield (next,s.2.1.push body,s.2.2.push r))

private theorem receive_range {A : Type} (n : ℕ) (s : A)
    (step : ℕ → A → Option (ForInStep A)) :
    forIn (m := Option) [0:n] s step = forIn (m := Option) (List.range' 0 n 1) s step := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have size : ([0:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  rw [size]

variable {n degree bits : ℕ}

theorem receive_loop {s t : RoundState}
    (ok : forIn (m := Option) [0:n] s (receiveStep degree bits) = some t) :
    ∃ bs rs, List.length bs = n ∧ List.length rs = n ∧
      t.2.1.toList = s.2.1.toList ++ bs ∧ t.2.2.toList = s.2.2.toList ++ rs ∧
      Receipt degree bits s.1 bs rs t.1 := by
  have all : ∀ (k j : ℕ) (a : RoundState),
      forIn (m := Option) (List.range' j k 1) a (receiveStep degree bits) = some t →
      ∃ bs rs, List.length bs = k ∧ List.length rs = k ∧
        t.2.1.toList = a.2.1.toList ++ bs ∧ t.2.2.toList = a.2.2.toList ++ rs ∧
        Receipt degree bits a.1 bs rs t.1 := by
    intro k
    induction k with
    | zero =>
      intro j a h
      rw [List.range'_zero,List.forIn_nil] at h
      obtain rfl := Option.some.inj h
      exact ⟨[],[],rfl,rfl,(List.append_nil _).symm,(List.append_nil _).symm,.nil _⟩
    | succ k ih =>
      intro j a h
      rw [List.range'_succ,List.forIn_cons] at h
      obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨body,u⟩,fields,step⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨⟨x,v⟩,draw,step⟩ := Option.bind_eq_some_iff.mp step
      have yielded := Option.some.inj step
      subst next
      obtain ⟨bs,rs,nb,nr,hb,hr,path⟩ := ih (j+1) (v,a.2.1.push body,a.2.2.push x) tail
      refine ⟨body::bs,x::rs,congrArg Nat.succ nb,congrArg Nat.succ nr,?_,?_,
        .cons (fields_trace fields) (scalar_trace draw) path⟩
      · simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using hb
      · simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using hr
  rw [receive_range] at ok
  exact all n 0 s ok

theorem receive_trace {claim : F} {c : Cursor} {r : Rounds}
    (h : receive? n degree bits claim c = some r) :
    Received n degree bits claim c r := by
  obtain ⟨t,run,finish⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj finish
  let start : RoundState := (c.feed (le 16 claim.val), Array.mkEmpty n, Array.mkEmpty n)
  obtain ⟨bs,rs,nb,nr,hb,hr,path⟩ :=
    receive_loop (n := n) (degree := degree) (bits := bits) (s := start) (t := t) run
  change t.2.1.toList = bs at hb
  change t.2.2.toList = rs at hr
  subst bs
  subst rs
  rw [Array.length_toList] at nb nr
  exact ⟨nb,nr,path⟩

end Cryptix.CertiAkita.Book
