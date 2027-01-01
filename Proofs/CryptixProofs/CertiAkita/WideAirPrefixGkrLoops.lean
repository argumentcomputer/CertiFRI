import CryptixProofs.CertiAkita.WideAirPrefix

/-!
# Cursor and challenger history within a transparent GKR layer

The two loop bodies have no early successful exit. An accepted
execution therefore yields exactly one sumcheck message per bit
and one canonical field read per child coordinate.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Ext5Air (gate4Ary foldQuad)

namespace Gkr

abbrev E := GoldilocksExt5
abbrev Values := Array E
abbrev State := TwoCursor × V7Challenger × Values × E × E
abbrev Round := TwoCursor × V7Challenger × E × Values
abbrev Block := TwoCursor × Values

def readOne (_ : Nat) (s : Block) : Option (ForInStep Block) := do
  let p ← s.1.readFrontExt5
  pure (.yield (p.1,s.2.push p.2))

def read (n : Nat) (c : TwoCursor) :=
  forIn (m := Option) [0:n] (c,Array.mkEmpty n) readOne

def advance (H : WhirHashOracle) (deg : Nat) (_ : Nat) (s : Round) :
    Option (ForInStep Round) := do
  let p ← recvSumcheckPolyWith H deg s.2.2.1 s.1 s.2.1
  pure (.yield (p.1,p.2.1,p.2.2.2,s.2.2.2.push p.2.2.1))

def start (sp : GkrLayerSpec) (s : State) (ch : V7Challenger) (lam : E) : Round :=
  (s.1,ch,s.2.2.2.1.add (lam.mul s.2.2.2.2),Array.mkEmpty sp.bitDepth)

def sumcheck (H : WhirHashOracle) (sp : GkrLayerSpec) (s : State) (ch : V7Challenger)
    (lam : E) :=
  forIn (m := Option) [0:sp.bitDepth] (start sp s ch lam) (advance H sp.deg)

inductive Reads : Nat → Block → Block → Prop where
  | nil (s) : Reads 0 s s
  | cons {n : Nat} {s t : Block} {c : TwoCursor} {x : E} :
      s.1.readFrontExt5 = some (c,x) →
      Reads n (c,s.2.push x) t → Reads (n+1) s t

inductive Rounds (H : WhirHashOracle) (deg : Nat) : Nat → Round → Round → Prop where
  | nil (s) : Rounds H deg 0 s s
  | cons {n : Nat} {s t : Round} {c : TwoCursor} {ch : V7Challenger} {r claim : E} :
      recvSumcheckPolyWith H deg s.2.2.1 s.1 s.2.1 = some (c,ch,r,claim) →
      Rounds H deg n (c,ch,claim,s.2.2.2.push r) t → Rounds H deg (n+1) s t

private theorem range {A : Type} (n : Nat) (s : A) (step : Nat → A → Option (ForInStep A)) :
    forIn (m := Option) [0:n] s step = forIn (m := Option) (List.range' 0 n 1) s step := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have size : ([0:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  rw [size]

theorem read_trace {n : Nat} {c : TwoCursor} {out : Block} (ok : read n c = some out) :
    Reads n (c,Array.mkEmpty n) out := by
  have all : ∀ (k j : Nat) (s : Block),
      forIn (m := Option) (List.range' j k 1) s readOne = some out → Reads k s out := by
    intro k
    induction k with
    | zero =>
      intro j s h
      rw [List.range'_zero,List.forIn_nil] at h
      obtain rfl := Option.some.inj h
      exact .nil _
    | succ k ih =>
      intro j s h
      rw [List.range'_succ,List.forIn_cons] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨next,step,rest⟩
      unfold readOne at step
      rcases Option.bind_eq_some_iff.mp step with ⟨⟨c',x⟩,hit,eq⟩
      have yieldEq := Option.some.inj eq
      subst next
      exact .cons hit (ih (j+1) _ rest)
  rw [read,range] at ok
  exact all n 0 _ ok

theorem sumcheck_trace {H : WhirHashOracle} {sp : GkrLayerSpec} {s : State}
    {ch : V7Challenger} {lam : E} {out : Round} (ok : sumcheck H sp s ch lam = some out) :
    Rounds H sp.deg sp.bitDepth (start sp s ch lam) out := by
  have all : ∀ (k j : Nat) (a : Round),
      forIn (m := Option) (List.range' j k 1) a (advance H sp.deg) = some out →
        Rounds H sp.deg k a out := by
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
      unfold advance at step
      rcases Option.bind_eq_some_iff.mp step with ⟨⟨c',ch',r,v⟩,hit,eq⟩
      have yieldEq := Option.some.inj eq
      subst next
      exact .cons hit (ih (j+1) _ rest)
  rw [sumcheck,range] at ok
  exact all sp.bitDepth 0 _ ok

theorem Reads.size {n : Nat} {s t : Block} (path : Reads n s t) : t.2.size = s.2.size + n := by
  induction path with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Array.size_push] at ih
    omega

theorem Rounds.size {H : WhirHashOracle} {deg n : Nat} {s t : Round}
    (path : Rounds H deg n s t) : t.2.2.2.size = s.2.2.2.size + n := by
  induction path with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Array.size_push] at ih
    omega

end Gkr
end Cryptix.CertiAkita.WideAirPrefix
