import CryptixProofs.CertiAkita.BookSumRound

/-!
# Exact acceptance of compact Akita sumcheck histories

The relation below does not call the round decoder. Each full
polynomial must have the correct degree and transmitted projection,
satisfy the endpoint equation and evaluate to the successor claim.
The inductive history consumes every supplied vector exactly once.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)

/-- Projection of a polynomial onto the d transmitted coefficients. -/
inductive Encoding : Option F → List F → List F → Prop where
  | plain (a b : F) (xs : List F) : Encoding none (a :: xs) (a :: b :: xs)
  | inner (t a b : F) (xs : List F) : Encoding (some t) (b :: xs) (a :: b :: xs)

theorem Encoding.length {t : Option F} {body cs : List F} (h : Encoding t body cs) :
    cs.length = body.length + 1 := by cases h <;> rfl

theorem expand_iff {d : ℕ} {claim : F} {tau : Option F} {body : Array F} {cs : List F} :
    expand? d claim tau body = some cs ↔
      body.size = d ∧ Encoding tau body.toList cs ∧
      endpoints tau (polynomial cs) = scalar claim := by
  unfold expand?
  by_cases size : body.size = d
  · rw [ite_eq_left size,and_iff_right size]
    generalize body.toList = xs
    constructor
    · cases xs with
      | nil => intro h; cases h
      | cons a xs =>
        cases tau with
        | none =>
          intro h
          obtain rfl := Option.some.inj h
          exact ⟨.plain ..,(linear_iff ..).mpr rfl⟩
        | some t =>
          intro h
          obtain rfl := Option.some.inj h
          exact ⟨.inner ..,(constant_iff ..).mpr rfl⟩
    · rintro ⟨code,eq⟩
      cases code with
      | plain a b xs =>
        have eb := (linear_iff ..).mp eq
        subst b
        rfl
      | inner t a b xs =>
        have ea := (constant_iff ..).mp eq
        subst a
        rfl
  · simp [size]

def Round (d : ℕ) (claim : F) (tau : Option F) (body : Array F) (r last : F) :=
  body.size = d ∧ ∃ cs, Encoding tau body.toList cs ∧
    (polynomial cs).natDegree ≤ d ∧ endpoints tau (polynomial cs) = scalar claim ∧
      (polynomial cs).eval (scalar r) = scalar last

theorem round_iff {d : ℕ} {claim r last : F} {tau : Option F} {body : Array F} :
    round? d claim tau body r = some last ↔ Round d claim tau body r last := by
  rw [round?,Option.map_eq_some_iff]
  constructor
  · rintro ⟨cs,read,rfl⟩
    obtain ⟨size,code,eq⟩ := expand_iff.mp read
    have len : cs.length = d+1 := code.length.trans (congrArg Nat.succ size)
    exact ⟨size,cs,code,(degree_bound cs).trans (by omega),eq,(evaluate _ _).symm⟩
  · rintro ⟨size,cs,code,_,balance,value⟩
    exact ⟨cs,expand_iff.mpr ⟨size,code,balance⟩,scalar_injective ((evaluate _ _).trans value)⟩

inductive History (d : ℕ) :
    F → List (Option F) → List (Array F) → List F → F → Prop where
  | nil (h : F) : History d h [] [] [] h
  | cons {h h' last r : F} {t : Option F} {b : Array F}
      {ts : List (Option F)} {bs : List (Array F)} {rs : List F} :
      Round d h t b r h' → History d h' ts bs rs last →
      History d h (t :: ts) (b :: bs) (r :: rs) last

theorem list_iff {d : ℕ} {claim last : F} {ts : List (Option F)}
    {bs : List (Array F)} {rs : List F} :
    replayList? d claim ts bs rs = some last ↔ History d claim ts bs rs last := by
  constructor
  · induction ts generalizing claim bs rs with
    | nil =>
      cases bs <;> cases rs <;> intro h <;> cases h
      exact .nil _
    | cons t ts ih =>
      cases bs with
      | nil => intro h; cases h
      | cons b bs =>
        cases rs with
        | nil => intro h; cases h
        | cons r rs =>
          intro h
          rw [replayList?] at h
          obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp h
          exact .cons (round_iff.mp step) (ih tail)
  · intro h
    induction h with
    | nil => rfl
    | cons step _ ih =>
      rw [replayList?]
      exact Option.bind_eq_some_iff.mpr ⟨_,round_iff.mpr step,ih⟩

theorem History.unique {d : ℕ} {claim x y : F} {ts : List (Option F)}
    {bs : List (Array F)} {rs : List F}
    (left : History d claim ts bs rs x) (right : History d claim ts bs rs y) : x = y :=
  Option.some.inj ((list_iff.mpr left).symm.trans (list_iff.mpr right))

end Cryptix.CertiAkita.BookSum
