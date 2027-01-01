import CryptixProofs.CertiAkita.BookSumLeaf

/-!
# The terminal scalar check at a range leaf

The normalized case has an equality point supplied to the replay.
The direct physical case has a standard quintic replay, a bounded
integer input, and a terminal equality factor. The only physical
claim forwarded to Stage 2 uses the first positive power of eta.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)


def Equation (n d : ℕ) (claim : F) (tau : Option (Array F)) (p : Pass) (target : K) :=
  ∃ last, Accepted n d claim tau p.bodies p.challenges last ∧ scalar last = target

theorem equation_iff {n d : ℕ} {claim expected : F} {tau : Option (Array F)} {p : Pass} :
    verify n d claim tau p.bodies p.challenges expected = true ↔
      Equation n d claim tau p (scalar expected) := by
  constructor
  · intro ok
    exact ⟨expected,verify_iff.mp ok,rfl⟩
  · rintro ⟨last,h,eq⟩
    exact (h.scalar_check expected).mpr eq

theorem Equation.shape {n d : ℕ} {claim : F} {tau : Option (Array F)} {p : Pass} {y : K}
    (h : Equation n d claim tau p y) : p.bodies.size = n ∧ p.challenges.size = n := by
  obtain ⟨_,ok,_⟩ := h
  exact ⟨ok.2.1,ok.2.2.1⟩

theorem checked_return {A : Type} {ok : Bool} {x y : A} :
    (if ok then some x else none) = some y ↔ ok = true ∧ x = y := by
  cases ok <;> simp

def Direct.Bounds (d : Direct) (cap : ℕ) : Prop :=
  d.square ≤ cap ∧ d.square < q ∧ d.subclaims.size = 0 ∧ d.virtuals.size = 1

theorem Direct.valid_iff {d : Direct} {cap : ℕ} :
    d.valid cap = true ↔ d.Bounds cap := by
  rw [Direct.valid,decide_eq_true_iff,Direct.Bounds]

theorem Direct.Bounds.canonical {d : Direct} {cap : ℕ} (ok : d.Bounds cap) :
    (scalar (Fin.ofNat q d.square)).val = d.square := by
  rw [scalar_nat]
  exact ZMod.val_natCast_of_lt ok.2.1

def Finish (level : Level) (st : State) (p : Pass) (image : F)
    (norm : Option Direct) (out : Endpoint) : Prop :=
  let y := (leafPolynomial 0 (st.weights.map scalar)).eval (scalar image)
  match level.cap, norm with
  | none, none =>
    Equation level.rounds 4 st.claim (some st.tau) p y ∧
      Endpoint.mk p.challenges image none = out
  | some cap, some d =>
    let v := d.virtuals.getD 0 0
    let claim := st.claim + d.merge * Fin.ofNat q d.square
    let eq := eqMle (st.tau.toList.map scalar) (p.challenges.toList.map scalar)
    ((d.Bounds cap ∧ st.tau.size = level.rounds) ∧
      Equation level.rounds 5 claim none p
        (eq * y + scalar d.merge * (scalar v * scalar v))) ∧
      Endpoint.mk p.challenges image (some (v*d.eta)) = out
  | _, _ => False

variable {level : Level} {st : State} {p : Pass} {image : F}
    {norm : Option Direct} {out : Endpoint}

theorem finish_iff :
    finish? level st p image norm = some out ↔ Finish level st p image norm out := by
  cases cap : level.cap <;> cases norm <;>
    simp only [finish?,Finish,cap,checked_return,Bool.and_eq_true,beq_iff_eq,
      Direct.valid_iff,equation_iff,scalar_add,scalar_mul,equality_scalar,leaf_scalar,
      reduceCtorEq]

theorem Finish.shape (h : Finish level st p image norm out) :
    p.bodies.size = level.rounds ∧ p.challenges.size = level.rounds ∧
      out.point = p.challenges ∧ out.image = image ∧ out.physical.isSome = level.cap.isSome := by
  cases cap : level.cap <;> cases norm <;> simp only [Finish,cap] at h
  · obtain ⟨ok,rfl⟩ := h
    exact ⟨ok.shape.1,ok.shape.2,rfl,rfl,rfl⟩
  · obtain ⟨⟨_,ok⟩,rfl⟩ := h
    exact ⟨ok.shape.1,ok.shape.2,rfl,rfl,rfl⟩

theorem Finish.physical {cap : ℕ} {d : Direct} (plan : level.cap = some cap)
    (h : Finish level st p image (some d) out) :
    d.Bounds cap ∧ (scalar (Fin.ofNat q d.square)).val = d.square ∧
    scalar (st.claim + d.merge * Fin.ofNat q d.square) =
      scalar st.claim + scalar d.merge * (d.square : K) ∧
    out.physical.map scalar = some (scalar (d.virtuals.getD 0 0) * scalar d.eta) := by
  simp only [Finish,plan] at h
  obtain ⟨⟨⟨ok,_⟩,_⟩,rfl⟩ := h
  exact ⟨ok,ok.canonical,rfl,rfl⟩

end Cryptix.CertiAkita.BookSum
