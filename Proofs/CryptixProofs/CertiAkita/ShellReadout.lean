import CryptixProofs.CertiAkita.ShellProbe

/-!
# Response recording at the selected site

Only the checked value of the selected fold is recorded. The rest of
the packet can remain coherent. One theorem retains the readout game.
For any comparison function on the selected lane and oracle, the second
theorem instead charges disagreement in the original experiment. The
latter branch needs no collapsing premise for that particular readout.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Cryptix.CertiBlake2b (Digest64)
open Fp128.UnitShell Quantum.DistinctProbe
open scoped Classical

variable {B W : Type} [Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → Oracle p → Prop) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)
  {R : Lane p → Type} [∀ v, Fintype (R v)] (out : ∀ v, B → R v)

def answers : Statistic p B W := fun H x U ψ =>
  recorded U (pass p choose P H x) (fun _ => out x) (slot (atSite p x.1)) ψ

def disturbance : Statistic p B W := fun H x U ψ =>
  gap U (pass p choose P H x) (fun _ => out x) (slot (atSite p x.1)) ψ

theorem answers_bound :
    let a := Qrom.probability A Qrom.xor Q (event p packet P)
    let recovered := mean p packet choose A Q (answers p choose P out)
    let readout := mean p packet choose A Q (disturbance p choose P out)
    (max 0 (a - factor Q * rate))^3 ≤ (factor Q)^3 * (recovered + readout) := by
  dsimp only
  rw [← mean_add]
  exact transfer p packet choose P A Q _ fun _ _ _ _ _ => gap_le ..

variable (source : ∀ v, Oracle p → R v)

omit [∀ v, Fintype (R v)] in
def agrees (b : B) (G : Oracle p) :=
  P b G ∧ out (choose b) b = source (choose b) G

omit [∀ v, Fintype (R v)] in
def differs (b : B) (G : Oracle p) :=
  P b G ∧ out (choose b) b ≠ source (choose b) G

omit [∀ v, Fintype (R v)] in
theorem pass_agrees (H : Table p) (x : Lane p) :
    pass p choose (agrees p choose P out source) H x =
    fun d b => pass p choose P H x d b ∧ out x b = source x (refresh p H x d) := by
  funext d b
  apply propext
  by_cases h : choose b = x
  · subst x
    simp only [pass,agrees,true_and]
  · simp only [pass,h,false_and]

theorem clipped (H : Table p) (x : Lane p)
    (U : Quantum.Strategy (Register p W) Digest64 B) (ψ : Quantum.State (Register p W)) :
    twice p choose (agrees p choose P out source) H x U ψ ≤ answers p choose P out H x U ψ := by
  rw [twice,pass_agrees]
  exact comparison_le U (pass p choose P H x) (fun _ => out x) (slot (atSite p x.1))
    (fun d => source x (refresh p H x d)) ψ

omit [∀ v, Fintype (R v)] in
theorem split :
    Qrom.probability A Qrom.xor Q (event p packet P) ≤
      Qrom.probability A Qrom.xor Q (event p packet (differs p choose P out source)) +
      Qrom.probability A Qrom.xor Q (event p packet (agrees p choose P out source)) := by
  apply Qrom.probability_split
  intro w H h
  by_cases eq : out (choose (packet w)) (packet w) = source (choose (packet w)) (keys p H)
  · exact Or.inr ⟨h,eq⟩
  · exact Or.inl ⟨h,eq⟩

theorem comparison_bound :
    let a := Qrom.probability A Qrom.xor Q (event p packet P)
    let e := Qrom.probability A Qrom.xor Q (event p packet (differs p choose P out source))
    let recovered := mean p packet choose A Q (answers p choose P out)
    (max 0 (a - e - factor Q * rate))^3 ≤ (factor Q)^3 * recovered := by
  intro a e recovered
  have h := transfer p packet choose (agrees p choose P out source) A Q
    (answers p choose P out) fun H x U ψ _ => clipped p choose P out source H x U ψ
  refine le_trans (pow_le_pow_left₀ (le_max_left 0 _) ?_ 3) h
  have le := sub_le_iff_le_add'.mpr (split p packet choose P A Q out source)
  exact max_le_max le_rfl (sub_le_sub le le_rfl)

end Cryptix.CertiAkita.Shallow.ShellTicket
