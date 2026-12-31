import CryptixProofs.CertiAkita.BlindedSaltGame

/-!
# Coupling a random oracle with independent hidden digests

For each fixed salt vector, exchange the hidden entries of a uniform
oracle with a fresh uniform digest vector. This is an involution when
the addresses are distinct. The query bound then compares the exchanged
oracle with the original oracle while keeping the entire classical view
fixed. In particular the auxiliary state may depend on every digest.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Observer

variable {X W Y I B : Type*}

section Exchange

variable (addr : I → X)

/-- Swap the entries at the selected addresses with a digest vector. -/
def exchange (p : (X → Y) × (I → Y)) : (X → Y) × (I → Y) :=
  (Function.extend addr p.2 p.1, fun i => p.1 (addr i))

theorem exchange_twice (inj : Function.Injective addr) :
    Function.Involutive (exchange (Y := Y) addr) := by
  rintro ⟨H,d⟩
  apply Prod.ext
  · funext x
    by_cases h : ∃ i, addr i = x
    · obtain ⟨i,rfl⟩ := h
      exact inj.extend_apply (fun j => H (addr j)) (Function.extend addr d H) i
    · simp only [exchange,Function.extend_apply' _ _ x h]
  · funext i
    exact inj.extend_apply d H i

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Exact equality for any joint observable of the oracle and its
selected values. The auxiliary digest vector is averaged out. -/
theorem exchange_average (inj : Function.Injective addr) (F : (X → Y) → (I → Y) → ℝ) :
    avg (fun H : X → Y => F H (fun i => H (addr i))) =
      avg (fun H : X → Y => avg (fun d => F (Function.extend addr d H) d)) := by
  let e : Equiv.Perm ((X → Y) × (I → Y)) :=
    ⟨exchange addr, exchange addr, exchange_twice addr inj, exchange_twice addr inj⟩
  let f := fun p : (X → Y) × (I → Y) => F p.1 (fun i => p.1 (addr i))
  have swap (p : (X → Y) × (I → Y)) :
      f (e p) = F (Function.extend addr p.2 p.1) p.2 := by
    change F _ (fun i => Function.extend addr p.2 p.1 (addr i)) = _
    simp only [inj.extend_apply]
    rfl
  calc
    _ = avg f := by
      rw [avg_prod f]
      simp only [f,avg_const]
    _ = avg (fun p => f (e p)) := (avg_equiv e f).symm
    _ = _ := by rw [avg_prod]; simp_rw [swap]

end Exchange

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype W] [Fintype Y] [Nonempty Y]
  (location : I → Salt64 → X)
  (view : (X → Y) → (I → Y) → B) (obs : B → Strategy X W Y)
  (aux : B → Aux X W) (q : B → ℕ)

def programmed (H : X → Y) (d : I → Y) (σ : I → Salt64) : X → Y :=
  Function.extend (fun i => location i (σ i)) d H

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem programmed_off (H : X → Y) (d : I → Y) (σ : I → Salt64) (x : X)
    (miss : ∀ i, x ≠ location i (σ i)) : programmed location H d σ x = H x :=
  Function.extend_apply' d H x (fun ⟨i,e⟩ => miss i e.symm)

theorem real_programmed
    (index : ∀ σ : I → Salt64, Function.Injective (fun i => location i (σ i))) :
    real64 location view obs aux q =
      avg fun H => avg fun d => avg fun σ => run view obs aux q (programmed location H d σ) d := by
  calc
    _ = avg fun σ => avg fun H => avg fun d =>
        run view obs aux q (programmed location H d σ) d :=
      congrArg avg (funext fun σ => exchange_average _ (index σ) (run view obs aux q))
    _ = _ := by
      rw [avg_comm]
      exact congrArg avg (funext fun H => avg_comm _)

/-- The view is free to use the oracle on all other inputs. Hidden
addresses must be distinct across indices and salt-injective at each
index. The simulator's game takes only the view function, with no
hidden address argument. -/
theorem coupling64 (rows : Fintype.card I ≤ 2^24) (queries : ∀ b, q b ≤ 2^64)
    (index : ∀ σ : I → Salt64, Function.Injective (fun i => location i (σ i)))
    (salt : ∀ i, Function.Injective (location i))
    (off : ∀ (σ : I → Salt64) (G H : X → Y) (d : I → Y),
      (∀ x, (∀ i, x ≠ location i (σ i)) → G x = H x) → view G d = view H d) :
    |real64 location view obs aux q - ideal64 view obs aux q| ≤ 1 / (2:ℝ)^179 := by
  rw [real_programmed location view obs aux q index, ideal64]
  refine abs_avg_sub_le fun H => abs_avg_sub_le fun d => ?_
  have same (σ : I → Salt64) : view (programmed location H d σ) d = view H d :=
    off σ _ _ _ (programmed_off location H d σ)
  simp only [run, same]
  exact gap64_of_injective _ _ _ H (programmed location H d) rows (queries (view H d))
    location salt (programmed_off location H d)

end Cryptix.CertiAkita.BlindedHop.Salt
