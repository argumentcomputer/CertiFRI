import CryptixProofs.CertiAkita.V7Recorded
import CryptixProofs.CertiFRI.Theory.Oracle.Program
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Subuniform successful replies on finite product inputs

All probabilities use the full input space. Rejected samples contribute
no output mass. In particular there is no division by the probability
of success. The product lemmas count fibers on explicit product types.
They make no independence claim about a concrete oracle transcript.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Fair

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

variable {U V C D : Type}

/-- Every coordinate must return a value. The empty vector succeeds. -/
def collect (n : ℕ) (f : U → Option C) (u : Fin n → U) : Option (Fin n → C) :=
  if h : ∀ i, (f (u i)).isSome then some (fun i => (f (u i)).get (h i)) else none

def prod (f : U → Option C) (g : V → Option D) (p : U × V) : Option (C × D) := do
  let c ← f p.1
  let d ← g p.2
  return (c,d)

theorem collect_iff {n : ℕ} (f : U → Option C) (u : Fin n → U) (c : Fin n → C) :
    collect n f u = some c ↔ ∀ i, f (u i) = some (c i) := by
  constructor
  · intro h
    rw [collect] at h
    split at h
    · cases h
      exact fun _ => (Option.some_get _).symm
    · cases h
  · intro h
    have all : ∀ i, (f (u i)).isSome := fun i => Option.isSome_iff_exists.mpr ⟨_,h i⟩
    rw [collect,dite_eq_left all]
    exact congrArg some (funext fun i => Option.get_of_eq_some _ (h i))

theorem prod_iff (f : U → Option C) (g : V → Option D) (p : U × V) (q : C × D) :
    prod f g p = some q ↔ f p.1 = some q.1 ∧ g p.2 = some q.2 := by
  obtain ⟨c,d⟩ := q
  cases a : f p.1 <;> cases b : g p.2 <;> simp [prod,a,b]

abbrev Fiber (f : U → Option C) (c : C) := {u // f u = some c}

def collectFiber {n : ℕ} (f : U → Option C) (c : Fin n → C) :
    Fiber (collect n f) c ≃ ((i : Fin n) → Fiber f (c i)) where
  toFun u i := ⟨u.val i,(collect_iff ..).mp u.property i⟩
  invFun a := ⟨fun i => (a i).val,(collect_iff ..).mpr fun i => (a i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def prodFiber (f : U → Option C) (g : V → Option D) (q : C × D) :
    Fiber (prod f g) q ≃ Fiber f q.1 × Fiber g q.2 where
  toFun p := (⟨p.val.1,((prod_iff ..).mp p.property).1⟩,
    ⟨p.val.2,((prod_iff ..).mp p.property).2⟩)
  invFun a := ⟨(a.1.val,a.2.val),(prod_iff ..).mpr ⟨a.1.property,a.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype U] [Fintype C] {f : U → Option C}

def Subuniform (f : U → Option C) : Prop :=
  ∀ c, FractionLE (fun u => f u = some c) (1 / (Fintype.card C : ℝ))

theorem of_avg [Nonempty U] [DecidableEq C]
    (point : ∀ c, avg (fun u => if f u = some c then (1:ℝ) else 0) ≤
      1 / (Fintype.card C : ℝ)) : Subuniform f := by
  intro c
  have h := point c
  rw [avg_indicator] at h
  rw [fractionLE_iff_card_filter]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card U)).mp h

theorem of_balanced {g : U → C} (h : Balanced g) : Subuniform (fun u => some (g u)) := by
  intro c
  exact (FractionLE.comap h (FractionLE.eq c)).mono_left fun _ eq => Option.some.inj eq

/-- Fix the counting convention before specializing C to a product type. -/
def hits (f : U → Option C) (c : C) := Fintype.card (Fiber f c)

omit [Fintype C] in
theorem hits_equiv [Fintype V] {c : C} (e : Fiber f c ≃ V) :
    hits f c = Fintype.card V := Fintype.card_congr e

theorem count_iff [Nonempty C] :
    Subuniform f ↔ ∀ c, hits f c * Fintype.card C ≤ Fintype.card U := by
  have pos : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  unfold Subuniform hits Fiber
  refine forall_congr' fun c => ?_
  rw [fractionLE_iff_card_filter,←Fintype.card_subtype,div_mul_eq_mul_div,one_mul,
    le_div_iff₀ pos]
  exact_mod_cast Iff.rfl

theorem Subuniform.collect [Nonempty C] (hf : Subuniform f) (n : ℕ) :
    Subuniform (Fair.collect n f) := by
  apply count_iff.mpr
  intro c
  rw [hits_equiv (collectFiber f c),Fintype.card_pi,Fintype.card_fun,
    Fintype.card_fun,←Finset.card_univ (α := Fin n),←Finset.prod_const,←Finset.prod_const,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => count_iff.mp hf (c i)

variable [Fintype V] [Fintype D]

theorem Subuniform.prod [Nonempty C] [Nonempty D] {g : V → Option D}
    (hf : Subuniform f) (hg : Subuniform g) : Subuniform (Fair.prod f g) := by
  apply count_iff.mpr
  intro q
  rw [hits_equiv (prodFiber f g q),Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,mul_mul_mul_comm]
  exact Nat.mul_le_mul (count_iff.mp hf q.1) (count_iff.mp hg q.2)

theorem Subuniform.precomp {g : V → U} (hf : Subuniform f) (hg : Balanced g) :
    Subuniform (f ∘ g) := fun c => FractionLE.comap hg (hf c)

theorem Subuniform.padRight (hf : Subuniform f) :
    Subuniform (fun a : U × V => f a.1) := hf.precomp Balanced.fst

theorem Subuniform.padLeft (hf : Subuniform f) :
    Subuniform (fun a : V × U => f a.2) := hf.precomp Balanced.snd

theorem Subuniform.transfer [Nonempty C] (hf : Subuniform f)
    {P : C → Prop} {ε : ℝ} (hp : FractionLE P ε) :
    FractionLE (fun u => ∃ c, f u = some c ∧ P c) ε := by
  obtain ⟨B,bound,cover⟩ := hp
  have counted := FractionLE.exists_mem_list (p := fun c u => f u = some c)
    B.toList (fun c _ => hf c)
  refine (counted.mono_left ?_).mono_right ?_
  · rintro u ⟨c,eq,yes⟩
    exact ⟨c,Finset.mem_toList.mpr (cover c yes),eq⟩
  · rw [Finset.length_toList,←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card C)).mpr bound

theorem Subuniform.map [Nonempty C] {g : C → D} (hf : Subuniform f) (hg : Balanced g) :
    Subuniform (fun u => (f u).map g) := by
  intro d
  exact (hf.transfer (FractionLE.comap hg (FractionLE.eq d))).mono_left
    fun _ h => Option.map_eq_some_iff.mp h

theorem reader {X Y : Type} [Fintype Y] {fslots slots width : ℕ}
    (d : Recording.Reader X Y fslots slots width)
    (point : ∀ x, Subuniform (d.answer x)) : Recording.Fair d :=
  fun x _ _ h => (point x).transfer h

end Cryptix.CertiAkita.V7.Fair
