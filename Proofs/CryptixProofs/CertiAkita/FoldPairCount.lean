import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent

/-!
# Conditional fraction bound for a pair of root challenges

Fix an index whose first 128-bit slot is uniquely determined on successful
tuples by the seven other first slots. Erase that slot in each of the two
groups and the 18 forced work bits from digest 16. The remaining bits
determine a successful input tuple. No independence between success events
is assumed. The uniqueness premise must be established separately.
-/

noncomputable section

namespace Cryptix.CertiAkita.FoldPairCount

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open scoped Classical

private abbrev Group := Fin 8 → Digest64
private abbrev Retained := (Fin 7 → Digest64) × Qrom.Word × Qrom.Word × Qrom.Word
private abbrev Work := Qrom.Word × Qrom.Word × Qrom.Word × Fin (2^110)

private def retain (i : Fin 8) (x : Group) : Retained :=
  (fun j => x (i.succAbove j), (Qrom.unpack (x i)).2)

private theorem recover {x y : Group} (P : Group → Prop) (i : Fin 8)
    (unique : ∀ x y, P x → P y →
      (∀ j, j ≠ i → (Qrom.unpack (x j)).1 = (Qrom.unpack (y j)).1) →
      (Qrom.unpack (x i)).1 = (Qrom.unpack (y i)).1)
    (hx : P x) (hy : P y) (eq : retain i x = retain i y) : x = y := by
  have away (j : Fin 8) (ne : j ≠ i) : x j = y j := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
    exact congrFun (congrArg Prod.fst eq) k
  have slot := unique x y hx hy (fun j ne => congrArg (fun d => (Qrom.unpack d).1) (away j ne))
  funext j
  by_cases he : j = i
  · subst j
    apply Qrom.words.injective
    rw [Qrom.words_apply, Qrom.words_apply]
    exact Prod.ext slot (Prod.mk.inj eq).2
  · exact away j he

private def work (d : Digest64) (h : (Qrom.unpack d).2.2.2.val < 2^110) : Work :=
  let w := Qrom.unpack d
  (w.1,w.2.1,w.2.2.1,⟨w.2.2.2.val,h⟩)

private theorem recover_work {x y : Digest64} {hx hy} (eq : work x hx = work y hy) : x = y := by
  apply Qrom.words.injective
  rw [Qrom.words_apply, Qrom.words_apply]
  simp only [work, Prod.mk.injEq, Fin.mk.injEq] at eq
  exact Prod.ext eq.1 (Prod.ext eq.2.1 (Prod.ext eq.2.2.1 (Fin.ext eq.2.2.2)))

private def left (h : Fin 17 → Digest64) : Group := fun i => h ⟨i.val,by omega⟩
private def right (h : Fin 17 → Digest64) : Group := fun i => h ⟨8+i.val,by omega⟩

private def both (P : Group → Prop) (h : Fin 17 → Digest64) : Prop :=
  P (left h) ∧ P (right h) ∧ (Qrom.unpack (h ⟨16,by decide⟩)).2.2.2.val < 2^110

private def keep (P : Group → Prop) (i : Fin 8) (a : {h // both P h}) :
    Retained × Retained × Work :=
  (retain i (left a.val),retain i (right a.val),work (a.val ⟨16,by decide⟩) a.property.2.2)

private theorem injective (P : Group → Prop) (i : Fin 8)
    (unique : ∀ x y, P x → P y →
      (∀ j, j ≠ i → (Qrom.unpack (x j)).1 = (Qrom.unpack (y j)).1) →
      (Qrom.unpack (x i)).1 = (Qrom.unpack (y i)).1) : Function.Injective (keep P i) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
  obtain ⟨e,f,g⟩ : retain i (left x) = retain i (left y) ∧
      retain i (right x) = retain i (right y) ∧
      work (x ⟨16,by decide⟩) hx.2.2 = work (y ⟨16,by decide⟩) hy.2.2 := by
    simpa only [keep, Prod.mk.injEq] using eq
  apply Subtype.ext
  funext j
  by_cases low : j.val < 8
  · exact congrFun (recover P i unique hx.1 hy.1 e) ⟨j.val,low⟩
  by_cases high : j.val < 16
  · let k : Fin 8 := ⟨j.val-8,by omega⟩
    have h := congrFun (recover P i unique hx.2.1 hy.2.1 f) k
    have same : (⟨8+k.val,by omega⟩ : Fin 17) = j := Fin.ext (by dsimp [k];omega)
    simpa only [right,same] using h
  rw [show j = ⟨16,by decide⟩ by exact Fin.ext (by dsimp;omega)]
  exact recover_work g

private theorem capacity :
    Fintype.card (Retained × Retained × Work) * 2^274 =
      Fintype.card (Fin 17 → Digest64) := by
  simp only [Retained, Work, Qrom.Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Qrom.digest_card, ← pow_mul, ← pow_add]

theorem rate (P : (Fin 8 → Digest64) → Prop) (i : Fin 8)
    (unique : ∀ x y, P x → P y →
      (∀ j, j ≠ i → (Qrom.unpack (x j)).1 = (Qrom.unpack (y j)).1) →
      (Qrom.unpack (x i)).1 = (Qrom.unpack (y i)).1) :
    FractionLE (fun h : Fin 17 → Digest64 =>
      P (fun j => h ⟨j.val,by omega⟩) ∧
      P (fun j => h ⟨8+j.val,by omega⟩) ∧
      (Qrom.unpack (h ⟨16,by decide⟩)).2.2.2.val < 2^110) (1 / 2^274) := by
  change FractionLE (both P) _
  have h := Fintype.card_le_of_injective (keep P i) (injective P i unique)
  rw [Fintype.card_subtype] at h
  refine ⟨Finset.univ.filter (both P), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have e := (Nat.mul_le_mul_right (2^274) h).trans_eq capacity
    exact_mod_cast e
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx

end Cryptix.CertiAkita.FoldPairCount
