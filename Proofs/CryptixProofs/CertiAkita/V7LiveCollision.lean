import CryptixProofs.CertiAkita.V7LiveRows

/-!
# Collision progress on recorded physical addresses

The database projection is used directly. An answer can create a
collision only by duplicating the digest of a previously present
Merkle request. The cardinality of the ambient request type does
not enter the price.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.LiveRows

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open RowLog (Log Query Collision Distinct)
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 1024

variable {A : Type} [Fintype A] {k : ℕ} (label : A ↪ Query)
  (D : A → Option (Row k))

def clash := Collision (log label D)

theorem clash_iff :
    clash label D ↔ ∃ a b u v, a ≠ b ∧ D a = some u ∧ D b = some v ∧ first u = first v := by
  constructor
  · rintro ⟨q,r,d,hq,hr,ne⟩
    obtain ⟨a,u,hu,rfl,eu⟩ := (mem label D).mp hq
    obtain ⟨b,v,hv,rfl,ev⟩ := (mem label D).mp hr
    exact ⟨a,b,u,v,fun eq => ne (congrArg label eq),hu,hv,eu.trans ev.symm⟩
  · rintro ⟨a,b,u,v,ne,hu,hv,same⟩
    exact ⟨label a,label b,first u,(mem label D).mpr ⟨a,u,hu,rfl,rfl⟩,
      (mem label D).mpr ⟨b,v,hv,rfl,same.symm⟩,fun h => ne (label.injective h)⟩

theorem first_rate (d : Digest64) : FractionLE (fun v : Row k => first v = d) (1/2^512) := by
  have h := (FractionLE.eq (ofP3Digest d)).comap (Balanced.eval (0 : Fin (k+1)))
  rw [digest_card,Nat.cast_pow,Nat.cast_ofNat] at h
  refine h.mono_left ?_
  intro v hv
  exact toP3Digest_injective (hv.trans (toP3Digest_ofP3Digest d).symm)

theorem list_rate (xs : List Digest64) :
    FractionLE (fun v : Row k => first v ∈ xs) (xs.length / (2:ℝ)^512) := by
  refine ((FractionLE.exists_mem_list xs (fun d _ => first_rate (k := k) d)).mono_left
    (fun v h => ⟨first v,h,rfl⟩)).mono_right ?_
  exact le_of_eq (by ring)

variable [DecidableEq A]

theorem creates {i : A} {v : Row k} (old : ¬clash label D)
    (new : clash label (Function.update D i (some v))) :
    first v ∈ (log label D).map Prod.snd := by
  obtain ⟨a,b,x,y,ne,hx,hy,same⟩ := (clash_iff label _).mp new
  by_cases ha : a = i
  · subst a
    rw [Function.update_self,Option.some.injEq] at hx
    rw [Function.update_of_ne ne.symm] at hy
    subst x
    exact List.mem_map.mpr ⟨(label b,first y),(mem label D).mpr ⟨b,y,hy,rfl,rfl⟩,same.symm⟩
  rw [Function.update_of_ne ha] at hx
  by_cases hb : b = i
  · subst b
    rw [Function.update_self,Option.some.injEq] at hy
    subst y
    exact List.mem_map.mpr ⟨(label a,first x),(mem label D).mpr ⟨a,x,hx,rfl,rfl⟩,same⟩
  rw [Function.update_of_ne hb] at hy
  exact (old ((clash_iff label D).mpr ⟨a,b,x,y,ne,hx,hy,same⟩)).elim

theorem progress (N : ℕ) :
    Progress (clash (k := k) label) N (N / (2:ℝ)^512) where
  nonneg := by positivity
  empty := by simp [clash_iff,emptyDB]
  mono := by
    intro D E extend old
    obtain ⟨a,b,x,y,ne,hx,hy,same⟩ := (clash_iff label D).mp old
    exact (clash_iff label E).mpr ⟨a,b,x,y,ne,extend _ _ hx,extend _ _ hy,same⟩
  step := by
    intro D i size _ clean
    refine ((list_rate (k := k) ((log label D).map Prod.snd)).mono_left
      (fun _ h => creates label D clean h)).mono_right ?_
    rw [List.length_map,length]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size.le) (by positivity)

end Cryptix.CertiAkita.V7.LiveRows
