import CryptixProofs.CertiAkita.LinkedPath

/-!
# Progress for an entire chain of full-message hashes

A child insertion sees at most one recorded history of the required
length. In the opposite direction, a late absorption can either repeat
an output or fill a link already referenced in the database. These
two costs are charged together, including when several successors
arrived before their parent.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

set_option exponentiation.threshold 512

variable {M : Type} {k : ℕ} (prev : M → Digest64)
  (n : ℕ) (test : List M → Row k → Prop)

def marked (D : DB M k) :=
  ∃ ms d v, ms.length = n ∧ path prev D ms d ∧ D (last d) = some v ∧ test ms v

def bad (D : DB M k) := Linked.clash level D ∨ marked prev n test D

private theorem first (d : Digest64) : FractionLE (fun v : Row k => v 0 = d) (1/2^512) := by
  have h := (FractionLE.eq d).comap (Balanced.eval (0 : Fin (k+1)))
  rw [digest_card,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem used_rate [Fintype M] (D : DB M k) {N : ℕ} (size : dbSize D < N) :
    FractionLE (used prev D) (2*(N:ℝ)/2^512) := by
  let entries := (Finset.univ.filter fun j => (D j).isSome).toList
  have rate (j : Key M) (_ : j ∈ entries) :
      FractionLE (fun u : Row k => ∃ v, D j = some v ∧
        (u 0 = source prev j ∨ u 0 = v 0)) (1/2^512+1/2^512) := by
    let w := (D j).getD (fun _ => Digest64.zero)
    refine ((first (source prev j)).or (first (w 0))).mono_left ?_
    rintro u ⟨v,h,eq⟩
    simpa only [w,h,Option.getD_some] using eq
  refine ((FractionLE.exists_mem_list entries rate).mono_left ?_).mono_right ?_
  · rintro u ⟨j,v,read,eq⟩
    exact ⟨j,Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simp [read]⟩),v,read,eq⟩
  · have len : entries.length = dbSize D := Finset.length_toList _
    rw [len]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size.le) (by positivity)).trans_eq ?_
    ring

variable [DecidableEq M] {prev n test} {D : DB M k}

theorem parent {m : M} {u : Row k} (clean : ¬ bad prev n test D)
    (hit : bad prev n test (Function.update D (.inl m) (some u))) :
    used prev D u := by
  rcases hit with ⟨i,j,a,b,ne,hi,hj,same⟩ | ⟨ms,d,v,len,line,child,mark⟩
  · have eq : a 0 = b 0 := congrArg Prod.snd same
    by_cases left : i = m
    · subst i
      rw [Function.update_self,Option.some.injEq] at hi
      rw [Function.update_of_ne (by simp [Ne.symm ne])] at hj
      subst a
      exact ⟨.inl j,b,hj,.inr eq⟩
    rw [Function.update_of_ne (by simp [left])] at hi
    by_cases right : j = m
    · subst j
      rw [Function.update_self,Option.some.injEq] at hj
      subst b
      exact ⟨.inl i,a,hi,.inr eq.symm⟩
    rw [Function.update_of_ne (by simp [right])] at hj
    exact False.elim (clean (.inl ⟨i,j,a,b,ne,hi,hj,same⟩))
  · rw [Function.update_of_ne (by simp [last])] at child
    by_contra unseen
    have skip : u 0 ≠ d := fun e => unseen ⟨last d,v,child,.inl e⟩
    exact clean (.inr ⟨ms,d,v,len,ignore_parent m u unseen skip line,child,mark⟩)

theorem terminal (d : Digest64) {u : Row k} (clean : ¬ bad prev n test D)
    (hit : bad prev n test (Function.update D (last d) (some u))) :
    ∃ ms, ms.length = n ∧ path prev D ms d ∧ test ms u := by
  rcases hit with ⟨i,j,a,b,ne,hi,hj,same⟩ | ⟨ms,e,v,len,line,child,mark⟩
  · rw [Function.update_of_ne (by simp [last])] at hi hj
    exact False.elim (clean (.inl ⟨i,j,a,b,ne,hi,hj,same⟩))
  · have earlier := ignore_child ((),d) u line
    by_cases eq : e = d
    · subst e
      rw [Function.update_self,Option.some.injEq] at child
      exact ⟨ms,len,earlier,child.symm ▸ mark⟩
    · rw [Function.update_of_ne (by simp [last,eq])] at child
      exact False.elim (clean (.inr ⟨ms,e,v,len,earlier,child,mark⟩))

variable (prev n test)

theorem progress [Fintype M] {ε : ℝ} (positive : 0 ≤ ε)
    (rate : ∀ ms, ms.length = n → FractionLE (test ms) ε) (N : ℕ) :
    Progress (bad prev n test) N (max ε (2*(N:ℝ)/2^512)) where
  nonneg := positive.trans (le_max_left ..)
  empty := by simp [bad,marked,Linked.clash,emptyDB]
  mono := by
    rintro D E grow (⟨i,j,a,b,ne,hi,hj,eq⟩ | ⟨ms,d,v,len,line,h,yes⟩)
    · exact .inl ⟨i,j,a,b,ne,grow _ _ hi,grow _ _ hj,eq⟩
    · exact .inr ⟨ms,d,v,len,mono grow line,grow _ _ h,yes⟩
  step := by
    rintro D (m|⟨⟨⟩,d⟩) size _ clean
    · exact ((used_rate prev D size).mono_left (fun _ hit => parent clean hit)).mono_right
        (le_max_right ..)
    · have ok : ¬ Linked.clash level D := fun h => clean (.inl h)
      refine FractionLE.mono_right ?_ (le_max_left ..)
      by_cases chain : ∃ ms, ms.length = n ∧ path prev D ms d
      · obtain ⟨ms,len,line⟩ := chain
        refine (rate ms len).mono_left fun u hit => ?_
        obtain ⟨xs,length,other,yes⟩ := terminal d clean hit
        rwa [unique ok (len.trans length.symm) line other]
      · refine (FractionLE.false.mono_right positive).mono_left fun u hit => ?_
        obtain ⟨ms,len,line,_⟩ := terminal d clean hit
        exact chain ⟨ms,len,line⟩

end Cryptix.CertiAkita.Qrom.Chain
