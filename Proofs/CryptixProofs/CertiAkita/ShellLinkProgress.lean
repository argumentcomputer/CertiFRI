import CryptixProofs.CertiAkita.ShellLink

/-!
# Compressed database progress for linked shell tests

On a parent query each occupied key can forbid at most one digest.
A previous parent contributes its outgoing digest, and a previous
child contributes its address digest. This covers out-of-order access.
On a child query the absence of a prior clash fixes at most one parent
and therefore at most one test. The two cases are disjoint query tags.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellLink

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

variable {M : Type} {p : Plan} {level : M → Level p} {test : M → Stream → Prop}

/-- Each occupied cell contributes one candidate digest, even if we
forget whether its level matches the new parent. -/
private def digest : X p M → Stream → Digest64
  | .inl _, a => a 0
  | .inr s, _ => s.2

private def referenced (D : DB p M) (u : Stream) : Prop :=
  ∃ k v, D k = some v ∧ u 0 = digest k v

private theorem head_rate (z : Digest64) :
    FractionLE (fun u : Stream => u 0 = z) (1 / 2^512) := by
  have h := (FractionLE.eq z).comap (Balanced.eval (0 : Fin (2^64)))
  rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

private theorem parent_rate [Fintype M] (D : DB p M) {N : ℕ} (size : dbSize D < N) :
    FractionLE (referenced D) ((N:ℝ) / 2^512) := by
  let keys := (Finset.univ.filter fun k => (D k).isSome).toList
  have len : keys.length = dbSize D := Finset.length_toList _
  have each (k : X p M) (_ : k ∈ keys) :
      FractionLE (fun u : Stream => ∃ v, D k = some v ∧ u 0 = digest k v) (1 / 2^512) := by
    refine (head_rate (digest k ((D k).getD (fun _ => Digest64.zero)))).mono_left ?_
    rintro u ⟨v,read,eq⟩
    rwa [read,Option.getD_some]
  refine ((FractionLE.exists_mem_list keys each).mono_left ?_).mono_right ?_
  · rintro u ⟨k,v,h,e⟩
    exact ⟨k,Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [h]⟩),v,h,e⟩
  · rw [len,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size.le) (by positivity)

theorem unique_parent {D : DB p M} (clean : ¬clash p level D)
    {m n : M} {u v : Stream} (hm : D (.inl m) = some u) (hn : D (.inl n) = some v)
    (same : child p level m u = child p level n v) : m = n := by
  by_contra ne
  exact clean ⟨m,n,u,v,ne,hm,hn,same⟩

variable [DecidableEq M]

private theorem parent_step {D : DB p M} (clean : ¬bad p level test D)
    {m : M} {u : Stream} (hit : bad p level test (Function.update D (.inl m) (some u))) :
    referenced D u := by
  rcases hit with ⟨i,j,a,b,ne,hi,hj,e⟩ | ⟨i,a,b,hi,hb,t⟩
  · by_cases same : i = m
    · subst i
      rw [Function.update_self,Option.some.injEq] at hi
      rw [Function.update_of_ne (by simp [Ne.symm ne])] at hj
      subst a
      exact ⟨.inl j,b,hj,congrArg Prod.snd e⟩
    rw [Function.update_of_ne (by simp [same])] at hi
    by_cases eq : j = m
    · subst j
      rw [Function.update_self,Option.some.injEq] at hj
      subst b
      exact ⟨.inl i,a,hi,congrArg Prod.snd e.symm⟩
    rw [Function.update_of_ne (by simp [eq])] at hj
    exact False.elim (clean (.inl ⟨i,j,a,b,ne,hi,hj,e⟩))
  · rw [Function.update_of_ne (by simp)] at hb
    by_cases same : i = m
    · subst i
      rw [Function.update_self,Option.some.injEq] at hi
      subst a
      exact ⟨.inr (child p level m u),b,hb,rfl⟩
    rw [Function.update_of_ne (by simp [same])] at hi
    exact False.elim (clean (.inr ⟨i,a,b,hi,hb,t⟩))

private theorem child_step {D : DB p M} (clean : ¬bad p level test D)
    {s : Site p} {v : Stream} (hit : bad p level test (Function.update D (.inr s) (some v))) :
    ∃ m u, D (.inl m) = some u ∧ child p level m u = s ∧ test m v := by
  rcases hit with ⟨i,j,a,b,ne,hi,hj,e⟩ | ⟨m,u,w,hm,hw,t⟩
  · rw [Function.update_of_ne (by simp)] at hi hj
    exact False.elim (clean (.inl ⟨i,j,a,b,ne,hi,hj,e⟩))
  · rw [Function.update_of_ne (by simp)] at hm
    by_cases same : child p level m u = s
    · rw [same,Function.update_self,Option.some.injEq] at hw
      subst w
      exact ⟨m,u,hm,same,t⟩
    rw [Function.update_of_ne (by simp [same])] at hw
    exact False.elim (clean (.inr ⟨m,u,w,hm,hw,t⟩))

private theorem child_rate {ε : ℝ} (nonneg : 0 ≤ ε) (rate : ∀ m, FractionLE (test m) ε)
    (D : DB p M) (s : Site p) (clean : ¬bad p level test D) :
    FractionLE (fun v => bad p level test (Function.update D (.inr s) (some v))) ε := by
  by_cases linked : ∃ m u, D (.inl m) = some u ∧ child p level m u = s
  · obtain ⟨m,u,hm,he⟩ := linked
    refine (rate m).mono_left fun v hit => ?_
    obtain ⟨n,w,hn,eq,passed⟩ := child_step clean hit
    rwa [unique_parent (fun h => clean (.inl h)) hm hn (he.trans eq.symm)]
  · refine (FractionLE.false.mono_right nonneg).mono_left fun v hit => ?_
    obtain ⟨m,u,hm,e,_⟩ := child_step clean hit
    exact linked ⟨m,u,hm,e⟩

variable [Fintype M] (p : Plan) (level : M → Level p) (test : M → Stream → Prop)

theorem progress_max {ε : ℝ} (nonneg : 0 ≤ ε) (rate : ∀ m, FractionLE (test m) ε) (N : ℕ) :
    Qrom.Progress (bad p level test) N (max ε ((N:ℝ) / 2^512)) where
  nonneg := nonneg.trans (le_max_left ..)
  empty := by simp [bad,clash,marked,emptyDB]
  mono := by
    rintro D D' grow (⟨m,n,u,v,ne,hm,hn,e⟩ | ⟨m,u,v,hm,hv,t⟩)
    · exact .inl ⟨m,n,u,v,ne,grow _ _ hm,grow _ _ hn,e⟩
    · exact .inr ⟨m,u,v,grow _ _ hm,grow _ _ hv,t⟩
  step := by
    rintro D (m|s) size _ clean
    · exact ((parent_rate D size).mono_left fun _ h => parent_step clean h).mono_right
        (le_max_right ..)
    · exact (child_rate nonneg rate D s clean).mono_right (le_max_left ..)

/-- Up to this call count even a late parent insertion costs no more
than the original single-test rate. -/
theorem progress_small (rate : ∀ m, FractionLE (test m) (1 / 2^265))
    (N : ℕ) (hn : N ≤ 2^247) :
    Qrom.Progress (bad p level test) N (1 / 2^265) := by
  have le : (N:ℝ) / 2^512 ≤ 1 / 2^265 := by
    have hN : (N:ℝ) ≤ 2^247 := by exact_mod_cast hn
    refine (div_le_div_of_nonneg_right hN (by positivity : (0:ℝ) ≤ 2^512)).trans_eq ?_
    rw [show 512 = 247 + 265 by decide, pow_add, ← div_div, div_self (by positivity)]
  have bound := progress_max p level test (by positivity) rate N
  rwa [max_eq_left le] at bound

end Cryptix.CertiAkita.Shallow.ShellLink
