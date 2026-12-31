import CryptixProofs.CertiAkita.DatabaseProgress
import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Database progress for a hash followed by a counter stream

The parent digest selects a row in a public class. A mark can depend
on the parent, its class and the complete row. An earlier request for
a child contributes one forbidden digest to a late parent. In the other
order a child has at most one recorded parent until a clash. This
argument is shared by shell links and physical v7 field draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Linked

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

abbrev Stream (k : ℕ) := Fin (k+1) → Digest64
abbrev Site (I : Type) := I × Digest64
abbrev X (M I : Type) := M ⊕ Site I
abbrev DB (M I : Type) (k : ℕ) := X M I → Option (Stream k)

variable {M I : Type} {nlanes : ℕ} (level : M → I) (test : M → Stream nlanes → Prop)

def child (m : M) (u : Stream nlanes) : Site I := (level m, u 0)

def clash (D : DB M I nlanes) :=
  ∃ m n u v, m ≠ n ∧ D (.inl m) = some u ∧ D (.inl n) = some v ∧
    child level m u = child level n v

def marked (D : DB M I nlanes) :=
  ∃ m u v, D (.inl m) = some u ∧ D (.inr (child level m u)) = some v ∧ test m v

def bad (D : DB M I nlanes) := clash level D ∨ marked level test D

variable {level test}

/-- Each occupied cell contributes one candidate digest, even if we
forget whether its level matches the new parent. -/
private def digest : X M I → Stream nlanes → Digest64
  | .inl _, a => a 0
  | .inr s, _ => s.2

private def referenced (D : DB M I nlanes) (u : Stream nlanes) : Prop :=
  ∃ k v, D k = some v ∧ u 0 = digest k v

private theorem head_rate (z : Digest64) :
    FractionLE (fun u : Stream nlanes => u 0 = z) (1 / 2^512) := by
  have h := (FractionLE.eq z).comap (Balanced.eval (0 : Fin (nlanes+1)))
  rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

private theorem parent_rate [Fintype M] [Fintype I] (D : DB M I nlanes) {N : ℕ} (size : dbSize D < N) :
    FractionLE (referenced D) ((N:ℝ) / 2^512) := by
  let keys := (Finset.univ.filter fun k => (D k).isSome).toList
  have len : keys.length = dbSize D := Finset.length_toList _
  have each (k : X M I) (_ : k ∈ keys) :
      FractionLE (fun u : Stream nlanes => ∃ v, D k = some v ∧ u 0 = digest k v) (1 / 2^512) := by
    refine (head_rate (digest k ((D k).getD (fun _ => Digest64.zero)))).mono_left ?_
    rintro u ⟨v,read,eq⟩
    rwa [read,Option.getD_some]
  refine ((FractionLE.exists_mem_list keys each).mono_left ?_).mono_right ?_
  · rintro u ⟨k,v,h,e⟩
    exact ⟨k,Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [h]⟩),v,h,e⟩
  · rw [len,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size.le) (by positivity)

theorem unique_parent {D : DB M I nlanes} (clean : ¬clash level D)
    {m n : M} {u v : Stream nlanes} (hm : D (.inl m) = some u) (hn : D (.inl n) = some v)
    (same : child level m u = child level n v) : m = n := by
  by_contra ne
  exact clean ⟨m,n,u,v,ne,hm,hn,same⟩

variable [DecidableEq M] [DecidableEq I]

private theorem parent_step {D : DB M I nlanes} (clean : ¬bad level test D)
    {m : M} {u : Stream nlanes} (hit : bad level test (Function.update D (.inl m) (some u))) :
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
      exact ⟨.inr (child level m u),b,hb,rfl⟩
    rw [Function.update_of_ne (by simp [same])] at hi
    exact False.elim (clean (.inr ⟨i,a,b,hi,hb,t⟩))

private theorem child_step {D : DB M I nlanes} (clean : ¬bad level test D)
    {s : Site I} {v : Stream nlanes} (hit : bad level test (Function.update D (.inr s) (some v))) :
    ∃ m u, D (.inl m) = some u ∧ child level m u = s ∧ test m v := by
  rcases hit with ⟨i,j,a,b,ne,hi,hj,e⟩ | ⟨m,u,w,hm,hw,t⟩
  · rw [Function.update_of_ne (by simp)] at hi hj
    exact False.elim (clean (.inl ⟨i,j,a,b,ne,hi,hj,e⟩))
  · rw [Function.update_of_ne (by simp)] at hm
    by_cases same : child level m u = s
    · rw [same,Function.update_self,Option.some.injEq] at hw
      subst w
      exact ⟨m,u,hm,same,t⟩
    rw [Function.update_of_ne (by simp [same])] at hw
    exact False.elim (clean (.inr ⟨m,u,w,hm,hw,t⟩))

private theorem child_rate {ε : ℝ} (nonneg : 0 ≤ ε) (rate : ∀ m, FractionLE (test m) ε)
    (D : DB M I nlanes) (s : Site I) (clean : ¬bad level test D) :
    FractionLE (fun v => bad level test (Function.update D (.inr s) (some v))) ε := by
  by_cases linked : ∃ m u, D (.inl m) = some u ∧ child level m u = s
  · obtain ⟨m,u,hm,he⟩ := linked
    refine (rate m).mono_left fun v hit => ?_
    obtain ⟨n,w,hn,eq,passed⟩ := child_step clean hit
    rwa [unique_parent (fun h => clean (.inl h)) hm hn (he.trans eq.symm)]
  · refine (FractionLE.false.mono_right nonneg).mono_left fun v hit => ?_
    obtain ⟨m,u,hm,e,_⟩ := child_step clean hit
    exact linked ⟨m,u,hm,e⟩

variable [Fintype M] [Fintype I] (level : M → I) (test : M → Stream nlanes → Prop)

theorem progress_max {ε : ℝ} (nonneg : 0 ≤ ε) (rate : ∀ m, FractionLE (test m) ε) (N : ℕ) :
    Qrom.Progress (bad level test) N (max ε ((N:ℝ) / 2^512)) where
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

end Cryptix.CertiAkita.Qrom.Linked
