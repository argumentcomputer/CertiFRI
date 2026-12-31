import CryptixProofs.CertiAkita.V7RowLog
import CryptixProofs.CertiAkita.LinkedPathProgress

/-!
# Finite-support Merkle logs from a mutable compressed database

The hash replies occupy lane zero of a vector response. In particular
the probability of a digest clash uses the scalar denominator. The
key encoding is an arbitrary injection into physical Merkle requests.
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

def domain := Finset.univ.filter fun i => (D i).isSome

def first (v : Row k) := toP3Digest (v 0)

def reply (i : A) := first ((D i).getD (fun _ => Cryptix.CertiBlake2b.Digest64.zero))

def log : Log := (domain D).toList.map fun i => (label i,reply D i)

theorem length : (log label D).length = dbSize D := by
  rw [log,List.length_map,Finset.length_toList]
  rfl

theorem distinct : Distinct (log label D) := by
  rw [Distinct,log,List.map_map]
  exact (Finset.nodup_toList _).map label.injective

theorem mem {q : Query} {d : Digest64} :
    (q,d) ∈ log label D ↔ ∃ i v, D i = some v ∧ label i = q ∧ first v = d := by
  rw [log,List.mem_map]
  constructor
  · rintro ⟨i,hi,eq⟩
    have live := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp live
    simp only [reply,h,Option.getD_some,Prod.mk.injEq] at eq
    exact ⟨i,v,h,eq⟩
  · rintro ⟨i,v,h,rfl,rfl⟩
    exact ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h]⟩),
      by rw [reply,h,Option.getD_some]⟩

variable [DecidableEq A] {D} {i : A}

omit [DecidableEq A] in
theorem fresh (h : D i = none) : RowLog.lookup (log label D) (label i) = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro d bad
  obtain ⟨j,v,hj,same,_⟩ := (mem label D).mp (RowLog.lookup_mem bad)
  cases label.injective same
  rw [h] at hj
  contradiction

theorem cons (h : D i = none) (v : Row k) (q : Query) (d : Digest64) :
    (q,d) ∈ log label (Function.update D i (some v)) ↔
      (q,d) ∈ (label i,first v)::log label D := by
  rw [mem,List.mem_cons,mem]
  constructor
  · rintro ⟨j,w,hj,rfl,rfl⟩
    by_cases e : j = i
    · subst j
      rw [Function.update_self,Option.some.injEq] at hj
      subst w
      exact .inl rfl
    · rw [Function.update_of_ne e] at hj
      exact .inr ⟨j,w,hj,rfl,rfl⟩
  · rintro (eq|⟨j,w,hj,rfl,rfl⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨i,v,Function.update_self ..,rfl,rfl⟩
    · have ne : j ≠ i := by rintro rfl;rw [h] at hj;contradiction
      exact ⟨j,w,by rwa [Function.update_of_ne ne],rfl,rfl⟩

end Cryptix.CertiAkita.V7.LiveRows
