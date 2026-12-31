import CryptixProofs.CertiAkita.WeightedLaterAbs
import CryptixProofs.CertiAkita.WeightedEntryFinal

/-!
# Weighted M22 markers for rounds 1 through 4

Absorptions directly carry their round numbers. For a work query the
previous absorption in the database selects the round. The lookup
uses the weighted seed and does not assume a successful unweighted
round-zero replay.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Later

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiFRI.Oracle
open scoped Classical
set_option exponentiation.threshold 384

def powInter (seed : Entry.Seed) (k : ℕ) (D : Table) (st : Digest64) (y : WhirQromY) :=
  ∃ (h : Inter.leaves k < 64) (space : Inter.count k + 60 ≤ 192), ∃ s,
    dbInterOodVal (Entry.atRound seed k) (base k) D st = some s ∧
    Inter.queryAnswer h space (Inter.badLeaves k D s) (Inter.shift k D s) y

def powFinal (seed : Entry.Seed) (D : Table) (st : Digest64) (y : WhirQromY) :=
  ∃ v, Entry.finalRes seed D st = some v ∧ Inter.terminalBad D v.s3 v.residual y

def powAt (seed : Entry.Seed) (D : Table) (st : Digest64) (r : UInt64) :=
  if r.toNat = 30 then powFinal seed D st
  else if 13 ≤ r.toNat ∧ r.toNat ≤ 25 then powInter seed ((r.toNat-7)/6) D st
  else fun _ => False

def work (seed : Entry.Seed) (D : Table) (st : Digest64) (y : WhirQromY) :=
  ∃ r prev b z, dbAbsorbInfo D st = some (r,prev,b,z) ∧ 8 < r.toNat ∧
    powAt seed D st r y

inductive Branch
  | disabled
  | absorb (r : UInt64) (s : Digest64) (b : ByteArray)
  | work (s : Digest64)

def branch (k : WhirQromX) : Branch :=
  match absorbKeyInfoOfOpt (some k) with
  | some (r,s,b) => .absorb r s b
  | none => (powKeyInfoOfOpt (some k)).elim .disabled fun v => .work v.2

def mark (seed : Entry.Seed) : Test := fun D k =>
  match branch k with
  | .disabled => fun _ => False
  | .absorb r s b => absorb seed D r s b
  | .work s => work seed D s

def Hit (seed : Entry.Seed) (D : Table) :=
  ∃ k y, D k = some y ∧ mark seed D k y

variable {seed : Entry.Seed} {D : Table} {k : WhirQromX} {y : WhirQromY}

attribute [local irreducible] Entry.finalRes dbInterOodVal dbAbsorbInfo absorbKeyInfoOfOpt
  powKeyInfoOfOpt Inter.terminalBad Inter.queryAnswer

theorem absorb_source {r : UInt64} {st : Digest64} {b : ByteArray}
    (h : branch k = .absorb r st b) : absorbKeyInfoOfOpt (some k) = some (r,st,b) := by
  unfold branch at h
  cases a : absorbKeyInfoOfOpt (some k) with
  | none => rw [a] at h;cases z : powKeyInfoOfOpt (some k) <;> rw [z] at h <;> cases h
  | some v =>
    obtain ⟨i,u,bs⟩ := v
    rw [a] at h
    cases h
    rfl

theorem work_source {st : Digest64} (h : branch k = .work st) :
    ∃ n, powKeyInfoOfOpt (some k) = some (n,st) := by
  unfold branch at h
  cases a : absorbKeyInfoOfOpt (some k) with
  | some v => obtain ⟨i,u,bs⟩ := v;rw [a] at h;cases h
  | none =>
    rw [a] at h
    cases b : powKeyInfoOfOpt (some k) with
    | none => rw [b] at h;cases h
    | some v =>
      obtain ⟨n,s⟩ := v
      rw [b] at h
      cases h
      exact ⟨n,rfl⟩

theorem classified (h : mark seed D k y) :
    (∃ r s b, absorbKeyInfoOfOpt (some k) = some (r,s,b) ∧ 9 ≤ r.toNat ∧ r.toNat ≤ 30) ∨
    (∃ n s r prev b z, powKeyInfoOfOpt (some k) = some (n,s) ∧
      dbAbsorbInfo D s = some (r,prev,b,z) ∧ 8 < r.toNat) := by
  unfold mark at h
  cases e : branch k with
  | disabled => rw [e] at h;exact False.elim h
  | absorb r s b =>
    rw [e] at h
    exact .inl ⟨r,s,b,absorb_source e,h.1,h.2.1⟩
  | work s =>
    rw [e] at h
    obtain ⟨n,key⟩ := work_source e
    obtain ⟨r,prev,b,z,read,hr,_⟩ := h
    exact .inr ⟨n,s,r,prev,b,z,key,read,hr⟩

theorem powInter_rate (seed : Entry.Seed) {j : ℕ} (lo : 1 ≤ j) (hi : j+1 < 5)
    (D : Table) (st : Digest64) : FractionLE (powInter seed j D st) budget := by
  by_cases any : ∃ y, powInter seed j D st y
  · obtain ⟨_,h,q,s,read,_⟩ := any
    refine ((Inter.combined_rate lo hi D s h q).mono_right (by unfold budget;norm_num)).mono_left ?_
    rintro _ ⟨_,_,v,read',bad⟩
    cases Option.some.inj (read.symm.trans read')
    exact bad
  · exact empty (fun y h => any ⟨y,h⟩)

theorem powFinal_rate (seed : Entry.Seed) (D : Table) (st : Digest64) :
    FractionLE (powFinal seed D st) budget := by
  by_cases any : ∃ v, Entry.finalRes seed D st = some v
  · obtain ⟨v,read⟩ := any
    refine ((Inter.terminal_rate D v.s3 v.residual).mono_right
      (by unfold budget;norm_num)).mono_left ?_
    rintro _ ⟨u,h,bad⟩
    cases Option.some.inj (read.symm.trans h)
    exact bad
  · exact empty fun _ ⟨v,h,_⟩ => any ⟨v,h⟩

theorem work_rate (seed : Entry.Seed) (D : Table) (st : Digest64) :
    FractionLE (work seed D st) budget := by
  by_cases any : ∃ y, work seed D st y
  · obtain ⟨_,r,prev,b,z,key,_,_⟩ := any
    have atKey : FractionLE (powAt seed D st r) budget := by
      unfold powAt
      split
      · exact powFinal_rate ..
      split
      · exact powInter_rate seed (by omega) (by omega) D st
      · exact empty (fun _ h => h)
    refine atKey.mono_left ?_
    rintro _ ⟨r',prev',b',z',key',_,bad⟩
    have eq := (Prod.mk.inj (Option.some.inj (key.symm.trans key'))).1
    rw [eq];exact bad
  · exact empty (fun y h => any ⟨y,h⟩)

theorem rate (seed : Entry.Seed) (D : Table) (k : WhirQromX) :
    FractionLE (mark seed D k) ((3/4:ℝ)/2^259) := by
  unfold mark
  cases branch k with
  | disabled => exact empty (fun _ h => h)
  | absorb r s b => exact absorb_rate ..
  | work s => exact work_rate ..

end Cryptix.CertiAkita.BlindedHop.Weighted.Later
