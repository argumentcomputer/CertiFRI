import CryptixProofs.CertiAkita.V7DrawLabelBounds

/-!
# Matching a recovered preamble to an independent claim encoding

This optional reader checks the raw length-prefixed public claims.
The one-shard, field ranges, fixed-trace activity and row budgets all
refer to the recovered header. Acceptance of either proof body and
the choice of the predecessor state remain separate.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

open Physical (Hash payload nextKey firstCap)
open Cryptix.CertiWHIR.Hop3Air (v7BatchClaims verifyBatchV7Core)
open V7Duplex (Attempt)

def scope (p : Pre) := encodeClaims (p.headers.foldl (fun acc h => acc ++ h.claims) #[])

def shape (sys : Sys) (b : BatchBounds) (p : Pre) :=
  Admissible.preambleCoveredOk b p && p.headers.all fun h =>
    h.active.size == sys.circuits.size &&
    h.logDegrees.size == (activeIndices h.active).length &&
    h.logDegrees.all fun n => decide (n ≤ sys.maxLogDegree)

def allowed (sys : Sys) (b : BatchBounds) (expected : ByteArray) (p : Pre) :=
  p.headers.size == 1 && shape sys b p && Admissible.fixedActiveOk sys p &&
    Admissible.rowBudgetOk sys b p && scope p == expected

def policy? (sys : Sys) (b : BatchBounds) (vk : Digest64)
    (expected : ByteArray) (k : Physical.Key) : Option Pre :=
  if (payload k).size ≤ firstCap sys b then (readKey? sys vk k).filter (allowed sys b expected)
  else none

variable {sys : Sys} {b : BatchBounds} {vk : Digest64} {p : Pre} {k : Physical.Key}
    {expected : ByteArray}

private theorem log_iff (xs : Array ℕ) (cap : ℕ) :
    (∀ n ∈ xs, n ≤ cap) ↔ ∀ i, xs.getD i 0 ≤ cap := by
  constructor
  · intro bound i
    by_cases lt : i < xs.size
    · rw [← Array.getElem_eq_getD (h := lt)]
      exact bound _ (Array.getElem_mem _)
    · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]
      exact Nat.zero_le _
  · intro bound n mem
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
    rw [Array.getElem_eq_getD 0]
    exact bound i

theorem shape_iff : shape sys b p = true ↔ PreOk sys b.toBounds p := by
  simp only [shape,Admissible.preambleCoveredOk,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Array.all_eq_true_iff_forall_mem,log_iff]
  constructor
  · rintro ⟨⟨⟨⟨shards,cs⟩,msgs⟩,len⟩,dims⟩
    refine ⟨shards,?_,msgs,len⟩
    intro h mem
    obtain ⟨⟨active,logs⟩,bound⟩ := dims h mem
    exact ⟨active,logs,bound,(cs h mem).1,(cs h mem).2⟩
  · intro v
    exact ⟨⟨⟨⟨v.shards,fun h mem => ⟨(v.header h mem).claims,(v.header h mem).claim_len⟩⟩,
      v.messages⟩,v.message_len⟩,fun h mem =>
        ⟨⟨(v.header h mem).active,(v.header h mem).logDegrees⟩,(v.header h mem).logDegree_le⟩⟩

theorem allowed_iff :
    allowed sys b expected p = true ↔ p.headers.size = 1 ∧ PreOk sys b.toBounds p ∧
      Admissible.fixedActiveOk sys p = true ∧ Admissible.rowBudgetOk sys b p = true ∧
      scope p = expected := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq,shape_iff,and_assoc]

theorem policy_iff (small : Admissible.boundsMax sys b < Goldilocks.order) :
    policy? sys b vk expected k = some p ↔
      (∃ previous, k = .absorb 1 previous (pending sys vk p)) ∧
      p.headers.size = 1 ∧ PreOk sys b.toBounds p ∧
      Admissible.fixedActiveOk sys p = true ∧ Admissible.rowBudgetOk sys b p = true ∧
      scope p = expected := by
  constructor
  · intro h
    unfold policy? at h
    split at h
    · obtain ⟨read,pass⟩ := Option.filter_eq_some_iff.mp h
      exact ⟨key_canonical read,allowed_iff.mp pass⟩
    · cases h
  · rintro ⟨⟨prior,rfl⟩,one,valid,checks⟩
    have fits : (payload (.absorb 1 prior (pending sys vk p))).size ≤ firstCap sys b := by
      rw [Physical.absorb_size]
      exact pending_bound vk valid
    rw [policy?,ite_eq_left fits,Option.filter_eq_some_iff]
    exact ⟨read_key vk prior (of_pre small valid one),allowed_iff.mpr ⟨one,valid,checks⟩⟩

theorem recover_policy (H : Hash) (vk : Digest64) (a : Attempt)
    (key : FixedKey.check sys b = true) (valid : PreOk sys b.toBounds a.batch.preamble)
    (one : a.batch.preamble.headers.size = 1)
    (active : Admissible.fixedActiveOk sys a.batch.preamble = true)
    (rows : Admissible.rowBudgetOk sys b a.batch.preamble = true)
    (claim : encodeClaims (v7BatchClaims a) = expected) :
    policy? sys b vk expected (nextKey H sys vk a) = some a.batch.preamble :=
  (policy_iff ((FixedKey.check_iff ..).mp key).2.2).mpr
    ⟨⟨_,rfl⟩,one,valid,active,rows,claim⟩

theorem policy_receipt (H : Hash) {cs : Array (Array Goldilocks)} {a : Attempt}
    (receipt : Profile.Receipt sys b vk cs a) (key : FixedKey.check (Profile.capped sys) b = true) :
    policy? (Profile.capped sys) b vk (encodeClaims cs) (nextKey H (Profile.capped sys) vk a) =
      some a.batch.preamble := by
  have ok := receipt.body
  simp only [verifyBatchV7Core,Bool.and_eq_true] at ok
  exact recover_policy H vk a key (pre_ok receipt) receipt.one ok.1.1.1.2 receipt.rows
    (congrArg encodeClaims receipt.values)

end Cryptix.CertiAkita.V7.DrawLabel
