import CryptixProofs.CertiAkita.V7PhysicalSequence

/-!
# Exact message cap for the first stage-1 draw

This criterion is uniform in the physical hash table. There are no
extra padding or block allocation premises on the first draw. After
the 161-byte seed and the complete preamble absorption, all other
payloads have length 80, regardless of the rejection pattern.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open V7Duplex (Attempt)
open V7Sample
open OracleReplay (trace)

variable (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt)

/-- Addresses in the actual program, even when it is run against a
table other than the concrete BLAKE2b function. -/
theorem keys_first :
    let k := initKey (v7BatchSeedBytes 0 sys.fri)
    let r := nextKey H sys vk a
    let v := (flush (firstInput H sys vk a).inner).run H
    ∃ n, n ≤ 40 ∧ (trace H (firstProgram sys vk a)).map Prod.fst =
      k :: r :: List.ofFn (fun i : Fin n => squeezeKey v i.val) := by
  let c := (firstInput H sys vk a).inner
  let n := consumed H (extension 64) c
  let v := (flush c).run H
  have bound : n ≤ 320 := consumed_le H (V7Sample.extension_bound 64) c
  have fits : needed v n ≤ 40 := by unfold needed;omega
  refine ⟨needed v n,fits,?_⟩
  rw [firstProgram,OracleReplay.trace_bind,staged_eq,OracleReplay.trace_bind,
    full_extension,flush_trace]
  simp only [beq_false_of_ne (first_nonempty H vk sys a),Bool.false_eq_true,ite_false,
    nextKey_eq,seedCall,trace,List.append_nil,List.cons_append,List.nil_append,List.map_cons,
    sequence,List.map_ofFn,Function.comp_def]
  rfl

theorem first_distinct : ((trace H (firstProgram sys vk a)).map Prod.fst).Nodup := by
  obtain ⟨n,cap,eq⟩ := keys_first H sys vk a
  rw [eq,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,List.nodup_ofFn.mpr (squeeze_injective _ (cap.trans (by decide)))⟩
  · simp only [List.mem_cons,List.mem_ofFn,initKey,nextKey,squeezeKey,Key.absorb.injEq,
      reduceCtorEq,exists_false,or_false]
    rintro ⟨h,_⟩
    contradiction
  · simp only [List.mem_ofFn,nextKey,squeezeKey,reduceCtorEq,exists_false,not_false_eq_true]

theorem first_fits {cap : ℕ} (large : 161 ≤ cap) :
    (∀ k y, (k,y) ∈ trace H (firstProgram sys vk a) → (initialized k).2.size ≤ cap) ↔
    160 + (bytes (batchFirstMessage sys a.batch.preamble)).size ≤ cap := by
  obtain ⟨n,_,eq⟩ := keys_first H sys vk a
  have member (k : Key) :
      k ∈ (trace H (firstProgram sys vk a)).map Prod.fst ↔
      ∃ y, (k,y) ∈ trace H (firstProgram sys vk a) := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨u,y⟩,mem,hu⟩
      change u = k at hu
      exact ⟨y,hu ▸ mem⟩
    · rintro ⟨y,m⟩
      exact ⟨(k,y),m,rfl⟩
  have size : (initialized (nextKey H sys vk a)).2.size =
      160 + (bytes (batchFirstMessage sys a.batch.preamble)).size := by
    rw [initialized,nextKey]
    dsimp only
    rw [absorb_size,firstPending,ByteArray.size_append,header_size,←Nat.add_assoc]
  rw [←size]
  constructor
  · intro h
    obtain ⟨y,mem⟩ := (member (nextKey H sys vk a)).mp (by rw [eq];simp)
    exact h _ y mem
  · intro bound k y mem
    have key := (member k).mpr ⟨y,mem⟩
    rw [eq,List.mem_cons,List.mem_cons,List.mem_ofFn] at key
    rcases key with rfl | rfl | ⟨i,rfl⟩
    · exact (init_size _ _).trans_le large
    · exact bound
    · exact (squeeze_size ..).trans_le (by omega)

end Cryptix.CertiAkita.V7.Physical
