import CryptixProofs.CertiAkita.V7PhysicalFirst

/-!
# Exact ordered squeeze trace

The number of fresh blocks is computed from the actual word reads,
including rejected words, and the unused part of the initial buffer.
A single nonempty absorption resets that buffer and the counter. Every
entry records its actual input and the answer used by the reader.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open HonestRunOracle V7Sample
open OracleReplay (trace)

variable {α : Type} {n : ℕ} {c : V7Challenger}
  {r : Rd (Option α)} (H : Hash)

def sequence (c : V7Challenger) (n : ℕ) : List (Key × Digest64) :=
  List.ofFn fun i : Fin n => (squeezeKey c i.val,H (squeezeKey c i.val))

def needed (c : V7Challenger) (n : ℕ) := (n - (c.outWords.size - c.outPos) + 7) / 8

theorem sequence_len (c : V7Challenger) (n : ℕ) : (sequence H c n).length = n :=
  List.length_ofFn

theorem sequence_keys (c : V7Challenger) (fit : n ≤ 2^64) :
    ((sequence H c n).map Prod.fst).Nodup := by
  rw [sequence,List.map_ofFn,List.nodup_ofFn]
  exact squeeze_injective c fit

private theorem increment (s : V7Challenger) (words : Array UInt64) (pos i : ℕ) :
    squeezeKey {s with squeezeCtr := s.squeezeCtr + 1, outWords := words, outPos := pos} i =
      squeezeKey s (i+1) := by
  simp only [squeezeKey,Nat.toUInt64_eq,UInt64.ofNat_add,UInt64.add_assoc]
  rw [UInt64.add_comm 1]
  rfl

private theorem take_trace (c : V7Challenger) (n : ℕ) :
    let v := ((take c).run H).1
    trace H (take c) ++ sequence H v (needed v n) = sequence H c (needed c (n+1)) := by
  unfold take
  split
  · next available =>
    let t := {c with outPos := c.outPos+1}
    have eq : needed c (n+1) = needed t n := by unfold needed;dsimp only [t];omega
    rw [eq]
    rfl
  · next empty =>
    let ws := digest64Words (H (squeezeKey c 0))
    let t := {c with squeezeCtr := c.squeezeCtr+1, outWords := ws, outPos := 1}
    have eq : needed c (n+1) = needed t n + 1 := by
      have size : t.outWords.size = 8 := rfl
      have pos : t.outPos = 1 := rfl
      rw [needed,needed,size,pos]
      omega
    change [(squeezeKey c 0,H (squeezeKey c 0))] ++ sequence H t (needed t n) = _
    rw [eq,sequence,sequence,List.ofFn_succ]
    simp only [t,increment,Fin.val_zero,Fin.val_succ,List.cons_append,List.nil_append]

private theorem after_take (h : c.pending.size = 0) :
    ((take c).run H).1.pending.size = 0 := by
  unfold take
  split <;> exact h

private theorem after_flush (c : V7Challenger) : ((flush c).run H).pending.size = 0 := by
  unfold flush
  split
  · exact beq_iff_eq.mp ‹_›
  · rfl

/-- Actual word consumption in the oracle execution. -/
def consumed : Rd (Option α) → V7Challenger → ℕ
  | .done _,_ => 0
  | .read k,c =>
    let v := (word c).run H
    consumed (k v.2) v.1 + 1
  | .absorb _ _,_ => 0

theorem consumed_eq (h : Within n r) (tags : Tagged c) :
    consumed concrete r c = V7Duplex.reads r c := by
  induction h generalizing c with
  | done => rfl
  | read k ih =>
    rw [consumed,word_eq tags,V7Duplex.reads]
    exact congrArg Nat.succ (ih _ tags.word)

private theorem cleared (h : Within n r) (clear : c.pending.size = 0) :
    trace H (scan r c) = sequence H c (needed c (consumed H r c)) := by
  induction h generalizing c with
  | done =>
    have zero : needed c 0 = 0 := by unfold needed;omega
    rw [consumed,zero]
    rfl
  | read k ih =>
    have step : word c = take c := by
      rw [word,flush,ite_eq_left (beq_iff_eq.mpr clear),pure_bind]
    rw [scan,OracleReplay.trace_bind,consumed,step]
    dsimp only
    rw [ih _ (after_take H clear)]
    exact take_trace H c _

/-- Start a read with an arbitrary pending message. -/
theorem scan_trace {k : UInt64 → Rd (Option α)} (h : ∀ w, Within n (k w)) (c : V7Challenger) :
    let u := (flush c).run H
    trace H (scan (.read k) c) =
      trace H (flush c) ++ sequence H u (needed u (consumed H (.read k) c)) := by
  rw [scan,OracleReplay.trace_bind,consumed,word,OracleReplay.trace_bind,run_bind,List.append_assoc]
  dsimp only
  rw [cleared H (h _) (after_take H (after_flush H c))]
  exact congrArg (trace H (flush c) ++ ·) (take_trace H _ _)

theorem consumed_le (h : Within n r) (c : V7Challenger) : consumed H r c ≤ n := by
  induction h generalizing c with
  | done => exact Nat.zero_le _
  | read k ih => exact Nat.succ_le_succ (ih _ _)

theorem full_extension (c : V7Challenger) :
    let u := (flush c).run H
    trace H (extensionCall c) = trace H (flush c) ++
      sequence H u (needed u (consumed H (extension 64) c)) := by
  obtain ⟨k,e⟩ : ∃ f, extension 64 = Rd.read f := by
    unfold extension
    rw [show (64:ℕ) = 63+1 from rfl,rejRd]
    exact ⟨_,rfl⟩
  have bound := V7Sample.extension_bound 64
  rw [e] at bound
  rw [extensionCall,e]
  cases bound with
  | read h => exact scan_trace H h c

theorem flushed_extension (tags : Tagged c) (pending : c.pending.size ≠ 0) :
    trace concrete (extensionCall c) =
      (absorbKey c,concrete (absorbKey c)) ::
        sequence concrete c.flushIfPending ((V7Duplex.used c + 7)/8) := by
  have clear : c.flushIfPending.outWords.size = 0 := by
    rw [V7Challenger.flushIfPending,ite_eq_right (by simpa using pending)]
    rfl
  rw [full_extension,flush_eq tags,consumed_eq (V7Sample.extension_bound 64) tags,flush_trace]
  simp only [needed,clear,Nat.zero_sub,Nat.sub_zero,beq_false_of_ne pending,
    Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,V7Duplex.used]

variable (sys : Sys) (vk : Digest64) (a : V7Duplex.Attempt)

def firstCount :=
  (V7Duplex.used (firstInput concrete sys vk a).inner + 7)/8

theorem first_count_bounds : 1 ≤ firstCount sys vk a ∧ firstCount sys vk a ≤ 40 := by
  have bounds := V7Duplex.used_bounds (firstInput concrete sys vk a).inner
  unfold firstCount
  omega

theorem first_block (i : ℕ) :
    squeezeKey (firstInput concrete sys vk a).inner.flushIfPending i =
      .squeeze 1 (concrete (firstKey sys vk a)) i.toUInt64 := by
  have pending := first_nonempty concrete vk sys a
  obtain ⟨ctr,round⟩ := reset pending
  have tags := first_valid concrete vk sys a
  rw [squeezeKey,ctr,round,(first_data concrete vk sys a).2.2.1,reset_state tags pending,
    nextKey_eq,firstKey,UInt64.zero_add,UInt64.zero_add]

/-- Every call used to draw z₀, in execution order. The length of this
trace includes the seed and the entire preamble absorption. -/
theorem full_first_trace :
    let k := initKey (v7BatchSeedBytes 0 sys.fri)
    let r := firstKey sys vk a
    trace concrete (firstProgram sys vk a) =
      (k,concrete k) :: (r,concrete r) :: List.ofFn
        (fun i : Fin (firstCount sys vk a) =>
          let key := Key.squeeze 1 (concrete r) i.val.toUInt64
          (key,concrete key)) := by
  rw [firstProgram,OracleReplay.trace_bind,staged_eq,OracleReplay.trace_bind,
    flushed_extension (first_valid concrete vk sys a) (first_nonempty concrete vk sys a)]
  simp only [seedCall,trace,List.append_nil,List.cons_append,List.nil_append,sequence,
    first_block,nextKey_eq,firstKey,firstCount]

end Cryptix.CertiAkita.V7.Physical
