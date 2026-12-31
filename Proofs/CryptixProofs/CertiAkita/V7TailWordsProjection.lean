import CryptixProofs.CertiAkita.V7TailWordsProgram
import CryptixProofs.CertiAkita.V7TailBalancedBase

/-!
# Dynamic 187-query projection and exact physical trace

A positive PoW request and 187 indices consume words 0 through 187 of
24 consecutive 512-bit digests. The final four words stay in the last
buffer. The stream below is computed from a single physical table. Its
joint distribution with other uses of the table is left unrestricted.
-/

namespace Cryptix.CertiAkita.V7.Tail.Words

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle OracleComp
open Physical (Hash State word rawWord bytes)
open Cryptix.CertiBlake2b.P3Bridge
open Qrom.Chain (Row)
open OracleReplay (trace)

def row (H : Hash) (r : UInt64) (d : Digest64) : Row 23 :=
  fun j => ofP3Digest (H (.squeeze r d j.val.toUInt64))

theorem row_word (H : Hash) (r : UInt64) (d : Digest64) (i : Fin 192) :
    Tail.word (row H r d) i = counter H r d i.val := by
  rw [Tail.word,V7Sample.words,Function.comp_apply,row,toP3Digest_ofP3Digest]
  rfl

theorem ignore_padding (height : ℕ) {u v : Row 23}
    (same : ∀ k : Fin 192, k.val < 188 → Tail.word u k = Tail.word v k) :
    projection height u = projection height v := by
  refine Prod.ext ?_ ?_
  · apply Fin.ext
    rw [projection_fst,projection_fst,same 0 (by decide)]
  · funext i
    apply Fin.ext
    rw [projection_snd,projection_snd,wordAt,wordAt,same (index i) (index_end i)]

variable (H : Hash) (s : State) (arities : List ℕ) (poly : Array GoldilocksExt5)
  (w : Goldilocks)

def actualRow := row H (s.inner.round+1) (H (key s arities poly w))

theorem projected (live : s.ok = true) {height : ℕ} (width : height ≤ 32) :
    let v := projection height (actualRow H s arities poly w)
    result H s arities poly w height 187 =
      (v.1.val == 0,List.ofFn fun i => (v.2 i).val) := by
  rw [result_eq H s arities poly w live width]
  dsimp only [actualRow]
  simp only [projection_fst,projection_snd,wordAt,row_word,index,Fin.val_zero]

theorem program_eq (live : s.ok = true) {height : ℕ} (width : height ≤ 32) (n : ℕ) :
    let z := entry H s arities poly w
    (program z height n).run H =
      (after H (n+1) z,some (result H s arities poly w height n)) := by
  dsimp only
  rw [run,result_eq H s arities poly w live width]
  simp only [counter_eq H s arities poly w live]

theorem program_projection (live : s.ok = true) {height : ℕ} (width : height ≤ 32) :
    let z := entry H s arities poly w
    let v := projection height (actualRow H s arities poly w)
    (program z height 187).run H =
      (after H 188 z,some (v.1.val == 0,List.ofFn fun i => (v.2 i).val)) := by
  dsimp only
  rw [program_eq H s arities poly w live width,projected H s arities poly w live width]

theorem program_trace (live : s.ok = true) (height n : ℕ) :
    let k := key s arities poly w
    trace H (program (entry H s arities poly w) height n) =
      (k,H k) :: List.ofFn fun i : Fin ((n+8)/8) =>
        let q := Physical.Key.squeeze (s.inner.round+1) (H k) i.val.toUInt64
        (q,H q) := by
  have full : (entry H s arities poly w).pending.size ≠ 0 := by
    rw [(entry_eq H s arities poly w live).1]
    exact pending_ne s arities poly w
  rw [trace_eq,Physical.flush_trace,beq_false_of_ne full,ite_eq_right (by decide),
    key_eq H s arities poly w live,flush_eq H s arities poly w live]
  simp only [Physical.sequence,Physical.needed,Physical.squeezeKey,List.cons_append,
    List.nil_append,Array.size_empty,Nat.zero_sub,Nat.sub_zero,UInt64.zero_add]
  rfl

theorem dynamic_trace (live : s.ok = true) (height : ℕ) :
    let k := key s arities poly w
    trace H (program (entry H s arities poly w) height 187) =
      (k,H k) :: List.ofFn fun i : Fin 24 =>
        let q := Physical.Key.squeeze (s.inner.round+1) (H k) i.val.toUInt64
        (q,H q) :=
  program_trace H s arities poly w live height 187

theorem dynamic_length (live : s.ok = true) (height : ℕ) :
    (trace H (program (entry H s arities poly w) height 187)).length = 25 := by
  rw [dynamic_trace H s arities poly w live,List.length_cons,List.length_ofFn]

theorem dynamic_bound (height : ℕ) :
    (program (entry H s arities poly w) height 187).QueryBound 25 :=
  bound _ _ 187

theorem dynamic_end (live : s.ok = true) :
    let v := after H 188 (entry H s arities poly w)
    v.pending.size = 0 ∧ v.round = s.inner.round+1 ∧ v.state = H (key s arities poly w) ∧
      v.outWords = digest64Words (H (.squeeze v.round v.state 23)) ∧
      v.outPos = 4 ∧ v.squeezeCtr = 24 ∧ v.outWords.size-v.outPos = 4 := by
  obtain ⟨clear,r,d,ws,idx,ctr⟩ := after_data H (cursor H s arities poly w live) 187
  refine ⟨clear,r,d,?_,idx,ctr,?_⟩
  · rw [r,d]
    exact ws
  · rw [ws,idx]
    rfl

theorem bit_accounting {height : ℕ} (width : height ≤ 32) :
    28+187*height ≤ 6012 ∧
    28+187*height + ((64-28)+187*(64-height)) + 4*64 = 24*512 := by
  omega

end Cryptix.CertiAkita.V7.Tail.Words
