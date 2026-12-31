import CryptixProofs.CertiAkita.V7LookupDrawRound

/-!
# Physical v7 query words and the final absorption

A 28-bit proof of work costs a complete raw word. Each subsequent
index consumes its own word, even at width zero. The final polynomial,
arities and witness are appended before one flush. The equations are
pointwise in the supplied physical hash table.
-/

namespace Cryptix.CertiAkita.V7.Tail.Words

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle OracleComp
open Physical (Hash State word rawWord bytes)

variable (H : Hash) (s : State) (arities : List ℕ) (poly : Array GoldilocksExt5)
  (w : Goldilocks)

def staged := (Physical.challenger H).observeAll s (finalMessageMulti arities poly)

def entry := (staged H s arities poly).inner.observeBase w

def pending := s.inner.pending ++ (bytes (finalMessageMulti arities poly) ++
  Physical.observed (.base w))

def key : Physical.Key := .absorb (s.inner.round+1) s.inner.state (pending s arities poly w)

def counter (r : UInt64) (d : Digest64) (k : ℕ) :=
  (digest64Words (H (.squeeze r d (k/8).toUInt64))).getD (k%8) 0

def result (height n : ℕ) : Bool × List ℕ :=
  let ch := Physical.challenger H
  let pow := ch.checkWitness (staged H s arities poly) 28 w
  (pow.1,ch.sampleIndices height n pow.2)

theorem pending_ne : (pending s arities poly w).size ≠ 0 := by
  rw [pending,ByteArray.size_append,ByteArray.size_append,Physical.observed]
  simp only [Goldilocks.pushBytes,ByteArray.size_push,ByteArray.size_empty]
  omega

theorem ready (live : s.ok = true) : (staged H s arities poly).ok = true := by
  rw [staged,Physical.observations_eq,V7Duplex.observe_all_ok,live]

theorem entry_eq (live : s.ok = true) :
    let z := entry H s arities poly w
    z.pending = pending s arities poly w ∧ z.state = s.inner.state ∧ z.round = s.inner.round := by
  have msg := Physical.accumulated live (finalMessageMulti arities poly)
  rw [←Physical.observations_eq H] at msg
  obtain ⟨m,d,r,_⟩ := msg
  simp only [entry,staged,V7Challenger.observeBase,V7Challenger.observeBytes,m,d,r,pending,
    Physical.observed,ByteArray.append_assoc]
  simp only [true_and]

theorem key_eq (live : s.ok = true) :
    Physical.absorbKey (entry H s arities poly w) = key s arities poly w := by
  obtain ⟨m,d,r⟩ := entry_eq H s arities poly w live
  rw [Physical.absorbKey,r,d,m,key]

theorem flush_eq (live : s.ok = true) :
    let z := entry H s arities poly w
    (Physical.flush z).run H =
      { z with
        state := H (key s arities poly w), round := s.inner.round+1, pending := ByteArray.empty
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
  have full : (entry H s arities poly w).pending.size ≠ 0 := by
    rw [(entry_eq H s arities poly w live).1]
    exact pending_ne s arities poly w
  dsimp only
  rw [Physical.flush,beq_false_of_ne full,ite_eq_right (by decide),run_queryBind,
    run_pure,key_eq H s arities poly w live,(entry_eq H s arities poly w live).2.2]

theorem cursor (live : s.ok = true) :
    Physical.Cursor H (s.inner.round+1) (H (key s arities poly w)) 0 0
      ((Physical.flush (entry H s arities poly w)).run H) := by
  rw [flush_eq H s arities poly w live]
  exact ⟨rfl,rfl,rfl,.inl ⟨Nat.zero_le 8,rfl,rfl⟩⟩

theorem counter_eq (live : s.ok = true) (k : ℕ) :
    rawWord H k (entry H s arities poly w) =
      counter H (s.inner.round+1) (H (key s arities poly w)) k := by
  rw [←Physical.raw_flush H k,(cursor H s arities poly w live).word_eq,Physical.chunk,
    Nat.zero_add,UInt64.zero_add,counter]

private theorem low_value (v : V7Challenger × UInt64) {b : ℕ} (width : b ≤ 32) :
    (Physical.low v b).1 = v.2.toNat % 2^b := by
  let z : V7Challenger := {v.1 with pending := ByteArray.empty, outWords := #[v.2], outPos := 0}
  have sample : z.sampleU64.2 = v.2 := rfl
  have masked := (V7Sample.sample_bits z width).2
  unfold V7Challenger.sampleBits at masked
  simp only [sample] at masked
  unfold Physical.low
  dsimp only
  split_ifs at masked ⊢ <;> exact masked

theorem bits {s : State} (live : s.ok = true) {b : ℕ} (width : b ≤ 32) :
    (Physical.challenger H).sampleBits s b =
      (((word s.inner).run H).2.toNat % 2^b,⟨((word s.inner).run H).1,true⟩) := by
  simp only [Physical.challenger,live,Bool.not_true,Bool.false_eq_true,ite_false]
  exact Prod.ext (low_value _ width) rfl

theorem indices {s : State} (live : s.ok = true) {b : ℕ} (width : b ≤ 32) (n : ℕ) :
    (Physical.challenger H).sampleIndices b n s =
      List.ofFn fun j : Fin n => (rawWord H j.val s.inner).toNat % 2^b := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Challenger.sampleIndices,bits H live width,List.ofFn_succ]
    dsimp only
    rw [ih rfl]
    rfl

theorem grind (live : s.ok = true) :
    let z := entry H s arities poly w
    (Physical.challenger H).checkWitness (staged H s arities poly) 28 w =
      (((rawWord H 0 z).toNat % 2^28 == 0),⟨((word z).run H).1,true⟩) := by
  have good : (Physical.challenger H).ok (staged H s arities poly) = true :=
    ready H s arities poly live
  rw [Challenger.checkWitness,good,Bool.not_true,ite_eq_right (by decide),ite_eq_right (by decide),
    Physical.observe_eq,V7Duplex.observe_witness (ready H s arities poly live)]
  dsimp only
  rw [bits H rfl (by decide : 28 ≤ 32)]
  rfl

theorem result_eq (live : s.ok = true) {height : ℕ} (width : height ≤ 32) (n : ℕ) :
    let u := counter H (s.inner.round+1) (H (key s arities poly w))
    result H s arities poly w height n =
      ((u 0).toNat % 2^28 == 0,List.ofFn fun j : Fin n => (u (j.val+1)).toNat % 2^height) := by
  dsimp only [result]
  rw [grind H s arities poly w live]
  dsimp only
  rw [indices H rfl width,counter_eq H s arities poly w live]
  refine Prod.ext rfl (congrArg List.ofFn ?_)
  funext j
  rw [←counter_eq H s arities poly w live (j.val+1)]
  rfl

end Cryptix.CertiAkita.V7.Tail.Words
