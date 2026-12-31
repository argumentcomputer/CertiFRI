import CryptixProofs.CertiAkita.V7PhysicalWindow

/-!
# Position in a physical v7 squeeze stream

A live cached word must belong to the previous counter block. The
counter already points at the next block, including when it has
wrapped to zero. A pending absorption discards the cache. The cursor
below uses an unbounded relative word index and a modular block index.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air

variable (H : Hash)

/-- Only the part of the cache that can actually be read is constrained. -/
def Buffered (c : V7Challenger) : Prop :=
  c.pending.size = 0 → c.outPos < c.outWords.size →
    c.outWords = digest64Words (H (.squeeze c.round c.state (c.squeezeCtr - 1)))

/-- Block containing relative word n, at a fixed starting counter. -/
def chunk (r : UInt64) (d : Digest64) (i : UInt64) (n : ℕ) : Array UInt64 :=
  digest64Words (H (.squeeze r d (i+(n/8).toUInt64)))

structure Cursor (r : UInt64) (d : Digest64) (i : UInt64) (n : ℕ)
    (c : V7Challenger) : Prop where
  pending : c.pending.size = 0
  round : c.round = r
  state : c.state = d
  available :
    (c.outWords.size ≤ c.outPos ∧ n%8 = 0 ∧ c.squeezeCtr = i+(n/8).toUInt64) ∨
    (c.outWords = chunk H r d i n ∧ c.outPos = n%8 ∧ c.squeezeCtr = i+(n/8).toUInt64+1)

variable {H} {r : UInt64} {d : Digest64} {i : UInt64} {n : ℕ} {c : V7Challenger}

theorem clear_flush (h : c.pending.size = 0) : (flush c).run H = c := by
  rw [flush,ite_eq_left (beq_iff_eq.mpr h),run_pure]

theorem clear_after_flush (H : Hash) (c : V7Challenger) :
    ((flush c).run H).pending.size = 0 := by
  unfold flush
  split
  · exact beq_iff_eq.mp ‹_›
  · rfl

theorem Buffered.flush (h : Buffered H c) : Buffered H ((Physical.flush c).run H) := by
  by_cases present : c.pending.size = 0
  · rw [clear_flush present]
    exact h
  · rw [Physical.flush,ite_eq_right (by simpa using present)]
    intro _ available
    exact (Nat.not_lt_zero _ available).elim

theorem Buffered.begin (h : Buffered H c) :
    ∃ (r : UInt64) (d : Digest64) (i : UInt64) (j : Fin 8),
      Cursor H r d i j.val ((Physical.flush c).run H) := by
  let t := (Physical.flush c).run H
  have clear : t.pending.size = 0 := clear_after_flush ..
  by_cases live : t.outPos < t.outWords.size
  · have saved := h.flush clear live
    have size : t.outWords.size = 8 := by rw [saved];rfl
    have fits := live.trans_eq size
    refine ⟨t.round,t.state,t.squeezeCtr-1,⟨t.outPos,fits⟩,clear,rfl,rfl,.inr ?_⟩
    change t.outWords = chunk H _ _ _ t.outPos ∧ t.outPos = t.outPos % 8 ∧
      t.squeezeCtr = t.squeezeCtr-1+(t.outPos/8).toUInt64+1
    rw [chunk,Nat.div_eq_of_lt fits,Nat.mod_eq_of_lt fits,
      show (0:ℕ).toUInt64 = (0:UInt64) from rfl,UInt64.add_zero,UInt64.sub_add_cancel]
    exact ⟨saved,rfl,rfl⟩
  · refine ⟨t.round,t.state,t.squeezeCtr,0,clear,rfl,rfl,.inl ⟨Nat.le_of_not_lt live,rfl,?_⟩⟩
    exact (UInt64.add_zero _).symm

theorem read_flushed (H : Hash) (c : V7Challenger) :
    (word ((flush c).run H)).run H = (word c).run H := by
  rw [word,word,run_bind,run_bind,clear_flush (clear_after_flush H c)]

/-- One physical read produces exactly this word and keeps the same
block, with the cursor advanced by one, in the buffer. -/
theorem Cursor.read (h : Cursor H r d i n c) :
    let v := (word c).run H
    v.2 = (chunk H r d i n).getD (n%8) 0 ∧
    v.1.pending.size = 0 ∧ v.1.round = r ∧ v.1.state = d ∧
    v.1.outWords = chunk H r d i n ∧ v.1.outPos = n%8+1 ∧
    v.1.squeezeCtr = i+(n/8).toUInt64+1 := by
  rw [word,run_bind,clear_flush h.pending,take]
  rcases h.available with ⟨empty,atZero,counter⟩ | ⟨actual,offset,counter⟩
  · have key : squeezeKey c 0 = .squeeze r d (i+(n/8).toUInt64) := by
      rw [squeezeKey,h.round,h.state,counter,show (0:ℕ).toUInt64 = (0:UInt64) from rfl,
        UInt64.add_zero]
    rw [dite_eq_right (Nat.not_lt.mpr empty)]
    simp only [refill,run_queryBind,run_pure,key,chunk,atZero,h.pending,h.round,h.state,counter]
    simp only [true_and]
  · have sz : c.outWords.size = 8 := by rw [actual];rfl
    have available : c.outPos < c.outWords.size := by omega
    rw [dite_eq_left available,run_pure]
    dsimp only
    refine ⟨?_,h.pending,h.round,h.state,actual,congrArg Nat.succ offset,counter⟩
    rw [Array.getElem_eq_getD (fallback := 0),actual,offset]

theorem Cursor.next (h : Cursor H r d i n c) :
    Cursor H r d i (n+1) ((word c).run H).1 := by
  obtain ⟨_,clear,round,state,stored,offset,counter⟩ := h.read
  refine ⟨clear,round,state,?_⟩
  by_cases final : n%8 = 7
  · have eq : (n+1)/8 = n/8+1 := by omega
    refine .inl ⟨?_,by omega,?_⟩
    · rw [stored,offset,final]
      exact Nat.le_refl 8
    · rw [counter,eq,Nat.toUInt64_eq,Nat.toUInt64_eq,UInt64.ofNat_add,UInt64.add_assoc]
      rfl
  · have eq : (n+1)/8 = n/8 := by omega
    refine .inr ⟨?_,by omega,?_⟩
    · rw [stored,chunk,chunk,eq]
    · rw [counter,eq]

theorem Buffered.word (h : Buffered H c) : Buffered H ((Physical.word c).run H).1 := by
  obtain ⟨r,d,i,j,cur⟩ := h.begin
  have read := cur.read
  rw [read_flushed] at read
  obtain ⟨_,_,round,state,saved,_,counter⟩ := read
  intro _ _
  rw [saved,round,state,counter,UInt64.add_sub_cancel]
  rfl

end Cryptix.CertiAkita.V7.Physical
