import CryptixProofs.CertiAkita.V7DuplexTyped

/-!
# Observations, proof of work and index requests

A real observation discards unused words. Positive grinding observes
the witness, consumes one word, and checks its low bits. The subsequent
indices use consecutive words. At zero difficulty the generic batch
check neither observes the witness nor consumes a word.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiWHIR.Hop3Air
open V7Sample
open Cryptix.CertiFRI.Exec.Stark
variable {slots : ℕ} (init : Digest64) (f : Sponge slots)

abbrev Obs := Observation Goldilocks GoldilocksExt5 Digest64

theorem observe_ok (c : State) (o : Obs) :
    (v7BatchChallenger.observe c o).ok = c.ok := by
  cases o <;> cases live : c.ok <;> simp [v7BatchChallenger,live]

theorem observe_all_ok (c : State) (os : List Obs) :
    (v7BatchChallenger.observeAll c os).ok = c.ok := by
  unfold Challenger.observeAll
  induction os generalizing c with
  | nil => rfl
  | cons o os ih => rw [List.foldl_cons,ih,observe_ok]

theorem observed {c : State} (live : c.ok = true) (o : Obs) :
    Boundary (v7BatchChallenger.observe c o).inner := by
  cases o <;> simp only [v7BatchChallenger,live,Bool.not_true,Bool.false_eq_true,
    ite_false] <;> exact boundary_observe _ _

theorem observed_all {c : State} (live : c.ok = true) {os : List Obs} (ne : os ≠ []) :
    Boundary (v7BatchChallenger.observeAll c os).inner := by
  induction os using List.reverseRecOn with
  | nil => contradiction
  | append_singleton os o _ =>
    rw [Challenger.observeAll,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact observed ((observe_all_ok c os).trans live) o

theorem physical_bits {c : State} (live : c.ok = true) {b : ℕ} (width : b ≤ 32) :
    v7BatchChallenger.sampleBits c b =
      (c.inner.sampleU64.2.toNat % 2^b,⟨c.inner.sampleU64.1,true⟩) := by
  obtain ⟨state,low⟩ := sample_bits c.inner width
  simp only [v7BatchChallenger,live,Bool.not_true,Bool.false_eq_true,ite_false,state,low]

theorem real_indices {c : State} (live : c.ok = true) {b : ℕ} (width : b ≤ 32) (n : ℕ) :
    v7BatchChallenger.sampleIndices b n c =
      (List.range n).map fun i => (wordAt i c.inner).toNat % 2^b := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Challenger.sampleIndices,physical_bits live width,List.range_succ_eq_map,
      List.map_cons,List.map_map]
    exact congrArg (List.cons _) (ih (c := ⟨c.inner.sampleU64.1,true⟩) rfl)

theorem typed_indices (s : Typed) (b n : ℕ) :
    (ideal init f).sampleIndices b n s =
      (List.range n).map fun i => (answer init f s).bits (s.nbits+i) b := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Challenger.sampleIndices,typed_bits,List.range_succ_eq_map,
      List.map_cons,List.map_map]
    dsimp only
    rw [ih,answer_bits]
    simp only [Function.comp_def,moreBits,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]

def BitBad (a : Answer slots) (off b count : ℕ) (c : State) :=
  32 < b ∨ slots < off+count ∨ c.ok = false ∨
    ∃ i < count, (wordAt i c.inner).toNat % 2^b ≠ a.bits (off+i) b

theorem indices_iff (b n : ℕ) (s : Typed) (c : State) :
    ¬ BitBad (answer init f s) s.nbits b n c ↔
      b ≤ 32 ∧ s.nbits+n ≤ slots ∧ c.ok = true ∧
      v7BatchChallenger.sampleIndices b n c = (ideal init f).sampleIndices b n s := by
  by_cases small : b ≤ 32
  · by_cases live : c.ok = true
    · rw [real_indices live small,typed_indices]
      simp [BitBad,small,live,List.map_inj_left]
    · simp [BitBad,live]
  · simp [BitBad,small]

theorem observe_witness {c : State} (live : c.ok = true) (w : Goldilocks) :
    v7BatchChallenger.observe c (.base w) = ⟨c.inner.observeBase w,true⟩ := by
  cases c
  dsimp only at live
  subst_vars
  rfl

theorem no_grind {c : State} (live : c.ok = true) (w : Goldilocks) :
    v7BatchChallenger.checkWitness c 0 w = (true,c) := by
  simp [Challenger.checkWitness,v7BatchChallenger,live]

theorem no_grind_typed (s : Typed) (w : Goldilocks) :
    (ideal init f).checkWitness s 0 w = (true,s) := rfl

theorem grind {c : State} (live : c.ok = true) {p : ℕ} (nz : p ≠ 0) (fit : p ≤ 32)
    (w : Goldilocks) :
    v7BatchChallenger.checkWitness c p w =
      (((wordAt 0 (c.inner.observeBase w)).toNat % 2^p == 0),
        ⟨after 1 (c.inner.observeBase w),true⟩) := by
  have valid : v7BatchChallenger.ok c = true := live
  rw [Challenger.checkWitness,valid,Bool.not_true,ite_eq_right (by decide),ite_eq_right nz,
    observe_witness live]
  dsimp only
  rw [physical_bits (by rfl) fit]
  rfl

theorem grind_typed (s : Typed) {p : ℕ} (nz : p ≠ 0) (w : Goldilocks) :
    (ideal init f).checkWitness s p w =
      let t := (ideal init f).observe s (.base w)
      ((answer init f t).bits t.nbits p == 0, moreBits t) := by
  have valid : (ideal init f).ok s = true := rfl
  rw [Challenger.checkWitness,valid,Bool.not_true,ite_eq_right (by decide),ite_eq_right nz]
  dsimp only
  rw [typed_bits]
  rfl

/-- Exact index i immediately following a positive PoW word. -/
theorem grind_indices {c : State} (live : c.ok = true) {p : ℕ} (nz : p ≠ 0) (fit : p ≤ 32)
    (w : Goldilocks) {b : ℕ} (width : b ≤ 32) (n : ℕ) :
    v7BatchChallenger.sampleIndices b n (v7BatchChallenger.checkWitness c p w).2 =
      (List.range n).map fun i => (wordAt (1+i) (c.inner.observeBase w)).toNat % 2^b := by
  rw [grind live nz fit,real_indices (by rfl) width]
  exact List.map_congr_left fun i _ => by rw [word_after]

/-- Compare the complete PoW residue and each index residue, so two
different nonzero residues are still reported as a mismatch. -/
def PowBad (p : ℕ) (w : Goldilocks) (s : Typed) (c : State) :=
  c.ok = false ∨ 32 < p ∨
    (p ≠ 0 ∧
      let t := (ideal init f).observe s (.base w)
      slots ≤ t.nbits ∨
        (wordAt 0 (c.inner.observeBase w)).toNat % 2^p ≠ (answer init f t).bits t.nbits p)

theorem pow_eq (p : ℕ) (w : Goldilocks) (s : Typed) (c : State)
    (clean : ¬ PowBad init f p w s c) :
    (v7BatchChallenger.checkWitness c p w).1 = ((ideal init f).checkWitness s p w).1 ∧
      (v7BatchChallenger.checkWitness c p w).2.ok = true := by
  by_cases z : p = 0
  · subst p
    have live : c.ok = true := Bool.eq_true_of_not_eq_false fun h => clean (.inl h)
    rw [no_grind live,no_grind_typed]
    exact ⟨rfl,live⟩
  · simp only [PowBad,not_or,Bool.not_eq_false,Nat.not_lt,z,ne_eq,not_false_eq_true,
      true_and,ne_eq,not_not] at clean
    obtain ⟨live,fit,_,eq⟩ := clean
    rw [grind live z fit,grind_typed init f s z,eq]
    exact ⟨rfl,rfl⟩

def QueryBad (p : ℕ) (w : Goldilocks) (b n : ℕ) (s : Typed) (c : State) :=
  PowBad init f p w s c ∨
    let t := ((ideal init f).checkWitness s p w).2
    BitBad (answer init f t) t.nbits b n (v7BatchChallenger.checkWitness c p w).2

theorem query (p : ℕ) (w : Goldilocks) (b n : ℕ) (s : Typed) (c : State)
    (clean : ¬ QueryBad init f p w b n s c) :
    (v7BatchChallenger.checkWitness c p w).1 = ((ideal init f).checkWitness s p w).1 ∧
      v7BatchChallenger.sampleIndices b n (v7BatchChallenger.checkWitness c p w).2 =
        (ideal init f).sampleIndices b n ((ideal init f).checkWitness s p w).2 := by
  obtain ⟨pow,bits⟩ := not_or.mp clean
  exact ⟨(pow_eq init f p w s c pow).1,(indices_iff init f b n _ _ |>.mp bits).2.2.2⟩

end Cryptix.CertiAkita.V7Duplex
