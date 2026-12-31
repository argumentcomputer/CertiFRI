import CryptixProofs.CertiAkita.V7PcsStep

/-!
# Rows needed to interpret the opening claim and the folded words

A prefix of n commitments determines the rows read at levels below
n. The final polynomial needs no committed rows. These are statements
about reading a proposed table and do not assert that a Merkle path
authenticates that table.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLocal

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open PcsRbr (TensorChal)
open DrawPins (Rows Header Shard)
open scoped Classical

def Agree (c d : Rows) (rs : List Digest64) := ∀ r ∈ rs, c r = d r

def roots (u : Run) (n : ℕ) :=
  List.ofFn (u.msg 0).inputRoots ++
    (List.range n).map (fun i => (u.msg (i+1)).commitRoot)

variable {u : Run} {c d : Rows} {n : ℕ}

theorem length (u : Run) (n : ℕ) : (roots u n).length = u.P.batches + n := by
  simp only [roots,List.length_append,List.length_ofFn,List.length_map,List.length_range]

theorem first (u : Run) (b : Fin u.P.batches) (n : ℕ) :
    (u.msg 0).inputRoots b ∈ roots u n :=
  List.mem_append_left _ (List.mem_ofFn.mpr ⟨b,rfl⟩)

theorem later (u : Run) {i : ℕ} (lt : i < n) :
    (u.msg (i+1)).commitRoot ∈ roots u n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)

theorem mono (same : Agree c d (roots u n)) {m : ℕ} (le : m ≤ n) :
    Agree c d (roots u m) := by
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · exact same _ (List.mem_append_left _ h)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact same _ (later u ((List.mem_range.mp hj).trans_le le))

theorem claims (same : Agree c d (roots u n)) :
    u.P.claims (u.msg 0) c = u.P.claims (u.msg 0) d := by
  have eq : ∀ b, c ((u.msg 0).inputRoots b) = d ((u.msg 0).inputRoots b) :=
    fun b => same _ (first u b n)
  funext j k
  simp only [Compiled.MultiParams.claims,eq]

theorem input (same : Agree c d (roots u n)) : u.input c = u.input d := by
  rw [Run.input,Run.input,claims same]

theorem word_at (same : Agree c d (roots u n)) {i : ℕ} (lt : i < n) :
    u.word c i = u.word d i := by
  simp only [Run.word,Compiled.MultiParams.read,same _ (later u lt)]

theorem word (same : Agree c d (roots u u.P.rounds)) : u.word c = u.word d := by
  funext i
  by_cases lt : i < u.P.rounds
  · exact word_at same lt
  · have skip : ¬ i+1 ≤ u.P.rounds := lt
    simp only [Run.word,Compiled.MultiParams.read,ite_eq_right skip]

end Cryptix.CertiAkita.V7.RowLocal
