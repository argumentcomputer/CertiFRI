import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.Stark.Admissible

/-!
# Actual degree requirements of pinned STARK batches

Each active position is indexed twice. The circuit index selects the
verifying-key entry. The active position selects the trace height in
the proof. The quotient domain uses the same log bound as shapeOk.
A nonzero active fixed height is checked against the trace height.
-/

namespace Cryptix.CertiAkita.V7Degree

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {F E D P R : Type}

def reduce (sys : System F D) (d : Nat) : System F D :=
  {sys with maxLogDegree := d}

def rowDegree (sys : System F D) (proof : Stark.Proof F E D P R)
    (ci pos : Nat) : Nat :=
  let c := sys.circuits.getD ci default
  let k := proof.logDegrees.getD pos 0
  max k (max (k + Nat.log2 c.quotientDegree) (Nat.log2 c.preprocessedHeight))

def shardDegree (sys : System F D) (proof : Stark.Proof F E D P R) : Nat :=
  ((activeIndices proof.active).zipIdx.map fun (ci,pos) =>
    rowDegree sys proof ci pos).foldr max 0

def effective (sys : System F D) (pb : PinnedBatchProof F E D P R) : Nat :=
  (pb.batch.proofs.toList.map (shardDegree sys)).foldr max 0

theorem maximum_le {α : Type} (xs : List α) (f : α → Nat) (d : Nat) :
    (xs.map f).foldr max 0 ≤ d ↔ ∀ a ∈ xs, f a ≤ d := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [Nat.max_le,ih]

theorem shard_le (sys : System F D) (proof : Stark.Proof F E D P R) (d : Nat) :
    shardDegree sys proof ≤ d ↔
      ∀ ci pos, (ci,pos) ∈ (activeIndices proof.active).zipIdx →
        let c := sys.circuits.getD ci default
        let k := proof.logDegrees.getD pos 0
        k ≤ d ∧ k + Nat.log2 c.quotientDegree ≤ d ∧ Nat.log2 c.preprocessedHeight ≤ d := by
  simp only [shardDegree,maximum_le,Prod.forall,rowDegree,Nat.max_le]

theorem effective_shards (sys : System F D) (pb : PinnedBatchProof F E D P R) (d : Nat) :
    effective sys pb ≤ d ↔ ∀ proof ∈ pb.batch.proofs, shardDegree sys proof ≤ d := by
  simp only [effective,maximum_le,Array.mem_toList_iff]

theorem effective_le (sys : System F D) (pb : PinnedBatchProof F E D P R) (d : Nat) :
    effective sys pb ≤ d ↔
      ∀ proof ∈ pb.batch.proofs,
      ∀ ci pos, (ci,pos) ∈ (activeIndices proof.active).zipIdx →
        let c := sys.circuits.getD ci default
        let k := proof.logDegrees.getD pos 0
        k ≤ d ∧ k + Nat.log2 c.quotientDegree ≤ d ∧ Nat.log2 c.preprocessedHeight ≤ d := by
  simp only [effective_shards,shard_le]

theorem effective_single (sys : System F D) (pb : PinnedBatchProof F E D P R)
    (proof : Stark.Proof F E D P R) (one : pb.batch.proofs = #[proof]) :
    effective sys pb = shardDegree sys proof := by
  simp [effective,one]

theorem effective_reduce (sys : System F D) (pb : PinnedBatchProof F E D P R) (d : Nat) :
    effective (reduce sys d) pb = effective sys pb := rfl

private theorem fixed_of_trace {height k d : Nat} (check : height = 0 ∨ 2 ^ k = height)
    (within : k ≤ d) : Nat.log2 height ≤ d := by
  rcases check with rfl | rfl
  · exact Nat.zero_le _
  · rwa [Nat.log2_two_pow]

variable [FieldOps F] [FieldOps E] [ExtensionOps F E]

theorem shape_iff (sys : System F D) (proof : Stark.Proof F E D P R) (d : Nat)
    (hd : d ≤ sys.maxLogDegree) :
    Stark.shapeOk (reduce sys d) proof = true ↔
      Stark.shapeOk sys proof = true ∧ shardDegree sys proof ≤ d := by
  simp only [Stark.shapeOk,reduce,Bool.and_eq_true,List.all_eq_true,Prod.forall,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,shard_le]
  constructor
  · rintro ⟨common,rows⟩
    refine ⟨⟨common,?_⟩,?_⟩
    · intro ci pos mem
      obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,u⟩,v⟩,w⟩,z⟩ := rows ci pos mem
      exact ⟨⟨⟨⟨⟨⟨Nat.le_trans (of_decide_eq_true a) hd,
        Nat.le_trans (of_decide_eq_true b) hd⟩,c⟩,u⟩,v⟩,w⟩,z⟩
    · intro ci pos mem
      obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩,_⟩,_⟩ := rows ci pos mem
      exact ⟨of_decide_eq_true a,of_decide_eq_true b,fixed_of_trace c (of_decide_eq_true a)⟩
  · rintro ⟨⟨common,rows⟩,cap⟩
    refine ⟨common,?_⟩
    intro ci pos mem
    obtain ⟨⟨⟨⟨⟨_,c⟩,u⟩,v⟩,w⟩,z⟩ := rows ci pos mem
    obtain ⟨a,b,_⟩ := cap ci pos mem
    exact ⟨⟨⟨⟨⟨⟨decide_eq_true a,decide_eq_true b⟩,c⟩,u⟩,v⟩,w⟩,z⟩

theorem degree_of_shape (sys : System F D) (proof : Stark.Proof F E D P R)
    (yes : Stark.shapeOk sys proof = true) : shardDegree sys proof ≤ sys.maxLogDegree :=
  ((shape_iff sys proof sys.maxLogDegree (Nat.le_refl _)).mp yes).2

end Cryptix.CertiAkita.V7Degree
