import CheckV7OneShape

/-!
# Executed opening and constraint checks for the decoded single shard

The challenge state is the one after absorbing shard index zero.
Both FRI branches retain the actual commitments, opened values and
opening proof. The multi-arity case uses the canonical shape schedule.
-/

set_option autoImplicit false

namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiWHIR
open Ix.Cert.MultiStark.V7PureVerifier

variable (k : DecodedV7Key) (pb : Body) (shard : Shard) (pins : PinRows)

def challenges := mainChallenges challenger
  (challenger.observe (lookup k pb).2.2 (observeNat 0)) shard

def openings := openingClaimsPinned k.sys shard (challenges k pb shard).zeta
  (pinning k pb).1 pins

variable {k pb shard pins} {expected : Array (Array Goldilocks)} {h : Header}
  (s : Single k expected pb h shard pins)
include s

attribute [local irreducible] challenger mainChallenges openingClaimsPinned
  claimsAccumulator constraintsOk zetaOk pinningPointOk tensorCapOk
  Fri.shapeOk shapeOkMultiArity verifyWithTensor verifyWithTensorMulti

theorem Single.after :
    let c := challenges k pb shard
    let os := openings k pb shard pins
    zetaOk shard c.zeta = true ∧
    pinningPointOk k.sys.fri.logBlowup shard (pinning k pb).1 = true ∧
    tensorCapOk k.sys.fri (claimShape os) = true ∧
    (if 1 < k.sys.fri.maxLogArity then
      verifyClaimsFromTensorMultiArity v7InputMmcs v7FriMmcs challenger c.state k.sys.fri os
        shard.openingProof
    else
      verifyClaimsFromTensor v7InputMmcs v7FriMmcs challenger c.state k.sys.fri os
        shard.openingProof) = true ∧
    constraintsOk k.sys shard (lookup k pb).1 (lookup k pb).2.1
      (claimsAccumulator (lookup k pb).1 (lookup k pb).2.1 expected).2 c.alpha c.zeta = true := by
  have yes := s.checked
  simp only [checkAfterChallengesPinned,Bool.and_eq_true,and_assoc,s.claims,decide_eq_true_eq] at yes
  exact yes

theorem Single.pin_nonzero : (pinning k pb).1 ≠ 0 := by
  have yes := s.after.2.1
  rw [pinningPointOk,Bool.and_eq_true] at yes
  intro zero
  have ne := yes.1
  rw [zero,beq_self_eq_true] at ne
  cases ne

theorem Single.fri_shape :
    let os := openings k pb shard pins
    let f := k.sys.fri
    let geometry := claimShape os
    widthsUniform os = true ∧
    (if 1 < f.maxLogArity then
      shapeOkMultiArity (scheduleOfShape f geometry) f geometry (os.map (·.commitment))
        (claimPoints os) (claimValues os) shard.openingProof
    else
      Fri.shapeOk f geometry (os.map (·.commitment)) (claimPoints os) (claimValues os)
        shard.openingProof) = true := by
  have yes := s.after.2.2.2.1
  dsimp only
  by_cases hi : 1 < k.sys.fri.maxLogArity
  · rw [ite_eq_left hi] at yes ⊢
    have checked := Bool.and_eq_true_iff.mp yes
    exact ⟨checked.1,(Bool.and_eq_true_iff.mp checked.2).1⟩
  · rw [ite_eq_right hi] at yes ⊢
    have checked := Bool.and_eq_true_iff.mp yes
    exact ⟨checked.1,(Bool.and_eq_true_iff.mp checked.2).1⟩

theorem Single.multi (arity : 1 < k.sys.fri.maxLogArity) :
    let os := openings k pb shard pins
    let f := k.sys.fri
    let geometry := claimShape os
    let schedule := scheduleOfShape f geometry
    let ch := transcriptFromTensorMulti challenger (challenges k pb shard).state f
      geometry schedule (claimValues os) shard.openingProof
    widthsUniform os = true ∧
    shapeOkMultiArity schedule f geometry (os.map (·.commitment))
      (claimPoints os) (claimValues os) shard.openingProof = true ∧
    verifyWithTensorMulti v7InputMmcs v7FriMmcs f geometry schedule (os.map (·.commitment))
      (claimPoints os) (claimValues os) shard.openingProof ch = true := by
  have yes := s.after.2.2.2.1
  rw [ite_eq_left arity] at yes
  have ok := Bool.and_eq_true_iff.mp yes
  exact ⟨ok.1,Bool.and_eq_true_iff.mp ok.2⟩

theorem Single.circuit {ci pos : Nat}
    (mem : (ci,pos) ∈ (activeIndices h.active).zipIdx) :
    let c := challenges k pb shard
    let acc := (claimsAccumulator (lookup k pb).1 (lookup k pb).2.1 expected).2
    circuitOk (k.sys.circuits.getD ci default) (h.logDegrees.getD pos 0)
      (lookup k pb).1 (lookup k pb).2.1
      (if pos = 0 then acc else shard.intermediateAccumulators.getD (pos-1) 0)
      (shard.intermediateAccumulators.getD pos 0) c.alpha c.zeta
      (preprocessedRows k.sys shard ci) (shard.stage1Opened.getD pos #[])
      (shard.stage2Opened.getD pos #[]) ((shard.quotientOpened.getD pos #[]).getD 0 #[]) =
      true := by
  have constraints := s.after.2.2.2.2
  rw [constraintsOk] at constraints
  rw [s.active] at mem
  dsimp only
  rw [s.degrees]
  exact List.all_eq_true.mp constraints (ci,pos) mem

theorem Single.pow_iff :
    canonical k.sys.fri pb = true ↔
      (k.sys.fri.commitPowBits ≠ 0 ∨ ∀ w ∈ shard.openingProof.commitPowWitnesses, w = 0) ∧
      (k.sys.fri.queryPowBits ≠ 0 ∨ shard.openingProof.queryPowWitness = 0) := by
  rw [pow_map,Hop3Air.v7PowWitnessesCanonical,s.proofs]
  simp [-Array.all_eq_true,Array.all_eq_true_iff_forall_mem]


omit s in
private theorem keep_all {α β : Type} (ok : α → Prop)
    (f : Bool × β → α → Bool × β) (xs : List α) (a : Bool × β)
    (yes : (xs.foldl f a).1 = true)
    (head : ∀ u v, (f u v).1 = true → u.1 = true ∧ ok v) :
    a.1 = true ∧ ∀ b ∈ xs, ok b := by
  induction xs generalizing a with
  | nil => exact ⟨yes,by simp⟩
  | cons b xs rest =>
    obtain ⟨initial,tail⟩ := rest (f a b) yes
    have first := head a b initial
    exact ⟨first.1,List.forall_mem_cons.mpr ⟨first.2,tail⟩⟩

omit s in
private theorem nonzero {beta gamma : GoldilocksExt5} {xs : List (Array Goldilocks × Goldilocks)}
    (yes : (messagesAccumulator beta gamma xs).1 = true) (m : Array Goldilocks × Goldilocks)
    (mem : m ∈ xs) : beta + fingerprint gamma m.1 ≠ 0 := by
  unfold messagesAccumulator at yes
  refine (keep_all (fun a : Array Goldilocks × Goldilocks => beta + fingerprint gamma a.1 ≠ 0)
    _ xs _ yes ?_).2 m mem
  intro u v hit
  simpa using hit

theorem Single.message_nonzero {m : BatchMessage Goldilocks} (mem : m ∈ pb.batch.preamble.messages) :
    (lookup k pb).1 + fingerprint (lookup k pb).2.1 m.args ≠ 0 := by
  have hit := s.messages
  rw [messageSum] at hit
  exact nonzero hit (m.args,m.multiplicity)
    (List.mem_map.mpr ⟨m,Array.mem_toList_iff.mpr mem,rfl⟩)

theorem Single.claim_nonzero {c : Array Goldilocks} (mem : c ∈ expected) :
    (lookup k pb).1 + fingerprint (lookup k pb).2.1 c ≠ 0 := by
  have hit := s.accumulator
  rw [s.claims,claimsAccumulator] at hit
  exact nonzero hit (c,1) (List.mem_map.mpr ⟨c,Array.mem_toList_iff.mpr mem,rfl⟩)

omit s in
private theorem base_zero_add (x : Goldilocks) : Goldilocks.zero.add x = x := by
  have positive : ¬ (0xFFFFFFFF00000001:UInt64) - x.val ≤ 0 := by
    have lt := UInt64.lt_iff_toNat_lt.mp x.canonical
    have zero : (0 : UInt64).toNat = 0 := rfl
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt x.canonical)]
    omega
  rw [Goldilocks.add,show Goldilocks.zero.val = 0 from rfl]
  dsimp only
  rw [ite_eq_right positive,UInt64.zero_add]
  apply Goldilocks.ext
  rw [Goldilocks.ofUInt64,dite_eq_left x.canonical]

omit s in
private theorem ext_zero_add (x : GoldilocksExt5) : 0 + x = x := by
  change GoldilocksExt5.add GoldilocksExt5.zero x = x
  simp only [GoldilocksExt5.add,GoldilocksExt5.zero,base_zero_add]

/-- An empty message vector is a separate premise. With messages
present the actual equation is the balance in Single.balanced. -/
theorem Single.residual_empty (empty : pb.batch.preamble.messages = #[]) :
    residual shard = 0 := by
  have eq := s.balanced
  rw [messageSum,empty] at eq
  change 0 + residual shard = 0 at eq
  rwa [ext_zero_add] at eq

end Ix.Cert.Akita.Binding.V7Raw
