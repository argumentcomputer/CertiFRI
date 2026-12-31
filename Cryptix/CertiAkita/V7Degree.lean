import Cryptix.CertiAkita.V7DegreeShape

/-!
# Exact degree restriction for the executed pinned batch verifier

Changing the maximum log degree only changes the active-row tests.
Each accepted proof in the batch occurs in the indexed zip exactly
because the verifier checks the number of headers. The commitment,
Fiat–Shamir initialization and every proof byte stay fixed.
-/

namespace Cryptix.CertiAkita.V7Degree

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {σ F E D P R : Type}

private theorem fst_index {α : Type} (xs : List α) (start : Nat) :
    (xs.zipIdx start).map Prod.fst = xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih => rw [List.zipIdx_cons,List.map_cons,ih]

private theorem all_shards {α β : Type} (xs : Array α) (ys : Array β)
    (len : xs.size = ys.size) (old new : ((α × β) × Nat) → Bool) (need : β → Prop)
    (spec : ∀ t, new t = true ↔ old t = true ∧ need t.1.2) :
    (xs.toList.zip ys.toList).zipIdx.all new = true ↔
      (xs.toList.zip ys.toList).zipIdx.all old = true ∧ ∀ y ∈ ys, need y := by
  let pairs := (xs.toList.zip ys.toList).zipIdx
  have project : pairs.map (fun t => t.1.2) = ys.toList := by
    change List.map (Prod.snd ∘ Prod.fst) pairs = _
    rw [← List.map_map, fst_index, List.map_snd_zip (by simp [len])]
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro every
    refine ⟨fun t ht => ((spec t).mp (every t ht)).1,?_⟩
    intro y hy
    have seen : y ∈ pairs.map (fun t => t.1.2) := by rwa [project,Array.mem_toList_iff]
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp seen
    exact ((spec t).mp (every t mem)).2
  · rintro ⟨every,fit⟩ t ht
    refine (spec t).mpr ⟨every t ht,fit _ ?_⟩
    rw [← Array.mem_toList_iff,← project]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩

variable [FieldOps F] [FieldOps E] [TwoAdicOps F] [ExtensionOps F E] [Inhabited D]
  (multi : Bool) (iM : Mmcs F D) (fM : Mmcs E D) (chal : Challenger σ F E D)
  (init : σ) (sys : System F D) (pb : PinnedBatchProof F E D iM.MultiProof fM.MultiProof)
  (d : Nat)

theorem after_eq (proof : Stark.Proof F E D iM.MultiProof fM.MultiProof) (s : σ)
    (beta gamma acc z0 : E) (pins : Array (Array E)) :
    checkAfterChallengesPinned multi iM fM chal (reduce sys d) proof s beta gamma acc z0 pins =
      checkAfterChallengesPinned multi iM fM chal sys proof s beta gamma acc z0 pins := rfl

variable [BEq D]

theorem shard_iff (proof : Stark.Proof F E D iM.MultiProof fM.MultiProof) (s : σ)
    (beta gamma z0 : E) (index : Nat) (hdr : ShardHeader F D) (pins : Array (Array E))
    (hd : d ≤ sys.maxLogDegree) :
    shardOkPinned multi iM fM chal (reduce sys d) s beta gamma z0 index hdr pins proof = true ↔
      shardOkPinned multi iM fM chal sys s beta gamma z0 index hdr pins proof = true ∧
      shardDegree sys proof ≤ d := by
  simp only [shardOkPinned,Bool.and_eq_true,shape_iff sys proof d hd,after_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨shape,degree⟩,active⟩,commit⟩,logs⟩,rest⟩
    exact ⟨⟨⟨⟨⟨shape,active⟩,commit⟩,logs⟩,rest⟩,degree⟩
  · rintro ⟨⟨⟨⟨⟨shape,active⟩,commit⟩,logs⟩,rest⟩,degree⟩
    exact ⟨⟨⟨⟨⟨shape,degree⟩,active⟩,commit⟩,logs⟩,rest⟩

private theorem batch_rows (s : σ) (beta gamma z0 : E)
    (hd : d ≤ sys.maxLogDegree) (len : pb.batch.preamble.headers.size = pb.batch.proofs.size) :
    let run := fun (u : System F D) =>
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all fun (hp,shard) =>
        shardOkPinned multi iM fM chal u s beta gamma z0 shard hp.1 (pb.pinned.getD shard #[]) hp.2
    run (reduce sys d) = true ↔ run sys = true ∧ effective sys pb ≤ d := by
  dsimp only
  rw [effective_shards]
  exact all_shards _ _ len _ _ (fun proof => shardDegree sys proof ≤ d)
    (fun _ => shard_iff multi iM fM chal sys d _ _ _ _ _ _ _ _ hd)

theorem verify_iff (hd : d ≤ sys.maxLogDegree) :
    verifyBatchPinned multi iM fM chal init (reduce sys d) pb = true ↔
      verifyBatchPinned multi iM fM chal init sys pb = true ∧ effective sys pb ≤ d := by
  simp only [verifyBatchPinned,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨present,len⟩,pins⟩,⟨msgs,rows⟩,balance⟩
    obtain ⟨same,degree⟩ := (batch_rows multi iM fM chal sys pb d _ _ _ _ hd len).mp rows
    exact ⟨⟨⟨⟨present,len⟩,pins⟩,⟨msgs,same⟩,balance⟩,degree⟩
  · rintro ⟨⟨⟨⟨present,len⟩,pins⟩,⟨msgs,rows⟩,balance⟩,degree⟩
    exact ⟨⟨⟨present,len⟩,pins⟩,⟨msgs,(batch_rows multi iM fM chal sys pb d _ _ _ _ hd len).mpr
      ⟨rows,degree⟩⟩,balance⟩

theorem verify_eq (hd : d ≤ sys.maxLogDegree) :
    verifyBatchPinned multi iM fM chal init (reduce sys d) pb =
      (verifyBatchPinned multi iM fM chal init sys pb && decide (effective sys pb ≤ d)) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,verify_iff multi iM fM chal init sys pb d hd]

theorem effective_bound (yes : verifyBatchPinned multi iM fM chal init sys pb = true) :
    effective sys pb ≤ sys.maxLogDegree :=
  ((verify_iff multi iM fM chal init sys pb _ (Nat.le_refl _)).mp yes).2

theorem verify_effective (yes : verifyBatchPinned multi iM fM chal init sys pb = true) :
    verifyBatchPinned multi iM fM chal init (reduce sys (effective sys pb)) pb = true :=
  (verify_iff multi iM fM chal init sys pb _ (effective_bound multi iM fM chal init sys pb yes)).mpr
    ⟨yes,Nat.le_refl _⟩

end Cryptix.CertiAkita.V7Degree
