import CryptixProofs.CertiFRI.Exec.Stark.PinnedWeak
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The quotient-domain bound and acceptance, without stage-1 pinning

The verifiers of `Cryptix/CertiFRI/Stark/VerifierWeak.lean` check the shape with `shapeOkWith qlog`. A
smaller quotient-domain bound accepts more (`shapeOkWith_mono`), so every proof and every batch the
shipped verifiers (`qlog = quotientLog`) accept, the weak verifiers (`qlog = fun _ => 0`) accept.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

section Single

variable {qlog qlog' : Circuit F → ℕ} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  {chal : Challenger σ F EF D} {init : σ} {sys : System F D} {claims : Array (Array F)}
  {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}

/-- A smaller quotient-domain bound accepts more single proofs. -/
theorem verifyTensorWith_mono (hq : ∀ c, qlog' c ≤ qlog c)
    (h : verifyTensorWith qlog inputMmcs friMmcs chal init sys claims proof = true) :
    verifyTensorWith qlog' inputMmcs friMmcs chal init sys claims proof = true := by
  unfold verifyTensorWith at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨⟨shapeOkWith_mono hq h.1.1, h.1.2⟩, h.2⟩

/-- A smaller quotient-domain bound accepts more single proofs, with variable-arity folding. -/
theorem verifyTensorMultiArityWith_mono (hq : ∀ c, qlog' c ≤ qlog c)
    (h : verifyTensorMultiArityWith qlog inputMmcs friMmcs chal init sys claims proof = true) :
    verifyTensorMultiArityWith qlog' inputMmcs friMmcs chal init sys claims proof = true := by
  unfold verifyTensorMultiArityWith at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨⟨shapeOkWith_mono hq h.1.1, h.1.2⟩, h.2⟩

/-- **Every single proof `verifyTensor` accepts, `verifyTensorWeak` accepts.** -/
theorem verifyTensorWeak_of_verifyTensor
    (h : verifyTensor inputMmcs friMmcs chal init sys claims proof = true) :
    verifyTensorWeak inputMmcs friMmcs chal init sys claims proof = true :=
  verifyTensorWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

/-- **Every single proof `verifyTensorMultiArity` accepts, `verifyTensorMultiArityWeak`
accepts.** -/
theorem verifyTensorMultiArityWeak_of_verifyTensorMultiArity
    (h : verifyTensorMultiArity inputMmcs friMmcs chal init sys claims proof = true) :
    verifyTensorMultiArityWeak inputMmcs friMmcs chal init sys claims proof = true :=
  verifyTensorMultiArityWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end Single

section Batch

variable [BEq D] {qlog qlog' : Circuit F → ℕ} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
  {batch : BatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}

/-- A smaller quotient-domain bound accepts more shards. -/
theorem shardOkTensorWith_mono (hq : ∀ c, qlog' c ≤ qlog c) {s : σ} {beta gamma : EF}
    {shard : ℕ} {header : ShardHeader F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : shardOkTensorWith qlog inputMmcs friMmcs chal sys s beta gamma shard header proof =
      true) :
    shardOkTensorWith qlog' inputMmcs friMmcs chal sys s beta gamma shard header proof = true := by
  unfold shardOkTensorWith at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨shapeOkWith_mono hq h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- A smaller quotient-domain bound accepts more shards, with variable-arity folding. -/
theorem shardOkTensorMultiArityWith_mono (hq : ∀ c, qlog' c ≤ qlog c) {s : σ}
    {beta gamma : EF} {shard : ℕ} {header : ShardHeader F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : shardOkTensorMultiArityWith qlog inputMmcs friMmcs chal sys s beta gamma shard header
      proof = true) :
    shardOkTensorMultiArityWith qlog' inputMmcs friMmcs chal sys s beta gamma shard header
      proof = true := by
  unfold shardOkTensorMultiArityWith at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨shapeOkWith_mono hq h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **A smaller quotient-domain bound accepts more batches.** -/
theorem verifyBatchTensorWith_mono (hq : ∀ c, qlog' c ≤ qlog c)
    (h : verifyBatchTensorWith qlog inputMmcs friMmcs chal init sys batch = true) :
    verifyBatchTensorWith qlog' inputMmcs friMmcs chal init sys batch = true := by
  unfold verifyBatchTensorWith at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, ⟨h.2.1.1, fun x hx => shardOkTensorWith_mono hq (h.2.1.2 x hx)⟩, h.2.2⟩

/-- **A smaller quotient-domain bound accepts more batches**, with variable-arity folding. -/
theorem verifyBatchTensorMultiArityWith_mono (hq : ∀ c, qlog' c ≤ qlog c)
    (h : verifyBatchTensorMultiArityWith qlog inputMmcs friMmcs chal init sys batch = true) :
    verifyBatchTensorMultiArityWith qlog' inputMmcs friMmcs chal init sys batch = true := by
  unfold verifyBatchTensorMultiArityWith at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, ⟨h.2.1.1, fun x hx => shardOkTensorMultiArityWith_mono hq (h.2.1.2 x hx)⟩, h.2.2⟩

/-- **Every batch `verifyBatchTensor` accepts, `verifyBatchTensorWeak` accepts.** -/
theorem verifyBatchTensorWeak_of_verifyBatchTensor
    (h : verifyBatchTensor inputMmcs friMmcs chal init sys batch = true) :
    verifyBatchTensorWeak inputMmcs friMmcs chal init sys batch = true :=
  verifyBatchTensorWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

/-- **Every batch `verifyBatchTensorMultiArity` accepts, `verifyBatchTensorMultiArityWeak`
accepts.** -/
theorem verifyBatchTensorMultiArityWeak_of_verifyBatchTensorMultiArity
    (h : verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys batch = true) :
    verifyBatchTensorMultiArityWeak inputMmcs friMmcs chal init sys batch = true :=
  verifyBatchTensorMultiArityWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end Batch

end Cryptix.CertiFRI.Exec.Stark
