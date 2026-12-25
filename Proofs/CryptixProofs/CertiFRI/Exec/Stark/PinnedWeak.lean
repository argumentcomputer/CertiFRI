import Mathlib.Order.Basic
import Cryptix.CertiFRI.Stark.PinnedWeak

/-!
# The quotient-domain bound and acceptance

The shape check `shapeOkWith qlog` (`Cryptix/CertiFRI/Stark/PinnedWeak.lean`) bounds the quotient domain
of every active circuit `c` with a trace of `2 ^ k` rows by `k + qlog c ≤ maxLogDegree`. A smaller
bound accepts more: `shapeOkWith_mono`, and with it the pinned verifiers
(`shardOkPinnedWith_mono`, `verifyBatchPinnedWith_mono`). In particular every proof the shipped
check `shapeOk` (`qlog = quotientLog`) accepts passes `shapeOkWeak` (`qlog = fun _ => 0`), and
every batch `verifyBatchPinned` accepts passes `verifyBatchPinnedWeak`.

The soundness theorems of the pinned verifier hold for `verifyBatchPinnedWith qlog` for every
`qlog` (the theorems named `…With`), so for the weak verifier with the bounds of the shipped one.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

section Shape

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]

/-- **A smaller quotient-domain bound accepts more.** -/
theorem shapeOkWith_mono {qlog qlog' : Circuit F → ℕ} (hq : ∀ c, qlog' c ≤ qlog c)
    {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (h : shapeOkWith qlog sys proof = true) : shapeOkWith qlog' sys proof = true := by
  simp only [shapeOkWith, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h.2 x hx
  exact ⟨⟨⟨⟨⟨⟨h1, Nat.le_trans (Nat.add_le_add_left (hq _) _) h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- `shapeOkWeak` is `shapeOkWith (fun _ => 0)`. -/
theorem shapeOkWeak_eq (sys : System F D) (proof : Proof F EF D InputProof CommitProof) :
    shapeOkWeak sys proof = shapeOkWith (fun _ => 0) sys proof :=
  rfl

/-- **Every proof that passes `shapeOkWith qlog` passes `shapeOkWeak`.** -/
theorem shapeOkWeak_of_shapeOkWith {qlog : Circuit F → ℕ} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkWith qlog sys proof = true) :
    shapeOkWeak sys proof = true :=
  shapeOkWith_mono (fun _ => Nat.zero_le _) h

/-- **Every proof that passes the shipped shape check passes `shapeOkWeak`.** -/
theorem shapeOkWeak_of_shapeOk {sys : System F D} {proof : Proof F EF D InputProof CommitProof}
    (h : shapeOk sys proof = true) : shapeOkWeak sys proof = true :=
  shapeOkWeak_of_shapeOkWith (qlog := quotientLog) h

end Shape

section Verify

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D] [BEq D]

/-- A smaller quotient-domain bound accepts more shards. -/
theorem shardOkPinnedWith_mono {qlog qlog' : Circuit F → ℕ} (hq : ∀ c, qlog' c ≤ qlog c)
    {multiArity : Bool} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
    {chal : Challenger σ F EF D} {sys : System F D} {s : σ} {beta gamma z0 : EF} {shard : ℕ}
    {header : ShardHeader F D} {pins : Array (Array EF)}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : shardOkPinnedWith qlog multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header
      pins proof = true) :
    shardOkPinnedWith qlog' multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header
      pins proof = true := by
  unfold shardOkPinnedWith at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨shapeOkWith_mono hq h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **A smaller quotient-domain bound accepts more batches.** -/
theorem verifyBatchPinnedWith_mono {qlog qlog' : Circuit F → ℕ} (hq : ∀ c, qlog' c ≤ qlog c)
    {multiArity : Bool} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
    {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : verifyBatchPinnedWith qlog multiArity inputMmcs friMmcs chal init sys pb = true) :
    verifyBatchPinnedWith qlog' multiArity inputMmcs friMmcs chal init sys pb = true := by
  unfold verifyBatchPinnedWith at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, ⟨h.2.1.1, fun x hx => shardOkPinnedWith_mono hq (h.2.1.2 x hx)⟩, h.2.2⟩

/-- **Every batch the pinned verifier accepts, the weak pinned verifier accepts.** -/
theorem verifyBatchPinnedWeak_of_verifyBatchPinned {multiArity : Bool} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb = true) :
    verifyBatchPinnedWeak multiArity inputMmcs friMmcs chal init sys pb = true :=
  verifyBatchPinnedWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end Verify

end Cryptix.CertiFRI.Exec.Stark
