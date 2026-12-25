import CryptixProofs.CertiFRI.Exec.Stark.HidingUnpruneShard
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZk

/-!
# Every accepted hiding shard unprunes

* `unpruneZk`: the unpruning hypothesis `UnpruneZk` of the soundness of the hiding batch
  verifier holds for every oracle (`unpruneFactsZk_of_check`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Oracle

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  {fslots slots width : ℕ}

/-- **Every hiding shard with salted pruned openings that the hiding check accepts on its chain
unprunes**, against every oracle. -/
theorem unpruneZk (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
    {sw : ℕ} (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity) :
    ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x, UnpruneZk s₀ M sys prm ι hcap f :=
  fun f pproof m0 mid β γ acc s _ hshape hγ hs hcheck =>
    unpruneFactsZk_of_check s₀ M sys prm ι hcap f pproof m0 mid β γ acc s hshape hγ hs hcheck

end Cryptix.CertiFRI.Exec.Stark
