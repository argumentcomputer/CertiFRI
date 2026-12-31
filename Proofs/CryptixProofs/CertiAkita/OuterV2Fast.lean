import Cryptix.CertiAkita.OuterV2Fast
import CryptixProofs.CertiAkita.OuterV2Incremental
import CryptixProofs.CertiAkita.OuterV2Honest

/-! # Equality of the two complete indexed GKR provers -/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open OuterLogUp

theorem layer_eq : Prover.layerBy chain? = Prover.layer? := by
  funext anchor fan n remain tries s table
  unfold Prover.layer? Prover.layerBy
  split
  · next h =>
    let l : Layer := ⟨fan,n,remain,anchor,s.point,h.1,h.2.1,h.2.2.1⟩
    have e (a b) := chain_eq l tries a b s.node table h.2.2.2
    dsimp only [l] at e
    simp only [e]
  · rfl

/-- No assumptions about the input table or the success of nonce
search. Both implementations also return the same rejection result. -/
theorem prove_eq (ctx : Context) (bits tries : ℕ) (groups : Array (List Entry)) :
    prove? ctx bits tries groups = V2.prove? ctx bits tries groups := by
  rw [prove?, layer_eq]
  rfl

theorem generate_eq (ctx : Context) (bits tries : ℕ) (groups : Array (List Entry)) :
    Prover.generateBy (Prover.layerBy chain?) ctx bits tries groups =
      V2.prove? ctx bits tries groups := by
  rw [layer_eq, Prover.self_check_eq]

end Cryptix.CertiAkita.OuterGkr.V2.Cache
