import Cryptix.CertiAkita.OuterV2Incremental

/-! # Indexed GKR with an incremental prover -/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open OuterLogUp

/-- The driver materializes the next child table at each round. All
framing, work and verifier checks are shared with the reference. -/
def prove? (ctx : Context) (bits tries : Nat) (groups : Array (List Entry)) :
    Option (ByteArray × State) :=
  checked? ctx bits groups (Prover.generateBy (Prover.layerBy chain?) ctx bits tries groups)

end Cryptix.CertiAkita.OuterGkr.V2.Cache
