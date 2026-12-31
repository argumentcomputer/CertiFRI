import CryptixProofs.CertiAkita.WeightedTransitionStream
import CryptixProofs.CertiAkita.WeightedTransitionLeaf
import CryptixProofs.CertiAkita.WeightedTransitionTriple

/-!
# Recover query positions from the work digest

At every later work check the actual PoW flush and recorded nonce
identify one stream. The first words determine the authenticated
queries. In intermediate rounds the very next words select the shift.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {k : ℕ}

def positions (lo : 1 ≤ k) (hi : k < 5) (y : WhirQromY) :=
  Inter.positions (Inter.constants lo hi).2.2.1 (Inter.constants lo hi).2.1 y

theorem work {t tPow t₄ t₅ : V7Challenger} {qs : Array ℕ} {r : UInt64}
    {nonce : Goldilocks} {st digest : Digest64} {y z : WhirQromY}
    (nc : ¬DbHasCollision whirObs D) (lo : 1 ≤ k) (hi : k < 5)
    (role : isWhirPowRoundFor 5 (r+1) = true)
    (flushed : ChMeta (chFlushWith (whirOracleOfDbFor 5 D) t) r st .empty)
    (hash : D (powKey nonce.val st) = some y)
    (absorb : D (absorb1Key (r+1) st (y 0)) = some z)
    (check : powDigestWith (whirOracleOfDbFor 5 D) t nonce = (tPow,digest) ∧
      checkPowDigest 28 digest = true ∧ t₄ = tPow.observeDigest64 digest)
    (queries : sampleQueryIndicesWith (whirOracleOfDbFor 5 D) t₄ (Inter.leaves k)
      (Inter.count k) = some (t₅,qs)) :
    checkPowDigest (Inter.stage k).qpow (y 0) = true ∧ Draws qs (positions lo hi y) ∧
    XofStreamAligned (whirOracleOfDbFor 5 D) (wordsOf y)
      (chFlushWith (whirOracleOfDbFor 5 D) t₅) (Inter.count k) := by
  have pos : 0 < Inter.count k := Inter.checked.qPos k (hi.trans_eq Inter.rounds.symm)
  have space := (Inter.constants lo hi).2.1
  obtain ⟨pow,len,draws,aligned⟩ :=
    work_stream nc pos (by omega) role flushed hash absorb check queries
  rw [(Inter.constants lo hi).1]
  exact ⟨pow,⟨len,draws⟩,aligned⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
