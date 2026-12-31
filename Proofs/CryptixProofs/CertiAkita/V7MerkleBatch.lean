import CryptixProofs.CertiAkita.V7Merkle
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch

/-!
# Substitution of the transparent v7 MMCS into the modeled STARK batch

The modeled challenger remains unchanged. Only the Merkle queries are
instantiated, independently of the round and of the challenge schedule.
-/

namespace Cryptix.CertiAkita.V7.Merkle

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Oracle Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiBlake2b.P3Bridge

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark

variable {fslots slots width : ℕ}

abbrev Answer (fslots slots width : ℕ) :=
  STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model fslots slots width

variable (s₀ : Digest64) (sys : System Goldilocks Digest64) (multiArity : Bool)
    (f : ∀ x, Answer fslots slots width x)
    (a : PAttemptPruned Goldilocks GoldilocksExt5 Digest64)

/-- Agreement is required only on the two actual classes of Merkle
messages. No extra equality on unused model rows is required. -/
theorem batch_eq (h : Agrees (hasherOf (spongeToFS s₀ f))) :
    batchPinnedPrunedSpongeAccepts s₀ GoldilocksExt5.starkModel sys multiArity f a =
      verifyBatchPinned multiArity v7InputMmcs v7FriMmcs
        (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt5.starkModel.toFieldModel)
        UStateTensor.init sys a := by
  unfold batchPinnedPrunedSpongeAccepts
  rw [← h.input, ← h.fri]
  rfl

theorem agrees_of_physical (h : ∀ q : Query, f (.other q) = physical q) :
    Agrees (hasherOf (spongeToFS s₀ f)) := by
  constructor
  · intro xs
    exact h (.rows (xs.map base))
  · intro l r
    exact h (.node l r)

theorem batch_physical (h : ∀ q : Query, f (.other q) = physical q) :
    batchPinnedPrunedSpongeAccepts s₀ GoldilocksExt5.starkModel sys multiArity f a =
      verifyBatchPinned multiArity v7InputMmcs v7FriMmcs
        (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt5.starkModel.toFieldModel)
        UStateTensor.init sys a :=
  batch_eq s₀ sys multiArity f a (agrees_of_physical s₀ f h)

/-- Supply any sponge challenge answers and route Merkle requests
to the actual personalized BLAKE2b evaluations. -/
def withMerkle (challenge : (i : ℕ) → (st : Digest64) →
    (msg : SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64) →
      Answer fslots slots width (.chal i st msg)) : ∀ x, Answer fslots slots width x
  | .chal i st msg => challenge i st msg
  | .other q => physical q

theorem batch_withMerkle (challenge : (i : ℕ) → (st : Digest64) →
    (msg : SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64) →
      Answer fslots slots width (.chal i st msg)) :
    let g := withMerkle (fslots := fslots) (slots := slots) (width := width) challenge
    batchPinnedPrunedSpongeAccepts s₀ GoldilocksExt5.starkModel sys multiArity g a =
      verifyBatchPinned multiArity v7InputMmcs v7FriMmcs
        (uChallengerTensor (spongeToFS s₀ g) GoldilocksExt5.starkModel.toFieldModel)
        UStateTensor.init sys a := by
  intro g
  exact batch_physical s₀ sys multiArity g a (fun _ => rfl)

end Cryptix.CertiAkita.V7.Merkle
