import Cryptix.CertiFRI.Stark.PrefixChannels
import CryptixProofs.CertiFRI.Exec.Stark.TrailingZeros

/-!
# Messages of one arity are recovered from their trimmed form

`trimZeros` drops the trailing zeros of a message. A message is its trimmed form followed by
zeros (`trimZeros_append_replicate`), so two messages of one length with the same trimmed form
are equal (`eq_of_trimZeros_eq_of_length_eq`). On a channel whose arity is fixed, such as a
prefix channel of a key passing `prefixChansOk` (`Cryptix/CertiFRI/Stark/PrefixChannels.lean`),
integer balance of the trimmed messages (`TableBalanceBy.exists_intBalanced_trim`) is therefore
balance of the messages of that arity themselves; a message of another length counts as the
message of the channel it equals once trimmed.

## Contents

* `length_trimZeros_le`, `trimZeros_append_replicate`, `eq_of_trimZeros_eq_of_length_eq`,
  `trimZeros_injOn_length`.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial

variable {R : Type*}

/-- Dropping trailing zeros does not lengthen a message. -/
theorem length_trimZeros_le [Zero R] [DecidableEq R] (m : List R) :
    (trimZeros m).length ≤ m.length := by
  induction m with
  | nil => exact le_rfl
  | cons a l ih =>
    unfold trimZeros
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

/-- **A message is its trimmed form followed by zeros.** -/
theorem trimZeros_append_replicate [Semiring R] [DecidableEq R] (m : List R) :
    trimZeros m ++ List.replicate (m.length - (trimZeros m).length) 0 = m :=
  (eq_append_zeros_of_hornerPoly_eq (hornerPoly_trimZeros m) (length_trimZeros_le m)).symm

/-- **Two messages of one length with the same trimmed form are equal.** -/
theorem eq_of_trimZeros_eq_of_length_eq [Semiring R] [DecidableEq R] {m m' : List R}
    (hlen : m.length = m'.length) (h : trimZeros m = trimZeros m') : m = m' := by
  rw [← trimZeros_append_replicate m, ← trimZeros_append_replicate m', h, hlen]

/-- Trimming is injective on the messages of one length. -/
theorem trimZeros_injOn_length [Semiring R] [DecidableEq R] (n : ℕ) :
    Set.InjOn trimZeros {m : List R | m.length = n} :=
  fun _ hm _ hm' h => eq_of_trimZeros_eq_of_length_eq (hm.trans hm'.symm) h

end Cryptix.CertiFRI.Stark.Model
