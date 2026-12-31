import CryptixProofs.CertiAkita.V7MainDrawRead
import CryptixProofs.CertiAkita.V7LookupDrawRound

/-!
# The physical zero-difficulty FRI commitment rounds

The challenger starts after the tensor squeeze in round six. Each
iteration observes a digest and draws an extension. At zero difficulty
`Challenger.checkWitness` leaves the state unchanged and consumes no
witness bytes. The method that certifies admissible proof bytes may
separately require canonical witnesses.

The phase and readout statements are pointwise for the original
physical oracle. They use its explicit no-abort condition.
-/

namespace Cryptix.CertiAkita.V7.RecoverLoop

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (State Hash Key bytes Aborted challenger)
open LookupDraw (Phase streamAt)

def msg (cs : Array Digest64) (_ws : Array Goldilocks) (i : ℕ) : ByteArray :=
  bytes [.digest (cs.getD i default)]

def decode (bs : ByteArray) : Option Digest64 := MainDraw.readZeta? bs

theorem msg_size (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ) :
    (msg cs ws i).size = 64 := by
  rw [msg,bytes,bytes,ByteArray.append_empty,Physical.observed,pushDigest64_size,
    ByteArray.size_empty]

private theorem digest_roundtrip : Inverts Prefix.digest64 Prefix.words (fun _ => True) := by
  intro d _ tail
  have word (w : UInt64) := bind_enc (β := Digest64) u64_inverts (UInt64.toNat_lt w)
  simp only [Prefix.digest64,Prefix.words,List.append_assoc,word]
  simp [pure,Decoder.pure,Nat.toUInt64]

theorem decode_msg (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ) :
    decode (msg cs ws i) = some (cs.getD i default) := by
  rw [decode,MainDraw.readZeta?,msg_size,ite_eq_left rfl,run,msg,bytes,bytes,
    ByteArray.append_empty,DrawLabel.digest]
  exact runList_of (digest_roundtrip _ trivial [])

theorem msg_inj {cs cs' : Array Digest64} {ws ws' : Array Goldilocks} {i j : ℕ}
    (eq : msg cs ws i = msg cs' ws' j) : cs.getD i default = cs'.getD j default :=
  Option.some.inj ((decode_msg cs ws i).symm.trans
    ((congrArg decode eq).trans (decode_msg cs' ws' j)))

theorem msg_witnesses (cs : Array Digest64) (ws ws' : Array Goldilocks) (i : ℕ) :
    msg cs ws i = msg cs ws' i := rfl

def state (T : Hash) (d : Digest64) (cs : Array Digest64) (ws : Array Goldilocks) :
    ℕ → Digest64
  | 0 => d
  | i+1 => T (.absorb (7+i : ℕ).toUInt64 (state T d cs ws i) (msg cs ws i))

def key (T : Hash) (d : Digest64) (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ) :
    Physical.Key := .absorb (7+i : ℕ).toUInt64 (state T d cs ws i) (msg cs ws i)

theorem state_next (T : Hash) (d : Digest64) (cs : Array Digest64) (ws : Array Goldilocks)
    (i : ℕ) : state T d cs ws (i+1) = T (key T d cs ws i) := by rw [state,key]

theorem payload_size (T : Hash) (d : Digest64) (cs : Array Digest64) (ws : Array Goldilocks)
    (i : ℕ) : (Physical.payload (key T d cs ws i)).size = 136 := by
  rw [key,Physical.absorb_size,msg_size]

theorem advance (i : ℕ) : (6+i : ℕ).toUInt64 + 1 = (7+i : ℕ).toUInt64 := by
  rw [show 7+i = (6+i)+1 by omega,Nat.toUInt64_eq,Nat.toUInt64_eq,
    UInt64.ofNat_add (6+i) 1]
  rfl

theorem zero_pow (T : Hash) (s : State) (a : Goldilocks) :
    (challenger T).checkWitness s 0 a = (s.ok,s) := by
  simp only [Challenger.checkWitness,Physical.challenger,ite_true]
  cases s.ok <;> rfl

attribute [local irreducible] Physical.challenger msg

variable {T : Hash} {s : State} {d : Digest64}
  (safe : ¬ Aborted T) (start : Phase T s 6 d ByteArray.empty)
  (cs : Array Digest64) (ws : Array Goldilocks)

include safe start

theorem phase (k : ℕ) :
    Phase T (commitPhase (challenger T) 0 cs ws k s).2.2 (6+k : ℕ).toUInt64
      (state T d cs ws k) ByteArray.empty := by
  induction k with
  | zero => exact start
  | succ i ih =>
    have obs : Phase T ((challenger T).observe
        (commitPhase (challenger T) 0 cs ws i s).2.2 (.digest (cs.getD i default)))
        (6+i : ℕ).toUInt64 (state T d cs ws i) (msg cs ws i) := by
      rw [msg]
      exact ih.observe safe [.digest (cs.getD i default)]
    have sample := obs.sample (by rw [msg_size];decide) safe
    rw [advance] at sample
    rw [commitPhase,state,show 6+i.succ = 7+i by omega]
    dsimp only
    rw [zero_pow]
    exact sample

theorem observed (i : ℕ) :
    Phase T ((challenger T).observe
      (commitPhase (challenger T) 0 cs ws i s).2.2 (.digest (cs.getD i default)))
      (6+i : ℕ).toUInt64 (state T d cs ws i) (msg cs ws i) := by
  rw [msg]
  exact (phase safe start cs ws i).observe safe [.digest (cs.getD i default)]

theorem absorb (i : ℕ) :
    Physical.absorbKey ((challenger T).observe
      (commitPhase (challenger T) 0 cs ws i s).2.2 (.digest (cs.getD i default))).inner =
      key T d cs ws i := by
  rw [(observed safe start cs ws i).absorb,advance,key]

theorem pow_ok (k : ℕ) : (commitPhase (challenger T) 0 cs ws k s).2.1 = true := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [commitPhase]
    dsimp only
    rw [zero_pow,ih,LookupDraw.live safe (observed safe start cs ws i).reached]
    rfl

omit safe start in
theorem size (T : Hash) (s : State) (k : ℕ) :
    (commitPhase (challenger T) 0 cs ws k s).1.size = k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [commitPhase]
    dsimp only
    rw [Array.size_push,ih]

theorem read (k : ℕ) {i : ℕ} (hi : i < k) :
    OpeningDraw.read (streamAt T (7+i:ℕ).toUInt64 (state T d cs ws (i+1))) =
      some (((commitPhase (challenger T) 0 cs ws k s).1.getD i 0).toModel) := by
  rw [Array.getD_eq_getD_getElem?]
  induction k with
  | zero => omega
  | succ k ih =>
    have sizeK := size cs ws T s k
    rw [commitPhase]
    dsimp only
    by_cases eq : i = k
    · subst i
      have hit := (observed safe start cs ws k).read (by rw [msg_size];decide) safe
      rw [advance] at hit
      have last (a : GoldilocksExt5) :
          ((commitPhase (challenger T) 0 cs ws k s).1.push a)[k]? = some a := by
        have indexed {xs : Array GoldilocksExt5} (len : xs.size = k) :
            (xs.push a)[k]? = some a := by rw [←len,Array.getElem?_push_size]
        exact indexed sizeK
      rw [last,zero_pow]
      exact hit
    · have lt : i < (commitPhase (challenger T) 0 cs ws k s).1.size := by omega
      rw [Array.getElem?_push_lt lt]
      have old := ih (by omega)
      rwa [Array.getElem?_eq_getElem lt] at old

end Cryptix.CertiAkita.V7.RecoverLoop
