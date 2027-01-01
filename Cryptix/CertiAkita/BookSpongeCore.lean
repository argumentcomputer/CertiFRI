import Cryptix.CertiBlake2b
import Cryptix.CertiAkita.Fp128
import Cryptix.CertiAkita.Spongefish

/-!
# The BLAKE2b-512 digest bridge for a standalone Akita v8 channel

Spongefish uses one full hash block for each operation mask. Digest
indices and consumed byte counts are big-endian words. Absorbed
protocol bytes already have their caller-defined framing.
-/

namespace Cryptix.CertiAkita.BookSponge

open Cryptix.CertiBlake2b (Digest64 byteOrZero)

/-- 128 bytes with the operation identifier in the final byte. -/
def mask (tag : UInt8) : ByteArray := (ByteArray.mk (Array.replicate 127 0)).push tag

def be64 (i : Nat) : ByteArray := ByteArray.mk (Fp128.le 8 i).data.reverse

def sealBytes (cv : Digest64) (pending : ByteArray) : Digest64 :=
  let d := CertiBlake2b.hash (mask 0 ++ cv.toBytes ++ pending)
  CertiBlake2b.hash d.toBytes

def block (cv : Digest64) (i : Nat) : ByteArray :=
  (CertiBlake2b.hash (mask 1 ++ cv.toBytes ++ be64 i)).toBytes

def finish (cv : Digest64) (consumed : Nat) : Digest64 :=
  CertiBlake2b.hash (mask 2 ++ cv.toBytes ++ be64 consumed)

theorem mask_size (tag : UInt8) : (mask tag).size = 128 := by
  rw [mask,ByteArray.size_push]
  change (Array.replicate 127 (0 : UInt8)).size + 1 = 128
  simp

theorem block_size (cv : Digest64) (i : Nat) : (block cv i).size = 64 :=
  Digest64.toBytes_size _

/-- Bytes read so far and the most recent digest. The cached block is
refreshed whenever the next read is at a multiple of 64 bytes. -/
structure Reader where
  private mk ::
  cv : Digest64
  consumed : Nat
  private cache : ByteArray

inductive State where
  | start (cv : Digest64)
  | writing (cv : Digest64) (pending : ByteArray)
  | reading (stream : Reader)

instance : Inhabited State := ⟨.start Digest64.zero⟩

def ratchet : State → State
  | .start cv => .start cv
  | .writing cv pending => .start (sealBytes cv pending)
  | .reading r => .start (finish r.cv r.consumed)

theorem ratchet_idempotent (s : State) : ratchet (ratchet s) = ratchet s := by
  cases s <;> rfl

/-- Append exactly the supplied bytes. Even an empty absorb ends a
previous squeeze, including a zero-length squeeze. -/
def absorb (s : State) (bs : ByteArray) : State :=
  match s with
  | .start cv => .writing cv bs
  | .writing cv pending => .writing cv (pending ++ bs)
  | .reading r => .writing (finish r.cv r.consumed) bs

theorem absorb_append (s : State) (a b : ByteArray) :
    absorb s (a ++ b) = absorb (absorb s a) b := by
  cases s <;> simp only [absorb,ByteArray.append_assoc]

/-- Akita derives its own 32-byte session identifier via SHAKE128,
then supplies the caller's standalone session as a Jolt BytesMsg. -/
def init (session : ByteArray) : State :=
  absorb (absorb (.start Digest64.zero) Spongefish.sessionId) (Spongefish.bytesMsg session)

private def reader : State → Reader
  | .start cv => ⟨cv,0,.empty⟩
  | .writing cv pending => ⟨sealBytes cv pending,0,.empty⟩
  | .reading r => r

private def advance (r : Reader) : UInt8 × Reader :=
  let offset := r.consumed % 64
  let bs := if offset = 0 then block r.cv (r.consumed / 64) else r.cache
  (byteOrZero bs offset, ⟨r.cv,r.consumed+1,bs⟩)

private def collect (r : Reader) (out : ByteArray) : Nat → ByteArray × Reader
  | 0 => (out,r)
  | n+1 =>
    let step := advance r
    collect step.2 (out.push step.1) n

/-- A zero-length call still enters the squeeze phase. -/
def squeeze (s : State) (n : Nat) : ByteArray × State :=
  let t := collect (reader s) .empty n
  (t.1,.reading t.2)

private theorem collect_size (r : Reader) (out : ByteArray) (n : Nat) :
    (collect r out n).1.size = out.size + n ∧
      (collect r out n).2.consumed = r.consumed + n := by
  induction n generalizing r out with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := ih (advance r).2 (out.push (advance r).1)
    have step : (advance r).2.consumed = r.consumed + 1 := rfl
    rw [ByteArray.size_push,step] at h
    simp only [collect]
    omega

theorem squeeze_size (s : State) (n : Nat) : (squeeze s n).1.size = n := by
  simp only [squeeze,(collect_size (reader s) .empty n).1,ByteArray.size_empty,Nat.zero_add]

private theorem splitLoop (r : Reader) (out : ByteArray) (m n : Nat) :
    collect r out (m+n) =
      collect (collect r out m).2 (collect r out m).1 n := by
  induction m generalizing r out with
  | zero => simp [collect]
  | succ m ih => simp only [Nat.succ_add,collect,ih]

private theorem prepend (r : Reader) (pre out : ByteArray) (n : Nat) :
    collect r (pre ++ out) n =
      (pre ++ (collect r out n).1,(collect r out n).2) := by
  have push (b : ByteArray) (x : UInt8) : (pre ++ b).push x = pre ++ b.push x := by
    apply ByteArray.ext
    simp [ByteArray.data_push]
  induction n generalizing r out with
  | zero => rfl
  | succ n ih => simp only [collect,push,ih]

theorem squeeze_add (s : State) (m n : Nat) :
    squeeze s (m+n) =
      let a := squeeze s m
      let b := squeeze a.2 n
      (a.1 ++ b.1,b.2) := by
  have h := prepend (collect (reader s) .empty m).2 (collect (reader s) .empty m).1 .empty n
  rw [ByteArray.append_empty] at h
  exact congrArg (fun x : ByteArray × Reader => (x.1,State.reading x.2))
    ((splitLoop (reader s) .empty m n).trans h)

end Cryptix.CertiAkita.BookSponge
