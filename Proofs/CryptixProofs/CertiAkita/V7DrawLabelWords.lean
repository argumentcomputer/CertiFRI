import CryptixProofs.CertiAkita.V7PhysicalReceipt
import CryptixProofs.CertiAkita.V7PrefixWire
import CryptixProofs.CertiAkita.V7System

/-!
# Words in the first pending v7 absorption

Each base observation contributes its canonical eight little-endian
bytes. A natural-number observation agrees with the u64 length codec
only below the field characteristic. The commitment contributes exactly
eight words with no extra count in the physical message.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

abbrev Pre := BatchPreamble Goldilocks Digest64
abbrev Header := ShardHeader Goldilocks Digest64
abbrev BatchMessages := Array (BatchMessage Goldilocks)

theorem bytes_append (xs ys : List Obs) :
    bytes (xs ++ ys) = bytes xs ++ bytes ys := by
  induction xs with
  | nil => rw [List.nil_append,bytes,ByteArray.empty_append]
  | cons x xs ih => rw [List.cons_append,bytes,bytes,ih,ByteArray.append_assoc]

theorem integer (a : UInt64) :
    u64LEBytes a = encU64 a.toNat := by
  have eq : u64LEBytes a = Cryptix.CertiBlake2b.word64Bytes a := by
    simp [u64LEBytes,byteAt64,Cryptix.CertiBlake2b.word64Bytes]
  rw [eq,Cryptix.CertiBlake2b.word64Bytes_eq_encodeLittleEndian]
  rfl

theorem digest (d : Digest64) :
    (observed (.digest d)).data.toList = Prefix.words d := by
  simp only [observed,pushDigest64,pushU64LE_toList,integer,Prefix.words]
  rfl

theorem base (a : Goldilocks) :
    (observed (.base a)).data.toList = encFelt a := by
  rw [observed,Encoding.pushBytes_toList]
  change Cryptix.CertiBlake2b.word64Bytes a.val = encU64 a.val.toNat
  rw [Cryptix.CertiBlake2b.word64Bytes_eq_encodeLittleEndian]
  rfl

theorem natural {n : ℕ} (h : n < Goldilocks.order) :
    (observed (observeNat n)).data.toList = encU64 n := by
  rw [observeNat,base,encFelt]
  have cast := toModel_fieldOfNat goldilocks_refines n
  change Goldilocks.toZMod (fieldOfNat n) = (n : GoldilocksField) at cast
  have yes := congrArg ZMod.val cast
  unfold Goldilocks.toZMod at yes
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show (fieldOfNat n : Goldilocks).val.toNat < Goldilocks.order from Goldilocks.toNat_lt_order _),
    Nat.mod_eq_of_lt h] at yes
  rw [yes]

def activeWord (b : Bool) := encU64 (if b then 1 else 0)

theorem flag (b : Bool) :
    (observed (.base (if b then 1 else 0))).data.toList = activeWord b := by
  rw [base]
  cases b <;> rfl

theorem list_map {α : Type} (as : List α) (obs : α → Obs) (enc : α → List UInt8)
    (h : ∀ a ∈ as, (observed (obs a)).data.toList = enc a) :
    (bytes (as.map obs)).data.toList = as.flatMap enc := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,bytes,ByteArray.data_append,Array.toList_append,h a List.mem_cons_self,
      ih (List.forall_mem_cons.mp h).2,List.flatMap_cons]

theorem list_flat {α : Type} (as : List α) (obs : α → List Obs) (enc : α → List UInt8)
    (h : ∀ a ∈ as, (bytes (obs a)).data.toList = enc a) :
    (bytes (as.flatMap obs)).data.toList = as.flatMap enc := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons,bytes_append,ByteArray.data_append,Array.toList_append,
      h a List.mem_cons_self,ih (List.forall_mem_cons.mp h).2,List.flatMap_cons]

theorem active (xs : Array Bool) :
    (bytes (activeMessage xs)).data.toList = encMany activeWord xs :=
  list_map _ _ _ (fun a _ => flag a)

theorem values (xs : Array Goldilocks) :
    (bytes (xs.toList.map .base)).data.toList = encMany encFelt xs :=
  list_map _ _ _ (fun a _ => base a)

theorem logs (xs : Array ℕ) (fit : ∀ x ∈ xs, x < Goldilocks.order) :
    (bytes (xs.toList.map observeNat)).data.toList = encMany encU64 xs :=
  list_map _ _ _ (fun a h => natural (fit a (Array.mem_toList_iff.mp h)))

theorem claims (cs : Array (Array Goldilocks))
    (count : cs.size < Goldilocks.order) (small : ∀ r ∈ cs, r.size < Goldilocks.order) :
    (bytes (claimsMessage cs)).data.toList = encClaims cs := by
  rw [claimsMessage,bytes,ByteArray.data_append,Array.toList_append,natural count,
    encClaims,encVec]
  rw [List.append_cancel_left_eq,encMany]
  apply list_flat
  intro r hr
  rw [bytes,ByteArray.data_append,Array.toList_append,
    natural (small r (Array.mem_toList_iff.mp hr)),values,encVec]

def messages (ms : BatchMessages) : List Obs :=
  observeNat ms.size :: ms.toList.flatMap (fun m =>
    observeNat m.args.size :: m.args.toList.map .base ++ [.base m.multiplicity])

theorem message_bytes (ms : BatchMessages)
    (count : ms.size < Goldilocks.order) (small : ∀ m ∈ ms, m.args.size < Goldilocks.order) :
    (bytes (messages ms)).data.toList = encMessages ms := by
  rw [messages,bytes,ByteArray.data_append,Array.toList_append,natural count,
    encMessages,encVec]
  rw [List.append_cancel_left_eq,encMany]
  apply list_flat
  intro m hm
  simp only [bytes_append,bytes,ByteArray.data_append,Array.toList_append,
    natural (small m (Array.mem_toList_iff.mp hm)),values,
    base,encBatchMessage,encVec,List.append_assoc,
    show ByteArray.empty.data.toList = [] from rfl,List.append_nil]

end Cryptix.CertiAkita.V7.DrawLabel
