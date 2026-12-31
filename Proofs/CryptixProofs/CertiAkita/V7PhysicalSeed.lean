import CryptixProofs.CertiAkita.V7PhysicalState

/-!
# Initial and first full v7 absorption addresses

The standard v7 header appends three eight-byte base elements and the
64-byte verifying-key digest. The next pending message includes all
observations from the complete preamble, with no extra length, tag
or padding data inserted by the challenger.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open V7Duplex (Attempt)

theorem seed_size (cap : ℕ) (fri : FriParams) : (v7BatchSeedBytes cap fri).size = 89 := by
  have byte (n : ℕ) : (Wire.encU8 n).length = 1 := rfl
  have word (n : ℕ) : (Wire.encU64 n).length = 8 := rfl
  rw [v7BatchSeedBytes,ByteArray.size_append]
  simp only [ByteArray.size,List.size_toArray,List.length_append,byte,word]
  rfl

theorem init_size (cap : ℕ) (fri : FriParams) :
    (payload (initKey (v7BatchSeedBytes cap fri))).size = 161 := by
  rw [initKey,absorb_size,seed_size]

def observed : Obs → ByteArray
  | .base x => x.pushBytes ByteArray.empty
  | .ext x => x.pushBytes ByteArray.empty
  | .digest x => pushDigest64 ByteArray.empty x

def bytes : List Obs → ByteArray
  | [] => ByteArray.empty
  | o :: tail => observed o ++ bytes tail

theorem header_size (vk : Digest64) : (bytes (header vk)).size = 88 := by
  simp only [header,bytes,observeNat,observed,ByteArray.size_append,pushDigest64_size,
    Goldilocks.pushBytes,ByteArray.size_push,ByteArray.size_empty]

variable {s : State}

theorem observe_live (live : s.ok = true) (o : Obs) :
    v7BatchChallenger.observe s o = { s with inner := s.inner.observeBytes (observed o) } := by
  cases o <;> simp only [v7BatchChallenger,live,Bool.not_true,Bool.false_eq_true,ite_false] <;> rfl

theorem accumulated (live : s.ok = true) (os : List Obs) :
    let u := (v7BatchChallenger.observeAll s os).inner
    u.pending = s.inner.pending ++ bytes os ∧ u.state = s.inner.state ∧
      u.round = s.inner.round ∧ u.squeezeCtr = s.inner.squeezeCtr := by
  induction os generalizing s with
  | nil =>
    rw [bytes,ByteArray.append_empty]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons o os ih =>
    have next : (v7BatchChallenger.observe s o).ok = true :=
      (V7Duplex.observe_ok s o).trans live
    have r := ih next
    rw [observe_live live] at r
    rw [Challenger.observeAll,List.foldl_cons,observe_live live,bytes]
    rw [Challenger.observeAll] at r
    simp only [V7Challenger.observeBytes,ByteArray.append_assoc] at r ⊢
    exact r

variable (H : Hash) (seed : ByteArray) (vk : Digest64)

theorem initial_ok : (initial H seed vk).ok = true := by
  rw [initial,observations_eq,V7Duplex.observe_all_ok]

theorem initial_data :
    let c := (initial H seed vk).inner
    c.pending = bytes (header vk) ∧ c.state = H (initKey seed) ∧
      c.round = 0 ∧ c.squeezeCtr = 0 := by
  have info := accumulated (s := ⟨(seedCall seed).run H,true⟩) rfl (header vk)
  rw [initial,observations_eq]
  have clear : ((seedCall seed).run H).pending = ByteArray.empty := rfl
  dsimp only at info
  rw [clear,ByteArray.empty_append] at info
  exact info

theorem initial_pending_size : (v7BatchInit seed vk).inner.pending.size = 88 := by
  rw [←initial_eq,(initial_data concrete seed vk).1,header_size]

variable (sys : Sys) (a : Attempt)

def firstPending (sys : Sys) (vk : Digest64) (a : Attempt) :=
  bytes (header vk) ++ bytes (batchFirstMessage sys a.batch.preamble)

def firstInput (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) :=
  V7Duplex.zInput (challenger H) (start H sys vk) sys a

theorem firstInput_eq :
    firstInput concrete sys vk a =
      V7Duplex.zInput v7BatchChallenger (V7Duplex.start sys vk) sys a := by
  rw [firstInput,V7Duplex.zInput,start_eq,observations_eq,V7Duplex.zInput]

theorem first_live : (firstInput H sys vk a).ok = true := by
  rw [firstInput,V7Duplex.zInput,observations_eq,V7Duplex.observe_all_ok,start,initial_ok]

theorem first_valid : Valid (firstInput H sys vk a) := by
  rw [firstInput,V7Duplex.zInput,observations_eq]
  exact (valid_start H sys vk).observeAll _

theorem first_data :
    let c := (firstInput H sys vk a).inner
    c.pending = firstPending sys vk a ∧ c.state = H (initKey (v7BatchSeedBytes 0 sys.fri)) ∧
      c.round = 0 ∧ c.squeezeCtr = 0 := by
  have r := accumulated (initial_ok H (v7BatchSeedBytes 0 sys.fri) vk)
    (batchFirstMessage sys a.batch.preamble)
  obtain ⟨pending,state,round,ctr⟩ := initial_data H (v7BatchSeedBytes 0 sys.fri) vk
  rw [pending,state,round,ctr] at r
  rw [firstInput,V7Duplex.zInput,observations_eq,start]
  exact r

theorem first_nonempty : (firstInput H sys vk a).inner.pending.size ≠ 0 := by
  rw [(first_data H vk sys a).1,firstPending,ByteArray.size_append,header_size]
  omega

def nextKey (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) :=
  Key.absorb 1 (H (initKey (v7BatchSeedBytes 0 sys.fri))) (firstPending sys vk a)

def firstKey (sys : Sys) (vk : Digest64) (a : Attempt) := nextKey concrete sys vk a

theorem nextKey_eq :
    absorbKey (firstInput H sys vk a).inner = nextKey H sys vk a := by
  obtain ⟨pending,state,round,_⟩ := first_data H vk sys a
  rw [absorbKey,pending,state,round,UInt64.zero_add,nextKey]

theorem firstKey_eq :
    absorbKey (V7Duplex.zInput v7BatchChallenger (V7Duplex.start sys vk) sys a).inner =
      firstKey sys vk a := by
  rw [←firstInput_eq,nextKey_eq,firstKey]

theorem firstKey_size :
    (payload (firstKey sys vk a)).size =
      160 + (bytes (batchFirstMessage sys a.batch.preamble)).size := by
  rw [firstKey,nextKey,absorb_size,firstPending,ByteArray.size_append,header_size,←Nat.add_assoc]

end Cryptix.CertiAkita.V7.Physical
