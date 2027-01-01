import CryptixProofs.CertiAkita.LinkCoinCallsList

/-!
# BLAKE2b compression counts for the distinct input set

For an unkeyed personalized call the implementation uses one final
compression after floor((length - 1)/128) nonfinal blocks. At zero
length it compresses a single zero block. The budget charges one hash
per distinct address in the possible-trial list. It excludes the AIR,
PCS and any other verifier costs, and assumes no running-time model.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space place toDigest put put_size)
open LinkPath (Hash)
open LinkWire (Transcript)

def blocks (x : Space) : ℕ := (x.message.size - 1) / 128 + 1

theorem sign_blocks (d : Digest64) (s : Bool) (i : Fin 65536) (b : Fin 2) :
    blocks (signPlace d (signIndex s i b)) = 1 := by
  have msg : (signPlace d (signIndex s i b)).message = signPayload d s i b :=
    signPlace_index d s i b
  rw [blocks,msg,signPayload_size]

theorem session_blocks (r d : P3.Digest64) : blocks (sessionPlace r d) = 2 := by
  change ((put (put .empty r.toBytes) d.toBytes).size - 1) / 128 + 1 = 2
  rw [put_size,put_size,P3.Digest64.toBytes_size,P3.Digest64.toBytes_size,ByteArray.size_empty]

private theorem round_blocks (H : Hash) (wire : ByteArray) (initial : Digest64)
    (i : ℕ) {a : Space} (ha : a ∈ round H wire initial i) : blocks a = 1 := by
  rcases List.mem_cons.mp ha with rfl | rest
  · rw [blocks,parent,(LinkDigest.place_width _).2,LinkDigest.messageBytes]
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp rest
    rw [blocks,drawPlace,(LinkDigest.place_width _).2,LinkDigest.messageBytes]

private theorem signPair_blocks (seed : Digest64) (i : ℕ) {a : Space}
    (ha : a ∈ signPair seed i) : blocks a = 1 := by
  simp only [signPair,List.mem_append,List.mem_ofFn] at ha
  rcases ha with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> exact sign_blocks ..

theorem short_blocks (H : Hash) (wire : ByteArray) (nv : ℕ) (seed initial : Digest64)
    (a : Space) (mem : a ∈ short H wire nv seed initial) : blocks a = 1 := by
  simp only [short,List.mem_append,List.mem_flatMap,List.mem_ofFn] at mem
  rcases mem with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,_,m⟩ | ⟨i,_,m⟩
  · change ((counter seed (i.val/16) (i.val%16)).size - 1) / 128 + 1 = 1
    rw [counter_size]
  · change ((counter initial (i.val/16) (i.val%16)).size - 1) / 128 + 1 = 1
    rw [counter_size]
  · exact signPair_blocks seed i m
  · exact round_blocks H wire initial i m

private theorem all_one (xs : List Space) (one : ∀ a ∈ xs, blocks a = 1) :
    (xs.map blocks).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp one
    rw [List.map_cons,List.sum_cons,head,ih tail,List.length_cons,Nat.add_comm]

private theorem distinct_le (xs : List Space) :
    ∑ a ∈ xs.toFinset, blocks a ≤ (xs.map blocks).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases old : a ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem old]
      exact ih.trans (Nat.le_add_left ..)
    · rw [Finset.sum_insert old]
      exact Nat.add_le_add_left ih _

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript} (h : Receipt H nv ctx root air wire t)

def work := ∑ a ∈ support h, blocks a

theorem seed_blocks (h : Receipt H nv ctx root air wire t) :
    blocks (parent (.start (startKey h))) = (379 + air.size)/128 + 1 := by
  rw [blocks,parent,(LinkDigest.place_width _).2,LinkDigest.messageBytes]
  change (380 + air.size - 1) / 128 + 1 = _
  omega

theorem bind_blocks (h : Receipt H nv ctx root air wire t) :
    blocks (parent (.bind (bindKey h))) = 141 := by
  rw [blocks,parent,(LinkDigest.place_width _).2,LinkDigest.messageBytes]

theorem block_count (h : Receipt H nv ctx root air wire t) :
    ((all h).map blocks).sum = (379+air.size)/128 + 272 + 4*2^(nv/2) + 17*nv := by
  rw [all,List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
    seed_blocks,bind_blocks,session_blocks,
    all_one _ (short_blocks H wire nv (toDigest t.seed) (toDigest t.state0)),short_length]
  omega

theorem work_le (h : Receipt H nv ctx root air wire t) :
    work h ≤ (379+air.size)/128 + 272 + 4*2^(nv/2) + 17*nv :=
  (distinct_le (all h)).trans_eq (block_count h)

end Cryptix.CertiAkita.LinkCoin.Calls
