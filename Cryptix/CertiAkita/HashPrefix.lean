import Cryptix.CertiBlake2b.Proofs

/-!
# Reusable BLAKE2b-512 state for nonce searches

All complete prefix blocks are compressed as nonfinal blocks. The
caller must append a nonempty suffix, such as a four-byte nonce.
The saved counter includes only the completed blocks.
-/

namespace Cryptix.CertiAkita.HashPrefix

open Cryptix.CertiBlake2b

structure Prepared where
  state : Digest64
  lo : UInt64
  hi : UInt64
  tail : ByteArray

/-- Process the fixed part once and keep fewer than 128 pending bytes. -/
def prepare (personal pre : ByteArray) : Prepared :=
  let n := pre.size / 128
  let c := chainBlocks (initState512 .empty personal) (fun i => bytesBlock pre (128*i)) 0 0 0 n
  ⟨c.1, c.2.1, c.2.2, pre.extract (128*n) pre.size⟩

/-- Hash the pending bytes and a nonempty suffix with the saved state.
Reusing a prepared value never changes the original byte counter. -/
def resume (p : Prepared) (rest : ByteArray) : Digest64 :=
  let suffix := p.tail ++ rest
  hashBlocksFrom p.state p.lo p.hi suffix.size (fun i => bytesBlock suffix (128*i))

theorem tail_size (personal pre : ByteArray) :
    (prepare personal pre).tail.size = pre.size % 128 := by
  simp only [prepare, ByteArray.size_extract, Nat.min_self]
  omega

/-- Split off `count` nonfinal blocks whenever at least one byte
remains. Keep both halves of the counter through every compression. -/
private theorem consume (blocks : Nat → Block) (count : Nat) (h : Digest64)
    (lo hi : UInt64) (start len : Nat) (more : 128 * count < len) :
    hashBlocksFrom h lo hi len (fun i => blocks (start+i)) =
      let c := chainBlocks h blocks lo hi start count
      hashBlocksFrom c.1 c.2.1 c.2.2 (len - 128*count)
        (fun i => blocks (start+count+i)) := by
  induction count generalizing h lo hi start len with
  | zero => simp only [chainBlocks_zero, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
  | succ n ih =>
    rw [hashBlocksFrom_step _ _ _ _ _ (by omega), chainBlocks_succ]
    dsimp only
    rw [show (fun i => blocks (start+(i+1))) = (fun i => blocks (start+1+i)) by
      funext i; congr 1; omega]
    rw [ih _ _ _ _ _ (by omega), show len - 128 - 128*n = len - 128*(n+1) by omega,
      show start+1+n = start+(n+1) by omega]
    simp only [Nat.add_zero]

private theorem suffix (pre rest : ByteArray) {i : Nat} (h : i ≤ pre.size) :
    (pre ++ rest).extract i (pre ++ rest).size = pre.extract i pre.size ++ rest := by
  rw [ByteArray.extract_eq_extract_append_extract pre.size h (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl ByteArray.size_append]

/-- The prepared state includes only nonfinal blocks. In particular
an aligned prefix followed by a nonce leaves the nonce for finalization. -/
theorem resume_eq (personal pre rest : ByteArray) (hne : 0 < rest.size) :
    resume (prepare personal pre) rest = hashWithPersonal personal (pre ++ rest) := by
  let n := pre.size / 128
  let h := initState512 .empty personal
  let blocks := fun i => bytesBlock (pre ++ rest) (128*i)
  have fit : 128 * n ≤ pre.size := by unfold n; omega
  have eq : chainBlocks h blocks 0 0 0 n =
      chainBlocks h (fun i => bytesBlock pre (128*i)) 0 0 0 n := by
    apply chainBlocks_congr
    intro i hi
    exact bytesBlock_append_left (by omega)
  have split := consume blocks n h 0 0 0 (pre ++ rest).size (by rw [ByteArray.size_append]; omega)
  simp only [Nat.zero_add, eq] at split
  refine Eq.trans ?_ split.symm
  have block : (fun i => bytesBlock (pre.extract (128*n) pre.size ++ rest) (128*i)) =
      (fun i => blocks (n+i)) := by
    funext i
    rw [← suffix pre rest fit, bytesBlock_eq_of_extract_suffix]
    exact congrArg (bytesBlock (pre ++ rest)) (Nat.mul_add 128 n i).symm
  have len : (pre.extract (128*n) pre.size ++ rest).size = (pre ++ rest).size - 128*n := by
    rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_self, ByteArray.size_append]
    omega
  simp only [resume, prepare, show pre.size / 128 = n from rfl, len, block]
  rfl

end Cryptix.CertiAkita.HashPrefix
