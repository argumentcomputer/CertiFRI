import CryptixProofs.CertiWHIR.Exec.Hop3Rom.ArithSubs

/-!
# Certified Micro-VM `BLAKE2b-512` Core Streamer & `Val`-Slice Hasher (`Hop 3`)

Formalizes and certifies the core `BLAKE2b-512` streaming engine and `Val`-slice hasher
from `vm_stdlib.rs` (exact `469e747` bytecode parity):

1. **Pure RFC 7693 Lazy-Flush Algebra:** `b2NumFull`, `blockWord`, `u64AsWordCell`,
   `chainBlocks` monotonicity/step lemmas, `hashWithInit_from_lazy`, and exact
   `v7ClaimDigest64` / `Goldilocks.pushBytes` byte-packing bridge.
2. **`B2StreamInv` RAM Invariant:** Exact correspondence between the Micro-VM's lazy-flush
   RAM cursors (`BLK_TOTAL_BYTES`, `BLK_IS_FIRST`, `BLK_DOM_OR_HPREV`, `BLK_WORD_IDX`,
   `BLK_BYTE_IN_WORD`, `BLK_TMP`, `BLK_BYTE_MUL`, `BLK_CUR_LO/HI`, `BLK_W[0..15]`) and
   any absorbed byte list `bs : List UInt8` (`bs.length < 2^32`).
3. **Certified Subroutines (`ExecLeadsP`):**
   - `emitAllocB2H` (`8` instrs)
   - `emitB2CompressInitClean` (`13` instrs)
   - `emitSubB2Feed5Pairs` (`148` instrs) & `emitSubB2Feed8Pairs` (`100` instrs)
   - `emitSubB2ZeroBlk` (`33` instrs)
   - `emitSubB2Init` (`35` instrs)
   - `emitSubB2FlushBlock` (`111` instrs)
   - `emitSubB2Finalize` (`76` instrs) → proves `tape.b2Table (mem RET0).c0.toNat =
     Blake2b.hashWithInit (blake2bDomainH0 domId) ⟨bs.toArray⟩`!
   - `emitSubB2HashValSlice` (`295` instrs) → proves exact equivalence to
     `Blake2b.hashWithInit (blake2bDomainH0 domId) (vals.foldl Goldilocks.pushBytes .empty)`,
     directly discharging `v7ClaimDigest64` in Phase 2!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Pure RFC 7693 Lazy-Flush Algebra & `ByteArray` Bridge -/

/-- Pack `(lo32, hi32)` into a `UInt64` word (`lo32 ||| (hi32 <<< 32)`). -/
@[inline] def b2PackU32 (lo hi : Nat) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

/-- Encode a `UInt64` word into the Micro-VM's `[lo32, hi32, 0, 0, 0]` `Ext5` cell layout. -/
@[inline] def u64AsWordCell (w : UInt64) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat (w.toNat % 2 ^ 32), Goldilocks.ofNat (w.toNat / 2 ^ 32),
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Index the `i`-th `UInt64` word of a 16-word `Blake2b.Block`. -/
def blockWord (b : Block) : Nat → UInt64
  | 0 => b.m0   | 1 => b.m1   | 2 => b.m2   | 3 => b.m3
  | 4 => b.m4   | 5 => b.m5   | 6 => b.m6   | 7 => b.m7
  | 8 => b.m8   | 9 => b.m9   | 10 => b.m10 | 11 => b.m11
  | 12 => b.m12 | 13 => b.m13 | 14 => b.m14 | 15 => b.m15
  | _ => 0

theorem block_ext_of_words {b1 b2 : Block}
    (h : ∀ w < 16, blockWord b1 w = blockWord b2 w) : b1 = b2 := by
  cases b1; cases b2
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have h8 := h 8 (by decide); have h9 := h 9 (by decide)
  have h10 := h 10 (by decide); have h11 := h 11 (by decide)
  have h12 := h 12 (by decide); have h13 := h 13 (by decide)
  have h14 := h 14 (by decide); have h15 := h 15 (by decide)
  simp only [blockWord] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

theorem blockWord_zero (w : Nat) : blockWord Block.zero w = 0 := by
  match w with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => rfl

theorem blockWord_bytesBlock (bytes : ByteArray) (off w : Nat) (hw : w < 16) :
    blockWord (bytesBlock bytes off) w = word64 bytes (off + 8 * w) := by
  have hc : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨
      w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem bytesBlock_empty : bytesBlock ⟨#[ ]⟩ 0 = Block.zero := by
  apply block_ext_of_words; intro w hw
  rw [blockWord_bytesBlock _ _ _ hw, blockWord_zero]
  simp [word64, byteOrZero, ByteArray.size]

theorem packTableBlock_eq_of_pairs (pt : Nat → UInt64 × UInt64) (h : Nat) (b : Block)
    (hp : ∀ p < 8, pt (8 * h + p) = (blockWord b (2 * p), blockWord b (2 * p + 1))) :
    packTableBlock pt h = b := by
  have h0 := hp 0 (by decide); have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide); have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide); have h5 := hp 5 (by decide)
  have h6 := hp 6 (by decide); have h7 := hp 7 (by decide)
  cases b
  simp only [packTableBlock, blockWord, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem nat_lor_mul_pow2' (k a b : Nat) (ha : a < 2 ^ k) :
    (a ||| (2 ^ k * b)) = a + 2 ^ k * b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [h2]
    have hmod : (a ||| 2 * (2 ^ k * b)) % 2 = a % 2 := by
      have h0 : (a ||| 2 * (2 ^ k * b)).testBit 0 = a.testBit 0 := by simp [Nat.testBit_zero]
      simp only [Nat.testBit_zero, decide_eq_decide] at h0; omega
    have hdiv : (a ||| 2 * (2 ^ k * b)) / 2 = (a / 2) ||| (2 ^ k * b) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two, Nat.testBit_lor, Nat.testBit_lor,
          ← Nat.testBit_div_two, ← Nat.testBit_div_two, Nat.mul_div_right _ (by decide)]
    have hih := ih (a / 2) (by rw [Nat.pow_succ] at ha; omega)
    omega

theorem b2PackU32_of_u64 (w : UInt64) :
    b2PackU32 (w.toNat % 2 ^ 32) (w.toNat / 2 ^ 32) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (b2PackU32 (w.toNat % 2 ^ 32) (w.toNat / 2 ^ 32)).toNat = w.toNat
  have hlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hlo : w.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : w.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hnat : ∀ x : Nat, x < 2 ^ 32 → x.toUInt64.toNat = x := fun x hx => by
    simp [Nat.toUInt64]; omega
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have hsh : ((w.toNat / 2 ^ 32).toUInt64 <<< (32 : UInt64)).toNat = 2 ^ 32 * (w.toNat / 2 ^ 32) := by
    rw [UInt64.toNat_shiftLeft, hnat _ hhi, h32, Nat.shiftLeft_eq]
    have hmul : (w.toNat / 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hmul, Nat.mul_comm]
  rw [b2PackU32, UInt64.toNat_or, hnat _ hlo, hsh, nat_lor_mul_pow2' 32 _ _ hlo]
  omega

theorem u64AsWordCell_zero : u64AsWordCell 0 = GoldilocksExt5.zero := rfl

/-- Number of non-final 128-byte blocks flushed before the final block in lazy-flush mode. -/
@[inline] def b2NumFull (len : Nat) : Nat :=
  if len = 0 then 0 else (len - 1) / 128

theorem b2NumFull_zero : b2NumFull 0 = 0 := rfl

theorem b2NumFull_le_rem (len : Nat) :
    128 * b2NumFull len ≤ len ∧ len - 128 * b2NumFull len ≤ 128 := by
  unfold b2NumFull
  split
  · subst_vars; decide
  · omega

theorem addCounter_u32 (a d : Nat) (h : a + d < 2 ^ 32) :
    addCounter a.toUInt64 0 d.toUInt64 = ((a + d).toUInt64, 0) := by
  have ha : a.toUInt64.toNat = a := by simp [Nat.toUInt64]; omega
  have hd : d.toUInt64.toNat = d := by simp [Nat.toUInt64]; omega
  have had : (a + d).toUInt64.toNat = a + d := by simp [Nat.toUInt64]; omega
  have hsum : a.toUInt64 + d.toUInt64 = (a + d).toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (a.toUInt64 + d.toUInt64).toNat = (a + d).toUInt64.toNat
    rw [UInt64.toNat_add, ha, hd, had, Nat.mod_eq_of_lt (by omega)]
  have hnotlt : ¬ ((a + d).toUInt64 < a.toUInt64) := by
    rw [UInt64.lt_iff_toNat_lt, had, ha]; omega
  unfold addCounter
  simp only [hsum, hnotlt, ↓reduceIte]

theorem chainBlocks_congr (h : Digest64) (b1 b2 : Nat → Block) (tLo tHi : UInt64) (s n : Nat)
    (heq : ∀ i < n, b1 (s + i) = b2 (s + i)) :
    chainBlocks h b1 tLo tHi s n = chainBlocks h b2 tLo tHi s n := by
  induction n generalizing h tLo tHi s with
  | zero => rfl
  | succ n ih =>
    simp only [chainBlocks]
    have h0 : b1 s = b2 s := by simpa using heq 0 (by omega)
    rw [h0]
    exact ih _ _ _ (s + 1) fun i hi => by
      have := heq (i + 1) (by omega)
      have hass : s + (i + 1) = s + 1 + i := by omega
      rwa [hass] at this

theorem chainBlocks_split_last (h : Digest64) (b : Nat → Block) (tLo tHi : UInt64) (s n : Nat) :
    chainBlocks h b tLo tHi s (n + 1) =
      let (h1, t1, t2) := chainBlocks h b tLo tHi s n
      let (t1', t2') := addCounter t1 t2 128
      (compress h1 (b (s + n)) t1' t2' false, t1', t2') := by
  induction n generalizing h tLo tHi s with
  | zero => simp [chainBlocks]
  | succ n ih =>
    conv_lhs => rw [chainBlocks]
    conv_rhs => rw [chainBlocks]
    dsimp only
    rw [ih _ _ _ (s + 1)]
    have hass : s + 1 + n = s + (n + 1) := by omega
    rw [hass]

theorem chainBlocks_tLo (h : Digest64) (b : Nat → Block) (s n : Nat)
    (ht : 128 * n < 2 ^ 32) :
    (chainBlocks h b 0 0 s n).2 = ((128 * n).toUInt64, 0) := by
  induction n with
  | zero => simp [chainBlocks]
  | succ n ih =>
    rw [chainBlocks_split_last]
    have hprev := ih (by omega)
    rcases hcb : chainBlocks h b 0 0 s n with ⟨h1, t1, t2⟩
    rw [hcb] at hprev
    simp only [Prod.mk.injEq] at hprev
    rcases hprev with ⟨rfl, rfl⟩
    dsimp only
    have h128 : (128 : UInt64) = (128 : Nat).toUInt64 := rfl
    rw [h128, addCounter_u32 (128 * n) 128 (by omega)]
    have hmul : 128 * n + 128 = 128 * (n + 1) := by omega
    simp [hmul]

theorem hashWithInit_from_lazy (h0 : Digest64) (bs : ByteArray) (hlen : bs.size < 2 ^ 32) :
    let nf := b2NumFull bs.size
    let hPre := (chainBlocks h0 (fun i => bytesBlock bs (128 * i)) 0 0 0 nf).1
    compress hPre (bytesBlock bs (128 * nf)) bs.size.toUInt64 0 true =
      hashWithInit h0 bs := by
  unfold hashWithInit hashBlocksFrom
  by_cases h0s : bs.size = 0
  · simp only [h0s, b2NumFull, ↓reduceIte, chainBlocks, Nat.mul_zero]
    have hb : bytesBlock bs 0 = Block.zero := by
      apply block_ext_of_words; intro w hw
      rw [blockWord_bytesBlock _ _ _ hw, blockWord_zero]
      simp [word64, byteOrZero, h0s]
    rw [hb]; rfl
  · simp only [h0s, b2NumFull, ↓reduceIte]
    set nf := (bs.size - 1) / 128
    have hnf : 128 * nf < bs.size := by omega
    have hct := chainBlocks_tLo h0 (fun i => bytesBlock bs (128 * i)) 0 nf (by omega)
    rcases hcb : chainBlocks h0 (fun i => bytesBlock bs (128 * i)) 0 0 0 nf with ⟨hPre, tLo, tHi⟩
    rw [hcb] at hct
    simp only [Prod.mk.injEq] at hct
    rcases hct with ⟨rfl, rfl⟩
    rw [addCounter_u32 (128 * nf) (bs.size - 128 * nf) (by omega)]
    have hadd : 128 * nf + (bs.size - 128 * nf) = bs.size := by omega
    simp [hadd]

/-- Bridge between `blake2bDomainH0` (VM domain IDs) and `Blake2bDomain.hashBytes`. -/
theorem blake2bDomainH0_v7Vk :
    blake2bDomainH0 16 = Blake2bDomain.v7VerifyingKey.initState := rfl

theorem blake2bDomainH0_v7VkAuth :
    blake2bDomainH0 24 = Blake2bDomain.v7VkAuth.initState := rfl

theorem blake2bDomain_hashBytes_eq (dom : Blake2bDomain) (bs : ByteArray) :
    dom.hashBytes bs = Blake2b.hashWithInit dom.initState bs := rfl

/-- ByteArray concatenation of `Goldilocks.pushBytes` over a slice of `Val`s. -/
def pushValsBytes (vals : List Goldilocks) : ByteArray :=
  vals.foldl Goldilocks.pushBytes ByteArray.empty

theorem pushValsBytes_size (vals : List Goldilocks) :
    (pushValsBytes vals).size = 8 * vals.length := by
  have hpush : ∀ (acc : ByteArray) (a : Goldilocks),
      (Goldilocks.pushBytes acc a).size = acc.size + 8 := fun acc a => by
    simp [Goldilocks.pushBytes, ByteArray.size_push]
  have haux : ∀ (acc : ByteArray) (xs : List Goldilocks),
      (xs.foldl Goldilocks.pushBytes acc).size = acc.size + 8 * xs.length := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldl_cons, List.length_cons, ih, hpush]; omega
  simpa [pushValsBytes] using haux ByteArray.empty vals

theorem byteOrZero_push_lt (acc : ByteArray) (b : UInt8) (i : Nat) (hi : i < acc.size) :
    byteOrZero (acc.push b) i = byteOrZero acc i := by
  simp only [byteOrZero, ByteArray.size_push]
  have hi' : i < acc.size + 1 := by omega
  simp only [hi, hi', ↓reduceDIte]
  exact ByteArray.get_push_lt acc b i hi

theorem byteOrZero_push_eq (acc : ByteArray) (b : UInt8) :
    byteOrZero (acc.push b) acc.size = b := by
  simp only [byteOrZero, ByteArray.size_push, Nat.lt_succ_self, ↓reduceDIte]
  exact ByteArray.get_push_eq acc b

theorem byteOrZero_pushVals_lt (acc : ByteArray) (xs : List Goldilocks) (i : Nat) (hi : i < acc.size) :
    byteOrZero (xs.foldl Goldilocks.pushBytes acc) i = byteOrZero acc i := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hsz : acc.size + 8 = (Goldilocks.pushBytes acc x).size := by
      simp [Goldilocks.pushBytes, ByteArray.size_push]
    rw [ih (Goldilocks.pushBytes acc x) (by omega)]
    unfold Goldilocks.pushBytes
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ hi]

theorem word64_pushBytes_here (acc : ByteArray) (a : Goldilocks) :
    word64 (Goldilocks.pushBytes acc a) acc.size = a.val := by
  unfold word64 Goldilocks.pushBytes
  have h0 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) acc.size = a.val.toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_eq]
  have h1 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 1) = (a.val >>> 8).toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show acc.size + 1 = (acc.push a.val.toUInt8).size by simp [ByteArray.size_push],
        byteOrZero_push_eq]
  have h2 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 2) = (a.val >>> 16).toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show acc.size + 2 = ((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).size by
          simp [ByteArray.size_push],
        byteOrZero_push_eq]
  have h3 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 3) = (a.val >>> 24).toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show acc.size + 3 = (((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push
          (a.val >>> 16).toUInt8).size by simp [ByteArray.size_push],
        byteOrZero_push_eq]
  have h4 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 4) = (a.val >>> 32).toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show acc.size + 4 = ((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push
          (a.val >>> 16).toUInt8).push (a.val >>> 24).toUInt8).size by simp [ByteArray.size_push],
        byteOrZero_push_eq]
  have h5 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 5) = (a.val >>> 40).toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show acc.size + 5 = (((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push
          (a.val >>> 16).toUInt8).push (a.val >>> 24).toUInt8).push
          (a.val >>> 32).toUInt8).size by simp [ByteArray.size_push],
        byteOrZero_push_eq]
  have h6 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 6) = (a.val >>> 48).toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show acc.size + 6 = ((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push
          (a.val >>> 16).toUInt8).push (a.val >>> 24).toUInt8).push
          (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).size by simp [ByteArray.size_push],
        byteOrZero_push_eq]
  have h7 : byteOrZero
      ((((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push (a.val >>> 16).toUInt8).push
        (a.val >>> 24).toUInt8).push (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
        (a.val >>> 48).toUInt8).push (a.val >>> 56).toUInt8) (acc.size + 7) = (a.val >>> 56).toUInt8 := by
    rw [show acc.size + 7 = (((((((acc.push a.val.toUInt8).push (a.val >>> 8).toUInt8).push
          (a.val >>> 16).toUInt8).push (a.val >>> 24).toUInt8).push
          (a.val >>> 32).toUInt8).push (a.val >>> 40).toUInt8).push
          (a.val >>> 48).toUInt8).size by simp [ByteArray.size_push],
        byteOrZero_push_eq]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  -- Reconstruct any `w : UInt64` from its 8 LE bytes purely in `Nat` using `nat_lor_mul_pow2'`!
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  set w := a.val
  have hwLt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hbyte : ∀ s : UInt64, s.toNat < 64 → s.toNat % 8 = 0 →
      (((w >>> s).toUInt8.toUInt64) <<< s).toNat = 2 ^ s.toNat * ((w.toNat / 2 ^ s.toNat) % 256) := by
    intro s hs _
    have hsm : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
    have hbn : (w >>> s).toUInt8.toUInt64.toNat = (w.toNat / 2 ^ s.toNat) % 256 := by
      rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hsm, Nat.shiftRight_eq_div_pow]
    have hblt : (w.toNat / 2 ^ s.toNat) % 256 < 256 := Nat.mod_lt _ (by decide)
    have hprod : ((w.toNat / 2 ^ s.toNat) % 256) * 2 ^ s.toNat < 2 ^ 64 := by
      have hs56 : s.toNat ≤ 56 := by omega
      have hp : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hs56
      have : ((w.toNat / 2 ^ s.toNat) % 256) * 2 ^ s.toNat < 256 * 2 ^ 56 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hblt (Nat.pow_pos (by decide)))
          (Nat.mul_le_mul_left 256 hp)
      omega
    rw [UInt64.toNat_shiftLeft, hbn, hsm, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod, Nat.mul_comm]
  have hb0 : w.toUInt8.toUInt64.toNat = w.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  change (w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt64 <<< 16) ||| ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((w >>> 32).toUInt8.toUInt64 <<< 32) ||| ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((w >>> 48).toUInt8.toUInt64 <<< 48) ||| ((w >>> 56).toUInt8.toUInt64 <<< 56)).toNat = w.toNat
  simp only [UInt64.toNat_or, hb0,
    hbyte 8 (by decide) (by decide), hbyte 16 (by decide) (by decide),
    hbyte 24 (by decide) (by decide), hbyte 32 (by decide) (by decide),
    hbyte 40 (by decide) (by decide), hbyte 48 (by decide) (by decide),
    hbyte 56 (by decide) (by decide),
    show (8 : UInt64).toNat = 8 from rfl, show (16 : UInt64).toNat = 16 from rfl,
    show (24 : UInt64).toNat = 24 from rfl, show (32 : UInt64).toNat = 32 from rfl,
    show (40 : UInt64).toNat = 40 from rfl, show (48 : UInt64).toNat = 48 from rfl,
    show (56 : UInt64).toNat = 56 from rfl]
  rw [nat_lor_mul_pow2' 8 _ _ (by omega : w.toNat % 256 < 2 ^ 8),
      nat_lor_mul_pow2' 16 _ _ (by omega),
      nat_lor_mul_pow2' 24 _ _ (by omega),
      nat_lor_mul_pow2' 32 _ _ (by omega),
      nat_lor_mul_pow2' 40 _ _ (by omega),
      nat_lor_mul_pow2' 48 _ _ (by omega),
      nat_lor_mul_pow2' 56 _ _ (by omega)]
  omega

theorem word64_pushValsBytes (vals : List Goldilocks) (idx : Nat) :
    word64 (pushValsBytes vals) (8 * idx) =
      if h : idx < vals.length then (vals[idx]'h).val else 0 := by
  by_cases hlt : idx < vals.length
  · simp only [hlt, ↓reduceDIte]
    have hsplit : vals = vals.take idx ++ (vals[idx]'hlt :: vals.drop (idx + 1)) := by
      have h1 := List.take_append_drop idx vals
      have h2 : vals.drop idx = (vals[idx]'hlt) :: vals.drop (idx + 1) := List.drop_eq_getElem_cons hlt
      rw [← h2]; exact h1.symm
    have hfold : pushValsBytes vals =
        (vals.drop (idx + 1)).foldl Goldilocks.pushBytes
          (Goldilocks.pushBytes (pushValsBytes (vals.take idx)) (vals[idx]'hlt)) := by
      unfold pushValsBytes
      conv_lhs => rw [hsplit]
      rw [List.foldl_append, List.foldl_cons]
    have hsz : (pushValsBytes (vals.take idx)).size = 8 * idx := by
      rw [pushValsBytes_size, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hsz1 : (Goldilocks.pushBytes (pushValsBytes (vals.take idx)) (vals[idx]'hlt)).size =
        8 * idx + 8 := by
      simp [Goldilocks.pushBytes, ByteArray.size_push, hsz]
    rw [hfold]
    unfold word64
    repeat rw [byteOrZero_pushVals_lt _ _ _ (by omega)]
    rw [← hsz]
    exact word64_pushBytes_here (pushValsBytes (vals.take idx)) (vals[idx]'hlt)
  · simp only [hlt, ↓reduceDIte]
    have hge : (pushValsBytes vals).size ≤ 8 * idx := by
      rw [pushValsBytes_size]; omega
    unfold word64 byteOrZero
    have hlt0 : ¬ 8 * idx < (pushValsBytes vals).size := by omega
    have hlt1 : ¬ 8 * idx + 1 < (pushValsBytes vals).size := by omega
    have hlt2 : ¬ 8 * idx + 2 < (pushValsBytes vals).size := by omega
    have hlt3 : ¬ 8 * idx + 3 < (pushValsBytes vals).size := by omega
    have hlt4 : ¬ 8 * idx + 4 < (pushValsBytes vals).size := by omega
    have hlt5 : ¬ 8 * idx + 5 < (pushValsBytes vals).size := by omega
    have hlt6 : ¬ 8 * idx + 6 < (pushValsBytes vals).size := by omega
    have hlt7 : ¬ 8 * idx + 7 < (pushValsBytes vals).size := by omega
    simp [hlt0, hlt1, hlt2, hlt3, hlt4, hlt5, hlt6, hlt7]

theorem blockWord_pushValsBytes (vals : List Goldilocks) (blkIdx w : Nat) (hw : w < 16) :
    blockWord (bytesBlock (pushValsBytes vals) (128 * blkIdx)) w =
      if h : 16 * blkIdx + w < vals.length then (vals[16 * blkIdx + w]'h).val else 0 := by
  rw [blockWord_bytesBlock _ _ _ hw]
  have hmul : 128 * blkIdx + 8 * w = 8 * (16 * blkIdx + w) := by omega
  rw [hmul, word64_pushValsBytes]

/-- Exact connection to `Hop3Air.v7ClaimDigest64`! -/
theorem v7ClaimDigest64_eq_pushValsBytes (claims : Array (Array Goldilocks)) :
    v7ClaimDigest64 claims =
      Blake2b.hashWithInit (blake2bDomainH0 16)
        (pushValsBytes (claims.toList.flatMap Array.toList)) := by
  unfold v7ClaimDigest64 pushValsBytes
  rw [blake2bDomainH0_v7Vk, blake2bDomain_hashBytes_eq]
  congr 1
  have hflat : ∀ (acc : ByteArray) (rows : List (Array Goldilocks)),
      rows.foldl (fun a row => row.foldl Goldilocks.pushBytes a) acc =
        (rows.flatMap Array.toList).foldl Goldilocks.pushBytes acc := by
    intro acc rows
    induction rows generalizing acc with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, Array.foldl_toList]
      exact ih _
  rw [← Array.foldl_toList]
  exact hflat ByteArray.empty claims.toList

/-! ## 2. Exact `B2StreamInv` RAM Invariant -/

/-- Memory footprint owned by the BLAKE2b core streamer (`B2_NEXT_H`, `BLK_*`, `B2_S0..S1`, `SCRATCH0`, `RET0`, `S14`). -/
def B2StreamFootprint (a : Nat) : Prop :=
  a = Ram.B2_NEXT_H ∨ a = Ram.SCRATCH0 ∨ a = Ram.RET0 ∨
  a = Ram.B2_S0 ∨ a = Ram.B2_S1 ∨ a = StdRam.S14 ∨
  a = Ram.BLK_TOTAL_BYTES ∨ a = Ram.BLK_IS_FIRST ∨ a = Ram.BLK_DOM_OR_HPREV ∨
  a = Ram.BLK_LAST_H ∨ a = Ram.BLK_WORD_IDX ∨ a = Ram.BLK_BYTE_IN_WORD ∨
  a = Ram.BLK_CUR_LO ∨ a = Ram.BLK_CUR_HI ∨ a = Ram.BLK_BYTE_MUL ∨ a = Ram.BLK_TMP ∨
  (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 16)

/-- Exact lazy-flush RAM invariant matching `vm_stdlib.rs::emit_sub_b2_streamer` on byte list `bs`. -/
def B2StreamInv (tape : VmTape) (mem : Nat → GoldilocksExt5)
    (domId : Nat) (bs : List UInt8) : Prop :=
  domId < numBlake2bDomains ∧ bs.length < 2 ^ 32 ∧
  let nf := b2NumFull bs.length
  let rem := bs.length - 128 * nf
  let widx := rem / 8
  let biw := rem % 8
  let blk := bytesBlock ⟨bs.toArray⟩ (128 * nf)
  mem Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat bs.length) ∧
  mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if nf = 0 then 1 else 0)) ∧
  (if nf = 0 then
    mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (Goldilocks.ofNat domId)
   else
    tape.b2Table (mem Ram.BLK_DOM_OR_HPREV).c0.toNat =
      (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf).1) ∧
  mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx) ∧
  mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat biw) ∧
  mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat (if biw < 4 then 0 else 1)) ∧
  mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat (256 ^ (biw % 4))) ∧
  (∀ w < widx, mem (Ram.BLK_W + w) = u64AsWordCell (blockWord blk w)) ∧
  (∀ w, widx ≤ w → w < 16 → mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
  (if widx < 16 then
    mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord blk widx).toNat % 2 ^ 32)) ∧
    mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord blk widx).toNat / 2 ^ 32))
   else
    mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
    mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0))

/-! ## 3. Exact `469e747` Bytecode Emitters for BLAKE2b Core Subroutines -/

/-- Length of `Core.emitAllocB2H` (`8` instrs). -/
@[simp] theorem emitAllocB2H_length : emitAllocB2H.length = 8 := by
  simp [emitAllocB2H]

/-- Exact `micro_vm::emit_b2_compress_init_clean` for RAM-stored `(h, tLo, dp)` (`13` instrs). -/
def emitB2CompressInitClean (hAddr tAddr : Nat) (f0 isFirst : Bool) (dpAddr : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [ insLoadMem dpAddr, insMovFromR0 3,
    insLoadMem tAddr, insMovFromR0 2,
    insLoadMem hAddr, insMovToR0 2, insMovFromR0 1 ] ++
  emitSetReg 2 (if f0 then 1 else 0) ++
  [ insExt5GetLimb 0, insB2CompressInit isFirst ]

@[simp] theorem emitB2CompressInitClean_length (h t : Nat) (f0 f1 : Bool) (dp : Nat) :
    (emitB2CompressInitClean h t f0 f1 dp).length = 13 := by
  simp [emitB2CompressInitClean, emitSetReg]

/-- Exact `vm_stdlib::emit_feed_u32_blk_pair` (`24` instrs for `p = 0`, `25` for `p > 0`). -/
def emitFeedU32BlkPair (p : Nat) : List VmInstr :=
  emitSetReg 1 0 ++
  [ insLoadMem (Ram.BLK_W + 2 * p), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
    insLoadMem Ram.B2_S1 ] ++
  (if p > 0 then [insAddi p] else []) ++
  [ insExt5FromR0, insMovToR0 3, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0,
    insStoreMem Ram.SCRATCH0,
    insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
    insLoadMem Ram.SCRATCH0, insExt5GetLimb 1, insMovFromR0 1,
    insExt5GetLimb 2, insExt5MulXAddR0, insExt5GetLimb 1, insB2FeedU32Pair ]

@[simp] theorem emitFeedU32BlkPair_length (p : Nat) :
    (emitFeedU32BlkPair p).length = if p > 0 then 25 else 24 := by
  by_cases hp : p > 0 <;> simp [emitFeedU32BlkPair, emitSetReg, hp]

/-- Exact `vm_stdlib::sub_b2_feed_blk_w_5pairs` (`148` instrs). -/
def emitSubB2Feed5Pairs : List VmInstr :=
  emitPushRa ++
  emitFeedU32BlkPair 0 ++ emitFeedU32BlkPair 1 ++ emitFeedU32BlkPair 2 ++
  emitFeedU32BlkPair 3 ++ emitFeedU32BlkPair 4 ++
  emitPopRaAndRet

@[simp] theorem emitSubB2Feed5Pairs_length : emitSubB2Feed5Pairs.length = 148 := by
  simp [emitSubB2Feed5Pairs]

/-- Exact `vm_stdlib::sub_b2_feed_blk_w_8pairs` (`100` instrs). -/
def emitSubB2Feed8Pairs (feed5Pc : Nat) : List VmInstr :=
  emitPushRa ++ [insJal feed5Pc] ++
  emitFeedU32BlkPair 5 ++ emitFeedU32BlkPair 6 ++ emitFeedU32BlkPair 7 ++
  emitPopRaAndRet

@[simp] theorem emitSubB2Feed8Pairs_length (f5 : Nat) : (emitSubB2Feed8Pairs f5).length = 100 := by
  simp [emitSubB2Feed8Pairs]

/-- Exact `vm_stdlib::emit_zero_blk_w` (`20` instrs). -/
def emitZeroBlkW : List VmInstr :=
  emitSetReg 1 Ram.BLK_W ++ [insMoviNat 0, insExt5FromR0] ++
  [ insStoreMem 0, insStoreMem 1, insStoreMem 2, insStoreMem 3,
    insStoreMem 4, insStoreMem 5, insStoreMem 6, insStoreMem 7,
    insStoreMem 8, insStoreMem 9, insStoreMem 10, insStoreMem 11,
    insStoreMem 12, insStoreMem 13, insStoreMem 14, insStoreMem 15 ]

@[simp] theorem emitZeroBlkW_length : emitZeroBlkW.length = 20 := by
  simp [emitZeroBlkW, emitSetReg]

/-- Exact `vm_stdlib::sub_b2_zero_blk` (`33` instrs). -/
def emitSubB2ZeroBlk : List VmInstr :=
  emitZeroBlkW ++ emitSetReg 1 0 ++
  [ insMoviNat 0, insExt5FromR0,
    insStoreMem Ram.BLK_WORD_IDX, insStoreMem Ram.BLK_BYTE_IN_WORD,
    insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insRet ]

@[simp] theorem emitSubB2ZeroBlk_length : emitSubB2ZeroBlk.length = 33 := by
  simp [emitSubB2ZeroBlk, emitSetReg]

/-- Exact `vm_stdlib::sub_b2_init` (`35` instrs). -/
def emitSubB2Init (zeroBlkPc : Nat) : List VmInstr :=
  emitPushRa ++ [insJal zeroBlkPc] ++ emitSetReg 1 0 ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
    insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_IS_FIRST,
    insLoadMem Ram.ARG0, insStoreMem Ram.BLK_DOM_OR_HPREV ] ++
  emitPopRaAndRet

@[simp] theorem emitSubB2Init_length (z : Nat) : (emitSubB2Init z).length = 35 := by
  simp [emitSubB2Init, emitSetReg]

/-- Exact `vm_stdlib::sub_b2_flush_block` (`111` instrs). -/
def emitSubB2FlushBlock (entryPc feed8Pc zeroBlkPc : Nat) : List VmInstr :=
  let firstF0Pc := entryPc + 48
  let contPc := entryPc + 62
  let contF0Pc := entryPc + 78
  let afterCompPc := entryPc + 91
  let skipZeroPc := entryPc + 101
  emitPushRa ++ emitAllocB2H ++
  [ insExt5FromR0, insStoreMem Ram.BLK_LAST_H, insScaleR0 8 0,
    insExt5FromR0, insStoreMem Ram.B2_S1, insJal feed8Pc ] ++
  emitSetReg 1 0 ++ [insLoadMem Ram.BLK_IS_FIRST, insBeq 1 contPc] ++
  [insLoadMem Ram.B2_S0, insBeq 1 firstF0Pc] ++
  emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES true true Ram.BLK_DOM_OR_HPREV ++
  [insJmp afterCompPc] ++
  emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES false true Ram.BLK_DOM_OR_HPREV ++
  [insJmp afterCompPc] ++
  [insLoadMem Ram.B2_S0, insBeq 1 contF0Pc] ++
  emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES true false Ram.BLK_DOM_OR_HPREV ++
  [insJmp afterCompPc] ++
  emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES false false Ram.BLK_DOM_OR_HPREV ++
  emitSetReg 1 0 ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_IS_FIRST,
    insLoadMem Ram.BLK_LAST_H, insStoreMem Ram.BLK_DOM_OR_HPREV,
    insLoadMem Ram.B2_S0, insBne 1 skipZeroPc, insJal zeroBlkPc ] ++
  emitPopRaAndRet

@[simp] theorem emitSubB2FlushBlock_length (e f8 z : Nat) :
    (emitSubB2FlushBlock e f8 z).length = 111 := by
  simp [emitSubB2FlushBlock, emitSetReg]

/-- Exact `vm_stdlib::sub_b2_finalize` (`76` instrs). -/
def emitSubB2Finalize (entryPc flushPc : Nat) : List VmInstr :=
  let flushLbl := entryPc + 51
  emitPushRa ++
  emitLoadAbs Ram.BLK_BYTE_IN_WORD ++ emitBeqImm 0 flushLbl ++
  emitLoadAbs Ram.BLK_CUR_HI ++ [insExt5FromR0] ++ emitStoreAbs StdRam.S14 ++
  emitLoadAbs Ram.BLK_CUR_LO ++ [insMovFromR0 2] ++ emitLoadAbs StdRam.S14 ++
  [insMovToR0 2, insExt5MulXAddR0] ++ emitStoreAbs StdRam.S14 ++
  emitLoadAbs Ram.BLK_WORD_IDX ++ [insAddi Ram.BLK_W, insMovFromR0 2] ++
  emitLoadAbs StdRam.S14 ++ [insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
  [insMoviNat 1] ++ emitStoreR0Abs Ram.B2_S0 ++ [insJal flushPc] ++
  emitLoadAbs Ram.BLK_LAST_H ++ emitStoreR0Abs Ram.RET0 ++
  emitPopRaAndRet

@[simp] theorem emitSubB2Finalize_length (e fl : Nat) :
    (emitSubB2Finalize e fl).length = 76 := by
  simp [emitSubB2Finalize]

/-- One unrolled pair (`p ∈ 0..7`) in `sub_b2_hash_val_slice`'s 16-`Val` fast path. -/
def emitHvsFastPair (p : Nat) : List VmInstr :=
  (if p > 0 then emitSetReg 1 0 else []) ++
  [ insLoadMem StdRam.S1, insMovFromR0 1,
    insLoadMem (2 * p + 1), insMovFromR0 2,
    insLoadMem (2 * p), insMovFromR0 1,
    insMovToR0 3, insB2FeedValPair ] ++
  (if p < 7 then [insAddi 1, insMovFromR0 3] else [])

@[simp] theorem emitHvsFastPair_length (p : Nat) :
    (emitHvsFastPair p).length =
      (if p > 0 then 2 else 0) + 8 + (if p < 7 then 2 else 0) := by
  by_cases h1 : p > 0 <;> by_cases h2 : p < 7 <;> simp [emitHvsFastPair, emitSetReg, h1, h2]

/-- Exact `vm_stdlib::sub_b2_hash_val_slice` (`295` instrs). -/
def emitSubB2HashValSlice (entryPc : Nat) : List VmInstr :=
  let blkPc := entryPc + 17
  let partialPc := entryPc + 146
  let pairPc := entryPc + 151
  let w0ZeroPc := entryPc + 178
  let w1Pc := entryPc + 181
  let w1ZeroPc := entryPc + 202
  let feedPc := entryPc + 205
  let compPc := entryPc + 220
  let midContPc := entryPc + 238
  let nextBlkPc := entryPc + 251
  let lastPc := entryPc + 259
  let lastContPc := entryPc + 275
  let donePc := entryPc + 288
  -- Prologue (`0..17`):
  emitSetReg 1 0 ++
  [ insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15,
    insLoadMem Ram.ARG0, insStoreMem StdRam.S0,
    insLoadMem Ram.ARG1, insStoreMem StdRam.S1,
    insLoadMem Ram.ARG2, insStoreMem StdRam.S2,
    insMoviNat 1, insExt5FromR0, insStoreMem StdRam.S3,
    insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S4 ] ++
  -- `blkPc` (`+17`):
  emitAllocB2H ++
  [ insExt5FromR0, insStoreMem StdRam.S5, insScaleR0 8 0, insExt5FromR0, insStoreMem StdRam.S6,
    insLoadMem StdRam.S2, insSubi 16, insSplitU64 splitModeU32, insMoviNat 0, insBne 1 partialPc ] ++
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S2, insSubi 16, insExt5FromR0, insStoreMem StdRam.S2,
    insLoadMem StdRam.S4, insAddi 128, insExt5FromR0, insStoreMem StdRam.S4,
    insLoadMem StdRam.S6, insMovFromR0 3 ] ++
  emitHvsFastPair 0 ++ emitHvsFastPair 1 ++ emitHvsFastPair 2 ++ emitHvsFastPair 3 ++
  emitHvsFastPair 4 ++ emitHvsFastPair 5 ++ emitHvsFastPair 6 ++ emitHvsFastPair 7 ++
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S1, insAddi 16, insExt5FromR0, insStoreMem StdRam.S1, insJmp compPc ] ++
  -- `partialPc` (`+146`):
  emitSetReg 1 0 ++ [insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S7] ++
  -- `pairPc` (`+151`):
  emitSetReg 1 0 ++ [insLoadMem StdRam.S7, insMovFromR0 2, insMoviNat 8, insBeq 2 compPc] ++
  [ insLoadMem StdRam.S2, insBeq 1 w0ZeroPc,
    insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
    insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4,
    insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
    insMovToR0 3, insMovFromR0 1, insLoadMem 0 ] ++
  emitSetReg 1 0 ++ [insStoreMem StdRam.S8, insJmp w1Pc] ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S8 ] ++
  -- `w1Pc` (`+181`):
  [ insLoadMem StdRam.S2, insBeq 1 w1ZeroPc,
    insSubi 1, insExt5FromR0, insStoreMem StdRam.S2,
    insLoadMem StdRam.S4, insAddi 8, insExt5FromR0, insStoreMem StdRam.S4,
    insLoadMem StdRam.S1, insMovFromR0 3, insAddi 1, insExt5FromR0, insStoreMem StdRam.S1,
    insMovToR0 3, insMovFromR0 1, insLoadMem 0 ] ++
  emitSetReg 1 0 ++ [insStoreMem StdRam.S9, insJmp feedPc] ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S9 ] ++
  -- `feedPc` (`+205`):
  [ insLoadMem StdRam.S7, insMovFromR0 2, insAddi 1, insExt5FromR0, insStoreMem StdRam.S7,
    insLoadMem StdRam.S6, insAddR 2, insMovFromR0 3,
    insLoadMem StdRam.S9, insMovFromR0 2,
    insLoadMem StdRam.S8, insMovFromR0 1,
    insMovToR0 3, insB2FeedValPair, insJmp pairPc ] ++
  -- `compPc` (`+220`):
  [ insLoadMem StdRam.S2, insBeq 1 lastPc,
    insLoadMem StdRam.S3, insBeq 1 midContPc ] ++
  emitB2CompressInitClean StdRam.S5 StdRam.S4 false true StdRam.S0 ++ [insJmp nextBlkPc] ++
  emitB2CompressInitClean StdRam.S5 StdRam.S4 false false StdRam.S0 ++
  -- `nextBlkPc` (`+251`):
  emitSetReg 1 0 ++
  [ insMoviNat 0, insExt5FromR0, insStoreMem StdRam.S3,
    insLoadMem StdRam.S5, insStoreMem StdRam.S0, insJmp blkPc ] ++
  -- `lastPc` (`+259`):
  [ insLoadMem StdRam.S3, insBeq 1 lastContPc ] ++
  emitB2CompressInitClean StdRam.S5 StdRam.S4 true true StdRam.S0 ++ [insJmp donePc] ++
  emitB2CompressInitClean StdRam.S5 StdRam.S4 true false StdRam.S0 ++
  -- `donePc` (`+288`):
  emitSetReg 1 0 ++
  [ insLoadMem StdRam.S5, insStoreMem Ram.RET0,
    insLoadMem StdRam.S15, insMovFromR0 3, insRet ]

private theorem emitSetReg_1_len (v : Nat) : (emitSetReg 1 v).length = 2 := by
  simp [emitSetReg]

@[simp] theorem emitSubB2HashValSlice_length (e : Nat) : (emitSubB2HashValSlice e).length = 295 := by
  unfold emitSubB2HashValSlice
  simp only [List.length_append, emitAllocB2H_length, emitHvsFastPair_length,
    emitB2CompressInitClean_length, emitSetReg_1_len]
  rfl

/-! ## 4. Certified `ExecLeadsP` Proofs for Core BLAKE2b Macros & Subroutines -/

section CoreProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem zero_add_small {a : Nat} (ha : a < 300) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]

private theorem exec_moviStoreR0_core {pc val addr : Nat}
    (hord : addr < Goldilocks.order)
    (hcode : CodeAt prog pc ([insMoviNat val] ++ emitStoreR0Abs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6) (fun _ => True)
      (fun st0 st1 => st1 = { st0 with
        step := st0.step + 6, pc := pc + 6,
        r0 := Goldilocks.ofNat val, r1 := Goldilocks.ofNat addr,
        e := GoldilocksExt5.embed (Goldilocks.ofNat val),
        mem := memWrite st0.mem addr (GoldilocksExt5.embed (Goldilocks.ofNat val)) }) := by
  have h0 := exec_moviNat (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    val (codeAt_head hcode)
  have h1 := exec_emitStoreR0Abs (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    hord (by simpa using codeAt_append_right hcode)
  exact execLeadsP_trans_S h0 (fun _ _ _ _ => trivial) h1.toS fun st0 st1 st2 _ hq0 hq1 => by
    subst hq0; subst hq1; rfl

/-- Certified `emitAllocB2H`: returns `h = (mem B2_NEXT_H).c0` in `r0`, increments `B2_NEXT_H` by `26`,
leaves `r1 = 0`, and preserves `r3` and all RAM outside `B2_NEXT_H`. -/
theorem exec_emitAllocB2H {pc : Nat}
    (hcode : CodeAt prog pc emitAllocB2H) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 8) (fun _ => True)
      (fun st0 st1 =>
        let h := (st0.mem Ram.B2_NEXT_H).c0
        st1.r0 = h ∧ st1.r1 = Goldilocks.ofNat 0 ∧ st1.r3 = st0.r3 ∧
        st1.mem = memWrite st0.mem Ram.B2_NEXT_H
          (GoldilocksExt5.embed (h.add (Goldilocks.ofNat 26)))) := by
  intro fuel st0 hpc _ hrun0
  have hcodeR : CodeAt prog pc (emitSetReg 1 0 ++
      [insLoadMem Ram.B2_NEXT_H, insMovFromR0 2, insAddi 26, insExt5FromR0,
       insStoreMem Ram.B2_NEXT_H, insMovToR0 2]) := hcode
  have ⟨hc0, hr1⟩ := codeAt_split hcodeR (n := 2)
  have hA := zero_add_small (a := Ram.B2_NEXT_H) (by decide)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_loadMem (codeAt_head hr1) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hr1)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_addi 26 (codeAt_head (codeAt_tail (codeAt_tail hr1))) f3 st3 hpc3 trivial hrun3
  have hs4_eq : st4.r0 = (st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat 26) ∧
      st4.r1 = Goldilocks.ofNat 0 ∧ st4.r2 = (st0.mem Ram.B2_NEXT_H).c0 ∧
      st4.r3 = st0.r3 ∧ st4.mem = st0.mem := by
    rw [hq4, hq3, hq2, hq1]; simp [VmState.setReg, hA]
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hr1)))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ :=
    exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hr1)))))
      f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_movToR0 2 (by decide)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hr1))))))
      f6 st6 hpc6 trivial hrun6
  refine ⟨f7, st7, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega, by clear * - hpc7; omega, ?_, hrun7⟩
  rw [hq7, hq6, hq5]; simp [VmState.getReg, hs4_eq.1, hs4_eq.2.1, hs4_eq.2.2.1, hs4_eq.2.2.2.1,
    hs4_eq.2.2.2.2, hA]

/-- Certified `emitB2CompressInitClean`: enforces exact RFC 7693 compression of
`packTableBlock tape.packTable h` into `tape.b2Table h` with zero RAM writes! -/
theorem exec_emitB2CompressInitClean {pc hAddr tAddr dpAddr : Nat} {f0 isFirst : Bool}
    (hh : hAddr < 300) (ht : tAddr < 300) (hdp : dpAddr < 300)
    (hcode : CodeAt prog pc (emitB2CompressInitClean hAddr tAddr f0 isFirst dpAddr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 13) (fun _ => True)
      (fun st0 st1 =>
        let h := (st0.mem hAddr).c0.toNat
        let t := (st0.mem tAddr).c0.toNat
        let dp := (st0.mem dpAddr).c0.toNat
        t < 2 ^ 32 ∧ (isFirst = true → dp < numBlake2bDomains) ∧
        tape.b2Table h =
          Blake2b.compress
            (if isFirst then blake2bDomainH0 dp else tape.b2Table dp)
            (packTableBlock tape.packTable h) t.toUInt64 0 f0 ∧
        st1.mem = st0.mem) := by
  intro fuel st0 hpc _ hrun0
  have hcodeR : CodeAt prog pc (emitSetReg 1 0 ++
      ([insLoadMem dpAddr, insMovFromR0 3, insLoadMem tAddr, insMovFromR0 2,
        insLoadMem hAddr, insMovToR0 2, insMovFromR0 1] ++
      (emitSetReg 2 (if f0 then 1 else 0) ++ [insExt5GetLimb 0, insB2CompressInit isFirst]))) := by
    simpa only [emitB2CompressInitClean, List.append_assoc] using hcode
  have ⟨hc0, hr1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcMid, hr2⟩ := codeAt_split hr1 (n := 7)
  have ⟨hcSet2, hcTail⟩ := codeAt_split (codeAt_reidx (pc + 9) hr2 (by clear * -; omega)) (n := 2)
  have hAh := zero_add_small hh
  have hAt := zero_add_small ht
  have hAd := zero_add_small hdp
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_loadMem (codeAt_head hcMid) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcMid)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ :=
    exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcMid))) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcMid))))
      f4 st4 hpc4 trivial hrun4
  have hs5_eq : st5.r1 = Goldilocks.ofNat 0 ∧ st5.r2 = (st0.mem tAddr).c0 ∧
      st5.r3 = (st0.mem dpAddr).c0 ∧ st5.mem = st0.mem := by
    rw [hq5, hq4, hq3, hq2, hq1]; simp [VmState.setReg, hAt, hAd]
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ :=
    exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid)))))
      f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_movToR0 2 (by decide)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid))))))
      f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_movFromR0 1 (by decide)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcMid)))))))
      f7 st7 hpc7 trivial hrun7
  have hs8_eq : st8.r1 = (st0.mem tAddr).c0 ∧ st8.r3 = (st0.mem dpAddr).c0 ∧
      st8.e = st0.mem hAddr ∧ st8.mem = st0.mem := by
    rw [hq8, hq7, hq6]; simp [VmState.setReg, VmState.getReg, hs5_eq.1, hs5_eq.2.1, hs5_eq.2.2.1,
      hs5_eq.2.2.2, hAh]
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 9) (dst := 2) (val := if f0 then 1 else 0) (by decide) (by decide)
      hcSet2 f8 st8 (by clear * - hpc8; omega) trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
    exec_ext5GetLimb 0 (by decide) (codeAt_head hcTail) f9 st9 hpc9 trivial hrun9
  have hs10_eq : st10.r0 = (st0.mem hAddr).c0 ∧ st10.r1 = (st0.mem tAddr).c0 ∧
      st10.r2 = Goldilocks.ofNat (if f0 then 1 else 0) ∧ st10.r3 = (st0.mem dpAddr).c0 ∧
      st10.mem = st0.mem := by
    rw [hq10, hq9]; simp [VmState.setReg, ext5GetLimb, hs8_eq.1, hs8_eq.2.1, hs8_eq.2.2.1, hs8_eq.2.2.2]
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨htLt, _, hdom, hcomp, hq11⟩, hrun11⟩ :=
    exec_b2CompressInit isFirst (codeAt_head (codeAt_tail hcTail)) f10 st10 hpc10 trivial hrun10
  have hf0Eq : (Goldilocks.ofNat (if f0 then 1 else 0) == Goldilocks.one) = f0 := by
    cases f0 <;> decide
  simp only [hs10_eq.1, hs10_eq.2.1, hs10_eq.2.2.1, hs10_eq.2.2.2.1, hf0Eq] at htLt hdom hcomp
  refine ⟨f11, st11,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11; omega,
    by clear * - hpc11; omega, ⟨htLt, hdom, hcomp, by rw [hq11, hs10_eq.2.2.2.2]⟩, hrun11⟩

/-- Certified `emitFeedU32BlkPair p`: feeds `(BLK_W[2*p], BLK_W[2*p+1])` into
`tape.packTable (pair_base + p)` and preserves RAM outside `SCRATCH0`. -/
theorem exec_emitFeedU32BlkPair {pc p : Nat} (hp : p < 8)
    (hcode : CodeAt prog pc (emitFeedU32BlkPair p)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + (if p > 0 then 25 else 24))
      (fun st => (st.mem Ram.B2_S1).c0.toNat + p < Goldilocks.order)
      (fun st0 st1 =>
        let pb := (st0.mem Ram.B2_S1).c0.toNat
        let c0 := st0.mem (Ram.BLK_W + 2 * p)
        let c1 := st0.mem (Ram.BLK_W + 2 * p + 1)
        c0.c0.toNat < 2 ^ 32 ∧ c0.c1.toNat < 2 ^ 32 ∧
        c1.c0.toNat < 2 ^ 32 ∧ c1.c1.toNat < 2 ^ 32 ∧
        tape.packTable (pb + p) =
          (b2PackU32 c0.c0.toNat c0.c1.toNat, b2PackU32 c1.c0.toNat c1.c1.toNat) ∧
        MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st0.mem st1.mem) := by
  intro fuel st0 hpc hOrd hrun0
  have hcodeR : CodeAt prog pc (emitSetReg 1 0 ++
      ([insLoadMem (Ram.BLK_W + 2 * p), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
        insLoadMem Ram.B2_S1] ++
      ((if p > 0 then [insAddi p] else []) ++
      [insExt5FromR0, insMovToR0 3, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0,
       insStoreMem Ram.SCRATCH0,
       insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
       insLoadMem Ram.SCRATCH0, insExt5GetLimb 1, insMovFromR0 1,
       insExt5GetLimb 2, insExt5MulXAddR0, insExt5GetLimb 1, insB2FeedU32Pair]))) := by
    simpa only [emitFeedU32BlkPair, List.append_assoc] using hcode
  have ⟨hc0, hr1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcHead, hr2⟩ := codeAt_split hr1 (n := 5)
  have hA0 := zero_add_small (a := Ram.BLK_W + 2 * p) (by unfold Ram.BLK_W; omega)
  have hA1 := zero_add_small (a := Ram.BLK_W + 2 * p + 1) (by unfold Ram.BLK_W; omega)
  have hAS1 := zero_add_small (a := Ram.B2_S1) (by decide)
  have hAScr := zero_add_small (a := Ram.SCRATCH0) (by decide)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hc0 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_loadMem (codeAt_head hcHead) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcHead)) f2 st2 hpc2 trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcHead)))
      f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcHead))))
      f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, hq6⟩, hrun6⟩ :=
    exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcHead)))))
      f5 st5 hpc5 trivial hrun5
  have hs6_eq : st6.r0 = (st0.mem Ram.B2_S1).c0 ∧ st6.r1 = Goldilocks.ofNat 0 ∧
      st6.r2 = (st0.mem (Ram.BLK_W + 2 * p)).c0 ∧ st6.r3 = (st0.mem (Ram.BLK_W + 2 * p)).c1 ∧
      st6.mem = st0.mem := by
    rw [hq6, hq5, hq4, hq3, hq2, hq1]; simp [VmState.setReg, ext5GetLimb, hA0, hAS1]
  -- Optional `addi p` (when `p > 0`) landing at `pcM = pc + (if p > 0 then 8 else 7)`.
  set pcM := pc + (if p > 0 then 8 else 7)
  have hmid : ∃ fm stm, fm ≤ f6 ∧ st6.step ≤ stm.step ∧ stm.pc = pcM ∧
      stm.r0 = (st0.mem Ram.B2_S1).c0.add (Goldilocks.ofNat p) ∧
      stm.r1 = Goldilocks.ofNat 0 ∧
      stm.r2 = (st0.mem (Ram.BLK_W + 2 * p)).c0 ∧
      stm.r3 = (st0.mem (Ram.BLK_W + 2 * p)).c1 ∧
      stm.mem = st0.mem ∧
      CodeAt prog pcM
        [insExt5FromR0, insMovToR0 3, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0,
         insStoreMem Ram.SCRATCH0,
         insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
         insLoadMem Ram.SCRATCH0, insExt5GetLimb 1, insMovFromR0 1,
         insExt5GetLimb 2, insExt5MulXAddR0, insExt5GetLimb 1, insB2FeedU32Pair] ∧
      runMicroVmFuel prog pubIo memSize tape fm stm = some true := by
    by_cases hp0 : p > 0
    · have hr2' : CodeAt prog (pc + 7) (insAddi p ::
          [insExt5FromR0, insMovToR0 3, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0,
           insStoreMem Ram.SCRATCH0,
           insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
           insLoadMem Ram.SCRATCH0, insExt5GetLimb 1, insMovFromR0 1,
           insExt5GetLimb 2, insExt5MulXAddR0, insExt5GetLimb 1, insB2FeedU32Pair]) := by
        simpa only [hp0, ↓reduceIte, List.cons_append, List.nil_append] using
          codeAt_reidx (pc + 7) hr2 (by clear * -; omega)
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_addi p (codeAt_head hr2') f6 st6 (by clear * - hpc6; omega) trivial hrun6
      have hpcM : pcM = pc + 8 := by simp [pcM, hp0]
      refine ⟨fa, sta, Nat.le_of_lt hfa, Nat.le_of_lt hsa, by omega,
        by rw [hqa, hs6_eq.1], by rw [hqa, hs6_eq.2.1], by rw [hqa, hs6_eq.2.2.1],
        by rw [hqa, hs6_eq.2.2.2.1], by rw [hqa, hs6_eq.2.2.2.2], ?_, hruna⟩
      simpa only [hpcM] using codeAt_reidx (pc + 8) (codeAt_tail hr2') (by clear * -; omega)
    · have hpz : p = 0 := by omega
      have hpcM : pcM = pc + 7 := by simp [pcM, hp0]
      refine ⟨f6, st6, Nat.le_refl _, Nat.le_refl _, by omega,
        by rw [hs6_eq.1, hpz, gl_ofNat_zero, gl_add_zero],
        hs6_eq.2.1, hs6_eq.2.2.1, hs6_eq.2.2.2.1, hs6_eq.2.2.2.2, ?_, hrun6⟩
      simpa only [hp0, ↓reduceIte, List.nil_append, hpcM] using
        codeAt_reidx (pc + 7) hr2 (by clear * -; omega)
  obtain ⟨fm, stm, hfm, hsm, hpcm, hmR0, hmR1, hmR2, hmR3, hmMem, hcTail, hrunm⟩ := hmid
  set pid := (st0.mem Ram.B2_S1).c0.add (Goldilocks.ofNat p)
  set c0 := st0.mem (Ram.BLK_W + 2 * p)
  set c1 := st0.mem (Ram.BLK_W + 2 * p + 1)
  have ⟨hcT6, hcT11⟩ := codeAt_split (show CodeAt prog pcM
      ([insExt5FromR0, insMovToR0 3, insExt5MulXAddR0, insMovToR0 2, insExt5MulXAddR0,
        insStoreMem Ram.SCRATCH0] ++
       [insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
        insLoadMem Ram.SCRATCH0, insExt5GetLimb 1, insMovFromR0 1,
        insExt5GetLimb 2, insExt5MulXAddR0, insExt5GetLimb 1, insB2FeedU32Pair]) from hcTail) (n := 6)
  obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ := exec_ext5FromR0 (codeAt_head hcT6) fm stm hpcm trivial hrunm
  obtain ⟨fb, stb, hfb, hsb, hpcb, hqb, hrunb⟩ :=
    exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail hcT6)) fa sta hpca trivial hruna
  obtain ⟨fc, stc, hfc, hsc, hpcc, hqc, hrunc⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail hcT6))) fb stb hpcb
      (by rw [hqb, hqa]; rfl) hrunb
  obtain ⟨fd, std, hfd, hsd, hpcd, hqd, hrund⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcT6))))
      fc stc hpcc trivial hrunc
  obtain ⟨fe, ste, hfe, hse, hpce, hqe, hrune⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcT6)))))
      fd std hpcd (by rw [hqd, hqc, hqb, hqa]; rfl) hrund
  obtain ⟨ff, stf, hff, hsf, hpcf, ⟨_, hqf⟩, hrunf⟩ :=
    exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcT6))))))
      fe ste hpce trivial hrune
  have hsf_eq : stf.r1 = Goldilocks.ofNat 0 ∧
      stf.mem = memWrite st0.mem Ram.SCRATCH0 ⟨c0.c0, c0.c1, pid, Goldilocks.zero, Goldilocks.zero⟩ := by
    rw [hqf, hqe, hqd, hqc, hqb, hqa]
    simp [VmState.getReg, GoldilocksExt5.embed, hmR0, hmR1, hmR2, hmR3, hmMem, hAScr, pid, c0]
  have ⟨hcU5, hcU6⟩ := codeAt_split (show CodeAt prog (pcM + 6)
      ([insLoadMem (Ram.BLK_W + 2 * p + 1), insMovFromR0 2, insExt5GetLimb 1, insMovFromR0 3,
        insLoadMem Ram.SCRATCH0] ++
       [insExt5GetLimb 1, insMovFromR0 1, insExt5GetLimb 2, insExt5MulXAddR0,
        insExt5GetLimb 1, insB2FeedU32Pair]) from hcT11) (n := 5)
  obtain ⟨fg, stg, hfg, hsg, hpcg, ⟨_, hqg⟩, hrung⟩ :=
    exec_loadMem (codeAt_head hcU5) ff stf (by clear * - hpcf; omega) trivial hrunf
  obtain ⟨fh, sth, hfh, hsh, hpch, hqh, hrunh⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcU5)) fg stg hpcg trivial hrung
  obtain ⟨fi, sti, hfi, hsi, hpci, hqi, hruni⟩ :=
    exec_ext5GetLimb 1 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcU5))) fh sth hpch trivial hrunh
  obtain ⟨fj, stj, hfj, hsj, hpcj, hqj, hrunj⟩ :=
    exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcU5))))
      fi sti hpci trivial hruni
  obtain ⟨fk, stk, hfk, hsk, hpck, ⟨_, hqk⟩, hrunk⟩ :=
    exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcU5)))))
      fj stj hpcj trivial hrunj
  have hScrNeW1 : Ram.BLK_W + 2 * p + 1 ≠ Ram.SCRATCH0 := by unfold Ram.BLK_W Ram.SCRATCH0; omega
  have hsk_eq : stk.r2 = c1.c0 ∧ stk.r3 = c1.c1 ∧
      stk.e = ⟨c0.c0, c0.c1, pid, Goldilocks.zero, Goldilocks.zero⟩ ∧ stk.mem = stf.mem := by
    rw [hqk, hqj, hqi, hqh, hqg]
    simp [VmState.setReg, ext5GetLimb, hsf_eq.1, hsf_eq.2, hA1, hAScr,
      memWrite_ne hScrNeW1, memWrite_same, c1]
  obtain ⟨fl, stl, hfl, hsl, hpcl, hql, hrunl⟩ :=
    exec_ext5GetLimb 1 (by decide) (codeAt_head hcU6) fk stk (by clear * - hpck; omega) trivial hrunk
  obtain ⟨fn, stn, hfn, hsn, hpcn, hqn, hrunn⟩ :=
    exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcU6)) fl stl hpcl trivial hrunl
  obtain ⟨fo, sto, hfo, hso, hpco, hqo, hruno⟩ :=
    exec_ext5GetLimb 2 (by decide) (codeAt_head (codeAt_tail (codeAt_tail hcU6))) fn stn hpcn trivial hrunn
  obtain ⟨fp, stp, hfp, hsp, hpcp, hqp, hrunp⟩ :=
    exec_ext5MulXAddR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcU6)))) fo sto hpco
      (by rw [hqo, hqn, hql, hsk_eq.2.2.1]; rfl) hruno
  obtain ⟨fq, stq, hfq, hsq, hpcq, hqq, hrunq⟩ :=
    exec_ext5GetLimb 1 (by decide)
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcU6)))))
      fp stp hpcp trivial hrunp
  have hsq_eq : stq.r0 = c0.c0 ∧ stq.r1 = c0.c1 ∧ stq.r2 = c1.c0 ∧ stq.r3 = c1.c1 ∧
      stq.e.c0 = pid ∧ stq.mem = stf.mem := by
    rw [hqq, hqp, hqo, hqn, hql]
    simp [VmState.setReg, ext5GetLimb, hsk_eq.1, hsk_eq.2.1, hsk_eq.2.2.1, hsk_eq.2.2.2]
  obtain ⟨fr, str, hfr, hsr, hpcr, ⟨hc00, hc01, hc10, hc11, hpack, hqr⟩, hrunr⟩ :=
    exec_b2FeedU32Pair
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcU6))))))
      fq stq hpcq trivial hrunq
  have hpidNat : pid.toNat = (st0.mem Ram.B2_S1).c0.toNat + p := by
    dsimp only [pid]
    rw [gl_add_toNat_of_lt (by rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]; exact hOrd),
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)]
  simp only [hsq_eq.1, hsq_eq.2.1, hsq_eq.2.2.1, hsq_eq.2.2.2.1, hsq_eq.2.2.2.2.1, hpidNat] at hc00 hc01 hc10 hc11 hpack
  refine ⟨fr, str,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hfm hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfl hfn hfo hfp hfq hfr; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hsm hsa hsb hsc hsd hse hsf hsg hsh hsi hsj hsk hsl hsn hso hsp hsq hsr; omega,
    by clear * - hpcr; dsimp only [pcM] at hpcr; by_cases hp0 : p > 0 <;>
      simp only [hp0, ↓reduceIte] at hpcr ⊢ <;> omega,
    ⟨hc00, hc01, hc10, hc11, hpack, ?_⟩, hrunr⟩
  intro a ha
  rw [hqr, hsq_eq.2.2.2.2.2, hsf_eq.2, memWrite_ne ha]

/-- Certified `sub_b2_feed_blk_w_5pairs` (`148` instrs).
Frames every address outside `{SP, SCRATCH0}` and stack slots `[sp .. CALL_STACK_BASE + 32)`,
so nested callers preserve their saved `RA` at `< sp` automatically! -/
theorem exec_subB2Feed5Pairs {pc retPc sp : Nat}
    (hret : retPc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hcode : CodeAt prog pc emitSubB2Feed5Pairs) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        (st.mem Ram.B2_S1).c0.toNat + 8 < Goldilocks.order ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp))
      (fun st0 st1 =>
        let pb := (st0.mem Ram.B2_S1).c0.toNat
        (∀ p < 5,
          let c0 := st0.mem (Ram.BLK_W + 2 * p)
          let c1 := st0.mem (Ram.BLK_W + 2 * p + 1)
          tape.packTable (pb + p) =
            (b2PackU32 c0.c0.toNat c0.c1.toNat, b2PackU32 c1.c0.toNat c1.c1.toNat)) ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ a ≠ Ram.SCRATCH0 ∧
          ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hpbOrd, hsp⟩ hrun0
  have hcodeR : CodeAt prog pc (emitPushRa ++ (emitFeedU32BlkPair 0 ++ (emitFeedU32BlkPair 1 ++
      (emitFeedU32BlkPair 2 ++ (emitFeedU32BlkPair 3 ++ (emitFeedU32BlkPair 4 ++ emitPopRaAndRet)))))) := by
    simpa only [emitSubB2Feed5Pairs, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcP0, hr2⟩ := codeAt_split hr1 (n := 24)
  have ⟨hcP1, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 38) hr2 (by clear * -; omega)) (n := 25)
  have ⟨hcP2, hr4⟩ := codeAt_split (codeAt_reidx (pc + 63) hr3' (by clear * -; omega)) (n := 25)
  have ⟨hcP3, hr5⟩ := codeAt_split (codeAt_reidx (pc + 88) hr4 (by clear * -; omega)) (n := 25)
  have ⟨hcP4, hcPopR⟩ := codeAt_split (codeAt_reidx (pc + 113) hr5 (by clear * -; omega)) (n := 25)
  have hcPop := codeAt_reidx (pc + 138) hcPopR (by clear * -; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', hsp'Lo, hsp'Hi, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  have hfr1 : MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32))
      st0.mem st1.mem := fun a ⟨haSP, haStk⟩ => by
    rw [hm1, memWrite_ne (fun h => haStk (by omega)), memWrite_ne haSP]
  have hS1_1 : st1.mem Ram.B2_S1 = st0.mem Ram.B2_S1 :=
    hfr1 Ram.B2_S1 ⟨by decide, by unfold Ram.B2_S1 Ram.CALL_STACK_BASE at *; omega⟩
  have hW_1 : ∀ i < 16, st1.mem (Ram.BLK_W + i) = st0.mem (Ram.BLK_W + i) := fun i hi =>
    hfr1 (Ram.BLK_W + i) ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, _, _, _, hp0, hfr2⟩, hrun2⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 14) (p := 0) (by decide) hcP0 f1 st1 hpc1
      (by dsimp only; rw [hS1_1]; omega) hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨_, _, _, _, hp1, hfr3⟩, hrun3⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 38) (p := 1) (by decide) hcP1 f2 st2
      (by simp only [show ¬ ((0 : Nat) > 0) by decide, ↓reduceIte] at hpc2; clear * - hpc2; omega)
      (by dsimp only; rw [hfr2 _ (by decide), hS1_1]; omega) hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, _, _, _, hp2, hfr4⟩, hrun4⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 63) (p := 2) (by decide) hcP2 f3 st3
      (by simp only [show (1 : Nat) > 0 by decide, ↓reduceIte] at hpc3; clear * - hpc3; omega)
      (by dsimp only; rw [hfr3 _ (by decide), hfr2 _ (by decide), hS1_1]; omega) hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, _, _, _, hp3, hfr5⟩, hrun5⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 88) (p := 3) (by decide) hcP3 f4 st4
      (by simp only [show (2 : Nat) > 0 by decide, ↓reduceIte] at hpc4; clear * - hpc4; omega)
      (by dsimp only; rw [hfr4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hS1_1]; omega) hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, _, _, _, hp4, hfr6⟩, hrun6⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 113) (p := 4) (by decide) hcP4 f5 st5
      (by simp only [show (3 : Nat) > 0 by decide, ↓reduceIte] at hpc5; clear * - hpc5; omega)
      (by dsimp only; rw [hfr5 _ (by decide), hfr4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hS1_1]; omega) hrun5
  have hfr26 : MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st1.mem st6.mem :=
    memAgreeOn_trans hfr2 (memAgreeOn_trans hfr3 (memAgreeOn_trans hfr4 (memAgreeOn_trans hfr5 hfr6)))
  have hSP6 : st6.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hfr26 _ (by decide), hm1, memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
  have hSpRet6 : (st6.mem sp).c0 = Goldilocks.ofNat retPc := by
    rw [hfr26 _ (by unfold Ram.SCRATCH0 Ram.CALL_STACK_BASE at *; omega), hm1, memWrite_same, hr3]; rfl
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨sp2, hsp2Ord, hsp2, hm7⟩, hrun7⟩ :=
    exec_emitPopRaAndRet (pc := pc + 138) (retPc := retPc) hret hcPop f6 st6
      (by simp only [show (4 : Nat) > 0 by decide, ↓reduceIte] at hpc6; clear * - hpc6; omega)
      ⟨sp, hSP6, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hSpRet6,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun6
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP6)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  have hNeScrW : ∀ i < 16, Ram.BLK_W + i ≠ Ram.SCRATCH0 := fun i _ => by unfold Ram.BLK_W Ram.SCRATCH0; omega
  refine ⟨f7, st7,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega,
    hpc7, ⟨?_, by rw [hm7, memWrite_same, hsp], ?_⟩, hrun7⟩
  · intro p hp
    have hpc' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hpc' with rfl | rfl | rfl | rfl | rfl
    · rw [hS1_1, hW_1 0 (by decide), hW_1 1 (by decide)] at hp0; exact hp0
    · rw [hfr2 _ (by decide), hfr2 _ (hNeScrW 2 (by decide)), hfr2 _ (hNeScrW 3 (by decide)),
          hS1_1, hW_1 2 (by decide), hW_1 3 (by decide)] at hp1; exact hp1
    · rw [hfr3 _ (by decide), hfr2 _ (by decide),
          hfr3 _ (hNeScrW 4 (by decide)), hfr2 _ (hNeScrW 4 (by decide)),
          hfr3 _ (hNeScrW 5 (by decide)), hfr2 _ (hNeScrW 5 (by decide)),
          hS1_1, hW_1 4 (by decide), hW_1 5 (by decide)] at hp2; exact hp2
    · rw [hfr4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide),
          hfr4 _ (hNeScrW 6 (by decide)), hfr3 _ (hNeScrW 6 (by decide)), hfr2 _ (hNeScrW 6 (by decide)),
          hfr4 _ (hNeScrW 7 (by decide)), hfr3 _ (hNeScrW 7 (by decide)), hfr2 _ (hNeScrW 7 (by decide)),
          hS1_1, hW_1 6 (by decide), hW_1 7 (by decide)] at hp3; exact hp3
    · rw [hfr5 _ (by decide), hfr4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide),
          hfr5 _ (hNeScrW 8 (by decide)), hfr4 _ (hNeScrW 8 (by decide)), hfr3 _ (hNeScrW 8 (by decide)), hfr2 _ (hNeScrW 8 (by decide)),
          hfr5 _ (hNeScrW 9 (by decide)), hfr4 _ (hNeScrW 9 (by decide)), hfr3 _ (hNeScrW 9 (by decide)), hfr2 _ (hNeScrW 9 (by decide)),
          hS1_1, hW_1 8 (by decide), hW_1 9 (by decide)] at hp4; exact hp4
  · intro a ⟨haSP, haScr, haStk⟩
    rw [hm7, memWrite_ne haSP, hfr26 a haScr, hfr1 a ⟨haSP, haStk⟩]

/-- Certified `sub_b2_feed_blk_w_8pairs` (`100` instrs): feeds all 8 word pairs of `BLK_W[0..15]`
into `tape.packTable (pb + 0 .. pb + 7)`! -/
theorem exec_subB2Feed8Pairs {pc feed5Pc retPc sp : Nat}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 100 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 2 < Ram.CALL_STACK_BASE + 32)
    (hc5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    (hcode : CodeAt prog pc (emitSubB2Feed8Pairs feed5Pc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        (st.mem Ram.B2_S1).c0.toNat + 8 < Goldilocks.order ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp))
      (fun st0 st1 =>
        let pb := (st0.mem Ram.B2_S1).c0.toNat
        (∀ p < 8,
          let c0 := st0.mem (Ram.BLK_W + 2 * p)
          let c1 := st0.mem (Ram.BLK_W + 2 * p + 1)
          tape.packTable (pb + p) =
            (b2PackU32 c0.c0.toNat c0.c1.toNat, b2PackU32 c1.c0.toNat c1.c1.toNat)) ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ a ≠ Ram.SCRATCH0 ∧
          ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hpbOrd, hsp⟩ hrun0
  have hcodeR : CodeAt prog pc (emitPushRa ++ ([insJal feed5Pc] ++ (emitFeedU32BlkPair 5 ++
      (emitFeedU32BlkPair 6 ++ (emitFeedU32BlkPair 7 ++ emitPopRaAndRet))))) := by
    simpa only [emitSubB2Feed8Pairs, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcJal, hr2⟩ := codeAt_split hr1 (n := 1)
  have ⟨hcP5, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 15) hr2 (by clear * -; omega)) (n := 25)
  have ⟨hcP6, hr4⟩ := codeAt_split (codeAt_reidx (pc + 40) hr3' (by clear * -; omega)) (n := 25)
  have ⟨hcP7, hcPopR⟩ := codeAt_split (codeAt_reidx (pc + 65) hr4 (by clear * -; omega)) (n := 25)
  have hcPop := codeAt_reidx (pc + 90) hcPopR (by clear * -; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', hsp'Lo, hsp'Hi, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, by omega⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  have hfr1 : MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32))
      st0.mem st1.mem := fun a ⟨haSP, haStk⟩ => by
    rw [hm1, memWrite_ne (fun h => haStk (by omega)), memWrite_ne haSP]
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_jal (pc := pc + 14) (target := feed5Pc) hf5Ord (codeAt_head hcJal) f1 st1 hpc1 trivial hrun1
  have hSP2 : st2.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hq2, hm1, memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
  have hS1_2 : st2.mem Ram.B2_S1 = st0.mem Ram.B2_S1 := by
    rw [hq2]; exact hfr1 _ ⟨by decide, by unfold Ram.B2_S1 Ram.CALL_STACK_BASE at *; omega⟩
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hp04, hSP3, hfr3⟩, hrun3⟩ :=
    exec_subB2Feed5Pairs (pc := feed5Pc) (retPc := pc + 15) (sp := sp + 1)
      (by clear * - hpcOrd; omega) (by omega) (by omega) hc5
      f2 st2 hpc2 ⟨by rw [hq2], by rw [hS1_2]; exact hpbOrd, hSP2⟩ hrun2
  have hfr03 : MemAgreeOn (fun a => a ≠ Ram.SP ∧ a ≠ Ram.SCRATCH0 ∧
      ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st3.mem := fun a ha => by
    rw [hfr3 a ⟨ha.1, ha.2.1, by omega⟩, hq2, hfr1 a ⟨ha.1, ha.2.2⟩]
  have hS1_3 : st3.mem Ram.B2_S1 = st0.mem Ram.B2_S1 :=
    hfr03 _ ⟨by decide, by decide, by unfold Ram.B2_S1 Ram.CALL_STACK_BASE at *; omega⟩
  have hW_3 : ∀ i < 16, st3.mem (Ram.BLK_W + i) = st0.mem (Ram.BLK_W + i) := fun i _ =>
    hfr03 _ ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.SCRATCH0; omega,
      by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, _, _, _, hp5, hfr4⟩, hrun4⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 15) (p := 5) (by decide) hcP5 f3 st3 hpc3
      (by dsimp only; rw [hS1_3]; omega) hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨_, _, _, _, hp6, hfr5⟩, hrun5⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 40) (p := 6) (by decide) hcP6 f4 st4
      (by simp only [show (5 : Nat) > 0 by decide, ↓reduceIte] at hpc4; clear * - hpc4; omega)
      (by dsimp only; rw [hfr4 _ (by decide), hS1_3]; omega) hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨_, _, _, _, hp7, hfr6⟩, hrun6⟩ :=
    exec_emitFeedU32BlkPair (pc := pc + 65) (p := 7) (by decide) hcP7 f5 st5
      (by simp only [show (6 : Nat) > 0 by decide, ↓reduceIte] at hpc5; clear * - hpc5; omega)
      (by dsimp only; rw [hfr5 _ (by decide), hfr4 _ (by decide), hS1_3]; omega) hrun5
  have hfr36 : MemAgreeOn (fun a => a ≠ Ram.SCRATCH0) st3.mem st6.mem :=
    memAgreeOn_trans hfr4 (memAgreeOn_trans hfr5 hfr6)
  have hSP6 : st6.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hfr36 _ (by decide), hSP3, hSP2]
  have hSpRet6 : (st6.mem sp).c0 = Goldilocks.ofNat retPc := by
    rw [hfr36 _ (by unfold Ram.SCRATCH0 Ram.CALL_STACK_BASE at *; omega),
        hfr3 sp ⟨by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.SCRATCH0 Ram.CALL_STACK_BASE at *; omega, by omega⟩,
        hq2, hm1, memWrite_same, hr3]; rfl
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨sp2, hsp2Ord, hsp2, hm7⟩, hrun7⟩ :=
    exec_emitPopRaAndRet (pc := pc + 90) (retPc := retPc) hret hcPop f6 st6
      (by simp only [show (7 : Nat) > 0 by decide, ↓reduceIte] at hpc6; clear * - hpc6; omega)
      ⟨sp, hSP6, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hSpRet6,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun6
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP6)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  have hNeScrW : ∀ i < 16, Ram.BLK_W + i ≠ Ram.SCRATCH0 := fun i _ => by unfold Ram.BLK_W Ram.SCRATCH0; omega
  refine ⟨f7, st7,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega,
    hpc7, ⟨?_, by rw [hm7, memWrite_same, hsp], ?_⟩, hrun7⟩
  · intro p hp
    by_cases hp5lt : p < 5
    · have h := hp04 p hp5lt
      have hW2 : st2.mem (Ram.BLK_W + 2 * p) = st0.mem (Ram.BLK_W + 2 * p) := by
        rw [hq2]; exact hfr1 _ ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩
      have hW21 : st2.mem (Ram.BLK_W + 2 * p + 1) = st0.mem (Ram.BLK_W + 2 * p + 1) := by
        rw [hq2]; exact hfr1 _ ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩
      rwa [hS1_2, hW2, hW21] at h
    · have hc : p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hc with rfl | rfl | rfl
      · rw [hS1_3, hW_3 10 (by decide), hW_3 11 (by decide)] at hp5; exact hp5
      · rw [hfr4 _ (by decide), hfr4 _ (hNeScrW 12 (by decide)), hfr4 _ (hNeScrW 13 (by decide)),
            hS1_3, hW_3 12 (by decide), hW_3 13 (by decide)] at hp6; exact hp6
      · rw [hfr5 _ (by decide), hfr4 _ (by decide),
            hfr5 _ (hNeScrW 14 (by decide)), hfr4 _ (hNeScrW 14 (by decide)),
            hfr5 _ (hNeScrW 15 (by decide)), hfr4 _ (hNeScrW 15 (by decide)),
            hS1_3, hW_3 14 (by decide), hW_3 15 (by decide)] at hp7; exact hp7
  · intro a ⟨haSP, haScr, haStk⟩
    rw [hm7, memWrite_ne haSP, hfr36 a haScr, hfr03 a ⟨haSP, haScr, haStk⟩]

/-- Certified `sub_b2_zero_blk` (`33` instrs, leaf): zeroes `BLK_W[0..15]` and resets
`BLK_WORD_IDX = BLK_BYTE_IN_WORD = BLK_CUR_LO = BLK_CUR_HI = BLK_TMP = 0`, `BLK_BYTE_MUL = 1`! -/
theorem exec_subB2ZeroBlk {pc retPc : Nat}
    (hret : retPc < Goldilocks.order)
    (hcode : CodeAt prog pc emitSubB2ZeroBlk) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc)
      (fun st0 st1 =>
        (∀ w < 16, st1.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
        st1.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        st1.r3 = st0.r3 ∧
        MemAgreeOn (fun a =>
          ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 16) ∧
          a ≠ Ram.BLK_WORD_IDX ∧ a ≠ Ram.BLK_BYTE_IN_WORD ∧
          a ≠ Ram.BLK_CUR_LO ∧ a ≠ Ram.BLK_CUR_HI ∧
          a ≠ Ram.BLK_TMP ∧ a ≠ Ram.BLK_BYTE_MUL) st0.mem st1.mem) := by
  intro fuel st0 hpc hr3 hrun0
  have hcodeR : CodeAt prog pc (emitSetReg 1 Ram.BLK_W ++ ([insMoviNat 0, insExt5FromR0] ++
      ([insStoreMem 0, insStoreMem 1, insStoreMem 2, insStoreMem 3,
        insStoreMem 4, insStoreMem 5, insStoreMem 6, insStoreMem 7,
        insStoreMem 8, insStoreMem 9, insStoreMem 10, insStoreMem 11,
        insStoreMem 12, insStoreMem 13, insStoreMem 14, insStoreMem 15] ++
      (emitSetReg 1 0 ++ [insMoviNat 0, insExt5FromR0,
        insStoreMem Ram.BLK_WORD_IDX, insStoreMem Ram.BLK_BYTE_IN_WORD,
        insStoreMem Ram.BLK_CUR_LO, insStoreMem Ram.BLK_CUR_HI, insStoreMem Ram.BLK_TMP,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_BYTE_MUL, insRet])))) := by
    simpa only [emitSubB2ZeroBlk, emitZeroBlkW, List.append_assoc] using hcode
  have ⟨hcS1, hr1⟩ := codeAt_split hcodeR (n := 2)
  have ⟨hcZ, hr2⟩ := codeAt_split hr1 (n := 2)
  have ⟨hcW16, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 4) hr2 (by clear * -; omega)) (n := 16)
  have ⟨hcS0, hcTail⟩ := codeAt_split (codeAt_reidx (pc + 20) hr3' (by clear * -; omega)) (n := 2)
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := Ram.BLK_W) (by decide) (by decide) hcS1 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_moviNat 0 (codeAt_head hcZ) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_ext5FromR0 (codeAt_head (codeAt_tail hcZ)) f2 st2 hpc2 trivial hrun2
  have hs3_eq : st3.r1 = Goldilocks.ofNat Ram.BLK_W ∧ st3.e = GoldilocksExt5.zero ∧
      st3.r3 = st0.r3 ∧ st3.mem = st0.mem := by
    rw [hq3, hq2, hq1]; simp [VmState.setReg]; rfl
  -- Step through `insStoreMem 0 .. insStoreMem 15` with a tiny uniform helper!
  have hstW : ∀ (k : Nat) (hk : k ≤ 16),
      ∃ fk stk, fk ≤ f3 ∧ st3.step ≤ stk.step ∧ stk.pc = pc + 4 + k ∧
        stk.r1 = Goldilocks.ofNat Ram.BLK_W ∧ stk.e = GoldilocksExt5.zero ∧ stk.r3 = st0.r3 ∧
        (∀ w < k, stk.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
        MemAgreeOn (fun a => ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + k)) st0.mem stk.mem ∧
        runMicroVmFuel prog pubIo memSize tape fk stk = some true := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨f3, st3, Nat.le_refl _, Nat.le_refl _, by clear * - hpc3; omega,
        hs3_eq.1, hs3_eq.2.1, hs3_eq.2.2.1, fun w hw => by omega,
        fun a _ => by rw [hs3_eq.2.2.2], hrun3⟩
    | succ k ih =>
      obtain ⟨fk, stk, hfk, hsk, hpck, hr1k, hek, hr3k, hwk, hfrk, hrunk⟩ := ih (by omega)
      have hget : prog[pc + 4 + k]? = some (insStoreMem k) := by
        have h := hcW16 k (by simp; omega)
        have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
      obtain ⟨fk', stk', hfk', hsk', hpck', ⟨_, hqk'⟩, hrunk'⟩ :=
        exec_storeMem hget fk stk hpck trivial hrunk
      have haddr : ((Goldilocks.ofNat Ram.BLK_W).add (Goldilocks.ofNat k)).toNat = Ram.BLK_W + k := by
        rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega)]
      have hmk' : stk'.mem = memWrite stk.mem (Ram.BLK_W + k) GoldilocksExt5.zero := by
        rw [hqk', hr1k, hek, haddr]
      refine ⟨fk', stk', by omega, by omega, by clear * - hpck'; omega,
        by rw [hqk', hr1k], by rw [hqk', hek], by rw [hqk', hr3k], ?_, ?_, hrunk'⟩
      · intro w hw
        by_cases hwk' : w = k
        · subst hwk'; rw [hmk', memWrite_same]
        · rw [hmk', memWrite_ne (by omega)]; exact hwk w (by omega)
      · intro a ha
        rw [hmk', memWrite_ne (fun h => ha (by omega)), hfrk a (fun h => ha (by omega))]
  obtain ⟨f4, st4, hf4, hs4, hpc4, _, _, hr3_4, hW16, hfrW, hrun4⟩ := hstW 16 (Nat.le_refl _)
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 20) (dst := 1) (val := 0) (by decide) (by decide)
      hcS0 f4 st4 (by clear * - hpc4; omega) trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_moviNat 0 (codeAt_head hcTail) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_ext5FromR0 (codeAt_head (codeAt_tail hcTail)) f6 st6 hpc6 trivial hrun6
  have hs7_eq : st7.r1 = Goldilocks.ofNat 0 ∧ st7.e = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      st7.r3 = st0.r3 ∧ st7.mem = st4.mem := by
    rw [hq7, hq6, hq5]; simp [VmState.setReg, hr3_4]
  have hAWI := zero_add_small (a := Ram.BLK_WORD_IDX) (by decide)
  have hABIW := zero_add_small (a := Ram.BLK_BYTE_IN_WORD) (by decide)
  have hALO := zero_add_small (a := Ram.BLK_CUR_LO) (by decide)
  have hAHI := zero_add_small (a := Ram.BLK_CUR_HI) (by decide)
  have hATMP := zero_add_small (a := Ram.BLK_TMP) (by decide)
  have hAMUL := zero_add_small (a := Ram.BLK_BYTE_MUL) (by decide)
  have hcT2 := codeAt_tail (codeAt_tail hcTail)
  obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨_, hq8⟩, hrun8⟩ := exec_storeMem (codeAt_head hcT2) f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨_, hq9⟩, hrun9⟩ := exec_storeMem (codeAt_head (codeAt_tail hcT2)) f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcT2))) f9 st9 hpc9 trivial hrun9
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨_, hq11⟩, hrun11⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcT2)))) f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, ⟨_, hq12⟩, hrun12⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcT2))))) f11 st11 hpc11 trivial hrun11
  have hs12_eq : st12.r1 = Goldilocks.ofNat 0 ∧ st12.r3 = st0.r3 ∧
      st12.mem = memWrite (memWrite (memWrite (memWrite (memWrite st4.mem
        Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hq12, hq11, hq10, hq9, hq8]
    simp [hs7_eq.1, hs7_eq.2.1, hs7_eq.2.2.1, hs7_eq.2.2.2, hAWI, hABIW, hALO, hAHI, hATMP]
  have hcT7 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcT2))))
  obtain ⟨f13, st13, hf13, hs13, hpc13, hq13, hrun13⟩ := exec_moviNat 1 (codeAt_head hcT7) f12 st12 hpc12 trivial hrun12
  obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcT7)) f13 st13 hpc13 trivial hrun13
  obtain ⟨f15, st15, hf15, hs15, hpc15, ⟨_, hq15⟩, hrun15⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcT7))) f14 st14 hpc14 trivial hrun14
  have hs15_eq : st15.r3 = st0.r3 ∧
      st15.mem = memWrite st12.mem Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    rw [hq15, hq14, hq13]; simp [hs12_eq.1, hs12_eq.2.1, hAMUL]
  obtain ⟨f16, st16, hf16, hs16, hpc16, hq16, hrun16⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcT7)))) f15 st15 hpc15
      (by dsimp only; rw [hs15_eq.1, hr3]) hrun15
  have hm16 : st16.mem = memWrite (memWrite (memWrite (memWrite (memWrite (memWrite st4.mem
      Ram.BLK_WORD_IDX (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_BYTE_IN_WORD (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_CUR_LO (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_CUR_HI (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_TMP (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_BYTE_MUL (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    rw [hq16, hs15_eq.2, hs12_eq.2.2]
  refine ⟨f16, st16,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16; omega,
    hpc16, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hq16, hs15_eq.1], ?_⟩, hrun16⟩
  · intro w hw
    rw [hm16, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_MUL; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TMP; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_HI; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_CUR_LO; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_BYTE_IN_WORD; omega),
        memWrite_ne (by unfold Ram.BLK_W Ram.BLK_WORD_IDX; omega)]
    exact hW16 w hw
  · rw [hm16]; simp [memWrite, Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_TMP, Ram.BLK_BYTE_MUL]
  · rw [hm16]; simp [memWrite, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_TMP, Ram.BLK_BYTE_MUL]
  · rw [hm16]; simp [memWrite, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_TMP, Ram.BLK_BYTE_MUL]
  · rw [hm16]; simp [memWrite, Ram.BLK_CUR_HI, Ram.BLK_TMP, Ram.BLK_BYTE_MUL]
  · rw [hm16]; simp [memWrite, Ram.BLK_TMP, Ram.BLK_BYTE_MUL]
  · rw [hm16]; simp [memWrite]
  · intro a ⟨hW, h1, h2, h3, h4, h5, h6⟩
    rw [hm16, memWrite_ne h6, memWrite_ne h5, memWrite_ne h4, memWrite_ne h3, memWrite_ne h2,
        memWrite_ne h1, hfrW a hW]

/-- Certified `sub_b2_init` (`35` instrs): initializes `B2StreamInv tape st1.mem domId []`! -/
theorem exec_subB2Init {pc zeroBlkPc retPc sp domId : Nat}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 35 < Goldilocks.order)
    (hzOrd : zeroBlkPc < Goldilocks.order) (hdom : domId < numBlake2bDomains)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hcZero : CodeAt prog zeroBlkPc emitSubB2ZeroBlk)
    (hcode : CodeAt prog pc (emitSubB2Init zeroBlkPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp))
      (fun st0 st1 =>
        B2StreamInv tape st1.mem domId [] ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
          ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hArg, hsp⟩ hrun0
  have hcodeR : CodeAt prog pc (emitPushRa ++ ([insJal zeroBlkPc] ++ (emitSetReg 1 0 ++
      ([insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_TOTAL_BYTES,
        insMoviNat 1, insExt5FromR0, insStoreMem Ram.BLK_IS_FIRST,
        insLoadMem Ram.ARG0, insStoreMem Ram.BLK_DOM_OR_HPREV] ++ emitPopRaAndRet)))) := by
    simpa only [emitSubB2Init, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcJal, hr2⟩ := codeAt_split hr1 (n := 1)
  have ⟨hcS0, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 15) hr2 (by clear * -; omega)) (n := 2)
  have ⟨hcBody, hcPopR⟩ := codeAt_split (codeAt_reidx (pc + 17) hr3' (by clear * -; omega)) (n := 8)
  have hcPop := codeAt_reidx (pc + 25) hcPopR (by clear * -; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', _, _, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, hspHi⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_jal (pc := pc + 14) (target := zeroBlkPc) hzOrd (codeAt_head hcJal) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨hW3, hWI3, hBIW3, hLO3, hHI3, hTMP3, hMUL3, _, hfrZ⟩, hrun3⟩ :=
    exec_subB2ZeroBlk (pc := zeroBlkPc) (retPc := pc + 15) (by clear * - hpcOrd; omega) hcZero
      f2 st2 hpc2 (by rw [hq2]) hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 15) (dst := 1) (val := 0) (by decide) (by decide) hcS0 f3 st3 hpc3 trivial hrun3
  have hATB := zero_add_small (a := Ram.BLK_TOTAL_BYTES) (by decide)
  have hAIF := zero_add_small (a := Ram.BLK_IS_FIRST) (by decide)
  have hAARG := zero_add_small (a := Ram.ARG0) (by decide)
  have hADOM := zero_add_small (a := Ram.BLK_DOM_OR_HPREV) (by decide)
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_moviNat 0 (codeAt_head hcBody) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcBody)) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcBody))) f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_moviNat 1 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcBody)))) f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcBody))))) f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, ⟨_, hq10⟩, hrun10⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcBody)))))) f9 st9 hpc9 trivial hrun9
  have hs10_eq : st10.r1 = Goldilocks.ofNat 0 ∧
      st10.mem = memWrite (memWrite st3.mem Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
        Ram.BLK_IS_FIRST (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    rw [hq10, hq9, hq8, hq7, hq6, hq5, hq4]; simp [VmState.setReg, hATB, hAIF]
  have hArg3 : st3.mem Ram.ARG0 = GoldilocksExt5.embed (Goldilocks.ofNat domId) := by
    rw [hfrZ _ ⟨by unfold Ram.ARG0 Ram.BLK_W; omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hq2, hm1, memWrite_ne (by unfold Ram.ARG0 Ram.CALL_STACK_BASE at *; omega), memWrite_ne (by decide), hArg]
  have hcB6 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcBody)))))
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨_, hq11⟩, hrun11⟩ := exec_loadMem (codeAt_head hcB6) f10 st10 hpc10 trivial hrun10
  obtain ⟨f12, st12, hf12, hs12, hpc12, ⟨_, hq12⟩, hrun12⟩ := exec_storeMem (codeAt_head (codeAt_tail hcB6)) f11 st11 hpc11 trivial hrun11
  have hm12 : st12.mem = memWrite (memWrite (memWrite st3.mem
      Ram.BLK_TOTAL_BYTES (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_IS_FIRST (GoldilocksExt5.embed (Goldilocks.ofNat 1)))
      Ram.BLK_DOM_OR_HPREV (GoldilocksExt5.embed (Goldilocks.ofNat domId)) := by
    rw [hq12, hq11]; dsimp only
    rw [hs10_eq.1, hAARG, hADOM, hs10_eq.2, memWrite_ne (by decide), memWrite_ne (by decide), hArg3]
  have hSP12 : st12.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
        hfrZ _ ⟨by unfold Ram.SP Ram.BLK_W; omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
        hq2, hm1, memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
  have hSpRet12 : (st12.mem sp).c0 = Goldilocks.ofNat retPc := by
    rw [hm12, memWrite_ne (by unfold Ram.BLK_DOM_OR_HPREV Ram.CALL_STACK_BASE at *; omega),
        memWrite_ne (by unfold Ram.BLK_IS_FIRST Ram.CALL_STACK_BASE at *; omega),
        memWrite_ne (by unfold Ram.BLK_TOTAL_BYTES Ram.CALL_STACK_BASE at *; omega),
        hfrZ sp ⟨by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.BLK_WORD_IDX Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.BLK_BYTE_IN_WORD Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.BLK_CUR_LO Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.BLK_CUR_HI Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.BLK_TMP Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.BLK_BYTE_MUL Ram.CALL_STACK_BASE at *; omega⟩,
        hq2, hm1, memWrite_same, hr3]; rfl
  obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨sp2, hsp2Ord, hsp2, hm13⟩, hrun13⟩ :=
    exec_emitPopRaAndRet (pc := pc + 25) (retPc := retPc) hret hcPop f12 st12 (by clear * - hpc12; omega)
      ⟨sp, hSP12, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hSpRet12,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun12
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP12)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  have hm13' : ∀ a, a ≠ Ram.SP → a ≠ Ram.BLK_DOM_OR_HPREV → a ≠ Ram.BLK_IS_FIRST → a ≠ Ram.BLK_TOTAL_BYTES →
      st13.mem a = st3.mem a := fun a h0 h1 h2 h3 => by
    rw [hm13, memWrite_ne h0, hm12, memWrite_ne h1, memWrite_ne h2, memWrite_ne h3]
  refine ⟨f13, st13,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13; omega,
    hpc13, ⟨?_, by rw [hm13, memWrite_same, hsp], ?_⟩, hrun13⟩
  · -- Prove `B2StreamInv tape st13.mem domId []`:
    refine ⟨hdom, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]; rfl
    · rw [hm13, memWrite_ne (by decide), hm12, memWrite_ne (by decide), memWrite_same]; rfl
    · rw [hm13, memWrite_ne (by decide), hm12, memWrite_same]; rfl
    · rw [hm13' _ (by decide) (by decide) (by decide) (by decide), hWI3]; rfl
    · rw [hm13' _ (by decide) (by decide) (by decide) (by decide), hBIW3]; rfl
    · rw [hm13' _ (by decide) (by decide) (by decide) (by decide), hTMP3]; rfl
    · rw [hm13' _ (by decide) (by decide) (by decide) (by decide), hMUL3]; rfl
    · intro w hw; simp [b2NumFull] at hw
    · intro w _ hw
      rw [hm13' _ (by unfold Ram.BLK_W Ram.SP; omega) (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega)
          (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega)]
      exact hW3 w hw
    · dsimp only [b2NumFull, List.length_nil]
      simp only [↓reduceIte, Nat.mul_zero, Nat.sub_self, Nat.zero_div, show (0 : Nat) < 16 by decide,
        bytesBlock_empty, blockWord_zero, UInt64.toNat_zero, Nat.zero_mod]
      exact ⟨by rw [hm13' _ (by decide) (by decide) (by decide) (by decide), hLO3],
             by rw [hm13' _ (by decide) (by decide) (by decide) (by decide), hHI3]⟩
  · intro a ⟨haSP, haFoot, haStk⟩
    have hnf : a ≠ Ram.BLK_DOM_OR_HPREV ∧ a ≠ Ram.BLK_IS_FIRST ∧ a ≠ Ram.BLK_TOTAL_BYTES ∧
        ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 16) ∧
        a ≠ Ram.BLK_WORD_IDX ∧ a ≠ Ram.BLK_BYTE_IN_WORD ∧
        a ≠ Ram.BLK_CUR_LO ∧ a ≠ Ram.BLK_CUR_HI ∧
        a ≠ Ram.BLK_TMP ∧ a ≠ Ram.BLK_BYTE_MUL := by
      unfold B2StreamFootprint at haFoot
      refine ⟨fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
        fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
        fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
        fun h => haFoot (by simp [h])⟩
    rw [hm13' a haSP hnf.1 hnf.2.1 hnf.2.2.1,
        hfrZ a ⟨hnf.2.2.2.1, hnf.2.2.2.2.1, hnf.2.2.2.2.2.1, hnf.2.2.2.2.2.2.1,
          hnf.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2⟩,
        hq2, hm1, memWrite_ne (fun h => haStk (by omega)), memWrite_ne haSP]

/-- Certified `sub_b2_flush_block` (`111` instrs):
Allocates `h_cur`, feeds all 16 words of `BLK_W[0..15]` via `sub_b2_feed_blk_w_8pairs`,
dispatches `B2_COMPRESS_INIT(isFirst, f0)`, updates `BLK_IS_FIRST := 0`, `BLK_DOM_OR_HPREV := h_cur`,
and zeroes `BLK_W` + staging cursors iff `f0 = false`! -/
theorem exec_subB2FlushBlock {pc feed5Pc feed8Pc zeroBlkPc retPc sp : Nat}
    {isFirst f0 : Bool} {blk : Block}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 111 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order) (hf8Ord : feed8Pc < Goldilocks.order)
    (hf8End : feed8Pc + 100 < Goldilocks.order) (hzOrd : zeroBlkPc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 3 < Ram.CALL_STACK_BASE + 32)
    (hc5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    (hc8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hcZero : CodeAt prog zeroBlkPc emitSubB2ZeroBlk)
    (hcode : CodeAt prog pc (emitSubB2FlushBlock pc feed8Pc zeroBlkPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * (st.mem Ram.B2_NEXT_H).c0.toNat + 8 < Goldilocks.order ∧
        st.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if isFirst then 1 else 0)) ∧
        st.mem Ram.B2_S0 = GoldilocksExt5.embed (Goldilocks.ofNat (if f0 then 1 else 0)) ∧
        (∀ w < 16, st.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord blk w)))
      (fun st0 st1 =>
        let h := (st0.mem Ram.B2_NEXT_H).c0.toNat
        let t := (st0.mem Ram.BLK_TOTAL_BYTES).c0.toNat
        let dp := (st0.mem Ram.BLK_DOM_OR_HPREV).c0.toNat
        t < 2 ^ 32 ∧ (isFirst = true → dp < numBlake2bDomains) ∧
        tape.b2Table h =
          Blake2b.compress
            (if isFirst then blake2bDomainH0 dp else tape.b2Table dp) blk t.toUInt64 0 f0 ∧
        st1.mem Ram.BLK_LAST_H = GoldilocksExt5.embed (st0.mem Ram.B2_NEXT_H).c0 ∧
        st1.mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed (st0.mem Ram.B2_NEXT_H).c0 ∧
        st1.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st1.mem Ram.BLK_TOTAL_BYTES = st0.mem Ram.BLK_TOTAL_BYTES ∧
        st1.mem Ram.B2_NEXT_H = GoldilocksExt5.embed ((st0.mem Ram.B2_NEXT_H).c0.add (Goldilocks.ofNat 26)) ∧
        (f0 = false →
          (∀ w < 16, st1.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
          st1.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          st1.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          st1.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          st1.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          st1.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          st1.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1)) ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
          ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hsp, hhOrd, hIF, hS0, hBlk⟩ hrun0
  have hcodeR : CodeAt prog pc (emitPushRa ++ (emitAllocB2H ++
      ([insExt5FromR0, insStoreMem Ram.BLK_LAST_H, insScaleR0 8 0,
        insExt5FromR0, insStoreMem Ram.B2_S1, insJal feed8Pc] ++
      (emitSetReg 1 0 ++ ([insLoadMem Ram.BLK_IS_FIRST, insBeq 1 (pc + 62)] ++
      ([insLoadMem Ram.B2_S0, insBeq 1 (pc + 48)] ++
      (emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES true true Ram.BLK_DOM_OR_HPREV ++
      ([insJmp (pc + 91)] ++
      (emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES false true Ram.BLK_DOM_OR_HPREV ++
      ([insJmp (pc + 91)] ++
      ([insLoadMem Ram.B2_S0, insBeq 1 (pc + 78)] ++
      (emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES true false Ram.BLK_DOM_OR_HPREV ++
      ([insJmp (pc + 91)] ++
      (emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES false false Ram.BLK_DOM_OR_HPREV ++
      (emitSetReg 1 0 ++ ([insMoviNat 0, insExt5FromR0, insStoreMem Ram.BLK_IS_FIRST,
        insLoadMem Ram.BLK_LAST_H, insStoreMem Ram.BLK_DOM_OR_HPREV,
        insLoadMem Ram.B2_S0, insBne 1 (pc + 101), insJal zeroBlkPc] ++ emitPopRaAndRet)))))))))))))))) := by
    simpa only [emitSubB2FlushBlock, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcAlloc, hr2⟩ := codeAt_split hr1 (n := 8)
  have ⟨hcPre6, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 22) hr2 (by clear * -; omega)) (n := 6)
  have ⟨hcSet1, hr4⟩ := codeAt_split (codeAt_reidx (pc + 28) hr3' (by clear * -; omega)) (n := 2)
  have ⟨hcChkIF, hr5⟩ := codeAt_split (codeAt_reidx (pc + 30) hr4 (by clear * -; omega)) (n := 2)
  have ⟨hcChkF1, hr6⟩ := codeAt_split (codeAt_reidx (pc + 32) hr5 (by clear * -; omega)) (n := 2)
  have ⟨hcC11, hr7⟩ := codeAt_split (codeAt_reidx (pc + 34) hr6 (by clear * -; omega)) (n := 13)
  have ⟨hcJ11, hr8⟩ := codeAt_split (codeAt_reidx (pc + 47) hr7 (by clear * -; omega)) (n := 1)
  have ⟨hcC01, hr9⟩ := codeAt_split (codeAt_reidx (pc + 48) hr8 (by clear * -; omega)) (n := 13)
  have ⟨hcJ01, hr10⟩ := codeAt_split (codeAt_reidx (pc + 61) hr9 (by clear * -; omega)) (n := 1)
  have ⟨hcChkF0, hr11⟩ := codeAt_split (codeAt_reidx (pc + 62) hr10 (by clear * -; omega)) (n := 2)
  have ⟨hcC10, hr12⟩ := codeAt_split (codeAt_reidx (pc + 64) hr11 (by clear * -; omega)) (n := 13)
  have ⟨hcJ10, hr13⟩ := codeAt_split (codeAt_reidx (pc + 77) hr12 (by clear * -; omega)) (n := 1)
  have ⟨hcC00, hr14⟩ := codeAt_split (codeAt_reidx (pc + 78) hr13 (by clear * -; omega)) (n := 13)
  have ⟨hcAfterS, hr15⟩ := codeAt_split (codeAt_reidx (pc + 91) hr14 (by clear * -; omega)) (n := 2)
  have ⟨hcAfterB, hcPopR⟩ := codeAt_split (codeAt_reidx (pc + 93) hr15 (by clear * -; omega)) (n := 8)
  have hcPop := codeAt_reidx (pc + 101) hcPopR (by clear * -; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', _, _, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, by omega⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  have hfr1 : MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem :=
    fun a ⟨haSP, haStk⟩ => by rw [hm1, memWrite_ne (fun h => haStk (by omega)), memWrite_ne haSP]
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hr0_2, hr1_2, _, hm2⟩, hrun2⟩ :=
    exec_emitAllocB2H hcAlloc f1 st1 hpc1 trivial hrun1
  have hB2N1 : st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H :=
    hfr1 _ ⟨by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE at *; omega⟩
  rw [hB2N1] at hr0_2 hm2
  set hCur := (st0.mem Ram.B2_NEXT_H).c0
  have hALH := zero_add_small (a := Ram.BLK_LAST_H) (by decide)
  have hAS1 := zero_add_small (a := Ram.B2_S1) (by decide)
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_ext5FromR0 (codeAt_head hcPre6) f2 st2 (by clear * - hpc2; omega) trivial hrun2
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head (codeAt_tail hcPre6)) f3 st3 hpc3 trivial hrun3
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_scaleR0 8 0 (codeAt_head (codeAt_tail (codeAt_tail hcPre6))) f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcPre6)))) f5 st5 hpc5 trivial hrun5
  obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPre6))))) f6 st6 hpc6 trivial hrun6
  have h8h : ((Goldilocks.ofNat 8).mul hCur).add (Goldilocks.ofNat 0) = Goldilocks.ofNat (8 * hCur.toNat) := by
    rw [gl_ofNat_zero, gl_add_zero]
    conv_lhs => rw [← gl_ofNat_toNat hCur]
    exact gl_mul_ofNat_eq 8 hCur.toNat
  have hm7 : st7.mem = memWrite (memWrite (memWrite st1.mem
      Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
      Ram.BLK_LAST_H (GoldilocksExt5.embed hCur))
      Ram.B2_S1 (GoldilocksExt5.embed (Goldilocks.ofNat (8 * hCur.toNat))) := by
    have hs4 : st4.r0 = hCur ∧ st4.r1 = Goldilocks.ofNat 0 ∧
        st4.mem = memWrite (memWrite st1.mem
          Ram.B2_NEXT_H (GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26))))
          Ram.BLK_LAST_H (GoldilocksExt5.embed hCur) := by
      rw [hq4, hq3]; simp [hr0_2, hr1_2, hm2, hALH]
    rw [hq7, hq6, hq5]; simp [hs4.1, hs4.2.1, hs4.2.2, hAS1, h8h]
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_jal (pc := pc + 27) (target := feed8Pc) hf8Ord
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcPre6))))))
      f7 st7 (by clear * - hpc7; omega) trivial hrun7
  have hSP8 : st8.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hq8, hm7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
        hm1, memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
  have hS1_8 : (st8.mem Ram.B2_S1).c0.toNat = 8 * hCur.toNat := by
    rw [hq8, hm7, memWrite_same]
    exact gl_toNat_ofNat_of_lt (by clear * - hhOrd; omega)
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨hp8, hSP9, hfr9⟩, hrun9⟩ :=
    exec_subB2Feed8Pairs (pc := feed8Pc) (feed5Pc := feed5Pc) (retPc := pc + 28) (sp := sp + 1)
      (by clear * - hpcOrd; omega) hf8End hf5Ord (by omega) (by omega) hc5 hc8
      f8 st8 hpc8 ⟨by rw [hq8], (by rw [hS1_8]; exact hhOrd), hSP8⟩ hrun8
  -- Prove `packTableBlock tape.packTable hCur.toNat = blk` from `hp8`!
  have hpackBlk : packTableBlock tape.packTable hCur.toNat = blk := by
    apply packTableBlock_eq_of_pairs
    intro p hp
    have h := hp8 p hp
    dsimp only at h
    rw [hS1_8] at h
    have hW : ∀ i < 16, st8.mem (Ram.BLK_W + i) = u64AsWordCell (blockWord blk i) := fun i hi => by
      rw [hq8, hm7, memWrite_ne (by unfold Ram.BLK_W Ram.B2_S1; omega),
          memWrite_ne (by unfold Ram.BLK_W Ram.BLK_LAST_H; omega),
          memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega),
          hfr1 _ ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩]
      exact hBlk i hi
    rw [Nat.add_assoc Ram.BLK_W (2 * p) 1, hW (2 * p) (by omega), hW (2 * p + 1) (by omega)] at h
    have hu64 : ∀ w : UInt64,
        b2PackU32 (u64AsWordCell w).c0.toNat (u64AsWordCell w).c1.toNat = w := fun w => by
      have hwLt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
      have h0 : (u64AsWordCell w).c0.toNat = w.toNat % 2 ^ 32 :=
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      have h1 : (u64AsWordCell w).c1.toNat = w.toNat / 2 ^ 32 :=
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
      rw [h0, h1]; exact b2PackU32_of_u64 w
    simpa only [hu64] using h
  -- Preserve key RAM slots into `st9`:
  have h9_eq : ∀ a, a ≠ Ram.SP → a ≠ Ram.SCRATCH0 → a ≠ Ram.B2_S1 → a ≠ Ram.BLK_LAST_H →
      a ≠ Ram.B2_NEXT_H → ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32) → st9.mem a = st0.mem a :=
    fun a h0 h1 h2 h3 h4 h5 => by
      rw [hfr9 a ⟨h0, h1, by omega⟩, hq8, hm7, memWrite_ne h2, memWrite_ne h3, memWrite_ne h4,
          hfr1 a ⟨h0, h5⟩]
  have h9_LH : st9.mem Ram.BLK_LAST_H = GoldilocksExt5.embed hCur := by
    rw [hfr9 _ ⟨by decide, by decide, by unfold Ram.BLK_LAST_H Ram.CALL_STACK_BASE at *; omega⟩,
        hq8, hm7, memWrite_ne (by decide), memWrite_same]
  have h9_BN : st9.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) := by
    rw [hfr9 _ ⟨by decide, by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE at *; omega⟩,
        hq8, hm7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same]
  have h9_TB : st9.mem Ram.BLK_TOTAL_BYTES = st0.mem Ram.BLK_TOTAL_BYTES :=
    h9_eq _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Ram.BLK_TOTAL_BYTES Ram.CALL_STACK_BASE at *; omega)
  have h9_DP : st9.mem Ram.BLK_DOM_OR_HPREV = st0.mem Ram.BLK_DOM_OR_HPREV :=
    h9_eq _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Ram.BLK_DOM_OR_HPREV Ram.CALL_STACK_BASE at *; omega)
  have h9_IF : st9.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if isFirst then 1 else 0)) := by
    rw [h9_eq _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Ram.BLK_IS_FIRST Ram.CALL_STACK_BASE at *; omega), hIF]
  have h9_S0 : st9.mem Ram.B2_S0 = GoldilocksExt5.embed (Goldilocks.ofNat (if f0 then 1 else 0)) := by
    rw [h9_eq _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Ram.B2_S0 Ram.CALL_STACK_BASE at *; omega), hS0]
  -- Dispatch 4-way `(isFirst, f0)` branch from `pc + 28` to `pc + 91`:
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 28) (dst := 1) (val := 0) (by decide) (by decide) hcSet1 f9 st9 hpc9 trivial hrun9
  have hAIF := zero_add_small (a := Ram.BLK_IS_FIRST) (by decide)
  have hAS0 := zero_add_small (a := Ram.B2_S0) (by decide)
  obtain ⟨f11, st11, hf11, hs11, hpc11, ⟨_, hq11⟩, hrun11⟩ :=
    exec_loadMem (codeAt_head hcChkIF) f10 st10 hpc10 trivial hrun10
  have hs11_eq : st11.r0 = Goldilocks.ofNat (if isFirst then 1 else 0) ∧
      st11.r1 = Goldilocks.ofNat 0 ∧ st11.mem = st9.mem := by
    rw [hq11, hq10]; simp [VmState.setReg, GoldilocksExt5.embed, hAIF, h9_IF]
  have hpc91Ord : pc + 91 < Goldilocks.order :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 91 < 111) pc) hpcOrd
  have hpc62Ord : pc + 62 < Goldilocks.order :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 62 < 111) pc) hpcOrd
  have hpc48Ord : pc + 48 < Goldilocks.order :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 48 < 111) pc) hpcOrd
  have hpc78Ord : pc + 78 < Goldilocks.order :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 78 < 111) pc) hpcOrd
  have hcompReach : ∃ fC stC, fC < f11 ∧ st11.step < stC.step ∧ stC.pc = pc + 91 ∧
      (st0.mem Ram.BLK_TOTAL_BYTES).c0.toNat < 2 ^ 32 ∧
      (isFirst = true → (st0.mem Ram.BLK_DOM_OR_HPREV).c0.toNat < numBlake2bDomains) ∧
      tape.b2Table hCur.toNat =
        Blake2b.compress
          (if isFirst then blake2bDomainH0 (st0.mem Ram.BLK_DOM_OR_HPREV).c0.toNat
           else tape.b2Table (st0.mem Ram.BLK_DOM_OR_HPREV).c0.toNat)
          blk (st0.mem Ram.BLK_TOTAL_BYTES).c0.toNat.toUInt64 0 f0 ∧
      stC.mem = st9.mem ∧
      runMicroVmFuel prog pubIo memSize tape fC stC = some true := by
    obtain ⟨f12, st12, hf12, hs12, hrun12, hbrIF⟩ :=
      exec_beq_split (rs := 1) (target := pc + 62) (by decide) hpc62Ord
        (codeAt_head (codeAt_tail hcChkIF)) hpc11 hrun11
    cases isFirst with
    | true =>
      rcases hbrIF with ⟨heq, _⟩ | ⟨_, hst12⟩
      · simp only [VmState.getReg, hs11_eq.1, hs11_eq.2.1, ↓reduceIte] at heq
        exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; decide) heq) (by decide)
      · obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨_, hq13⟩, hrun13⟩ :=
          exec_loadMem (codeAt_head hcChkF1) f12 st12 (by rw [hst12]) trivial hrun12
        have hs13_eq : st13.r0 = Goldilocks.ofNat (if f0 then 1 else 0) ∧
            st13.r1 = Goldilocks.ofNat 0 ∧ st13.mem = st9.mem := by
          rw [hq13, hst12]; simp [GoldilocksExt5.embed, hs11_eq.2.1, hs11_eq.2.2, hAS0, h9_S0]
        obtain ⟨f14, st14, hf14, hs14, hrun14, hbrF⟩ :=
          exec_beq_split (rs := 1) (target := pc + 48) (by decide) hpc48Ord
            (codeAt_head (codeAt_tail hcChkF1)) hpc13 hrun13
        cases f0 with
        | true =>
          rcases hbrF with ⟨heq, _⟩ | ⟨_, hst14⟩
          · simp only [VmState.getReg, hs13_eq.1, hs13_eq.2.1, ↓reduceIte] at heq
            exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; decide) heq) (by decide)
          · obtain ⟨f15, st15, hf15, hs15, hpc15, ⟨htLt, hdom, hcomp, hm15⟩, hrun15⟩ :=
              exec_emitB2CompressInitClean (pc := pc + 34) (hAddr := Ram.BLK_LAST_H)
                (tAddr := Ram.BLK_TOTAL_BYTES) (dpAddr := Ram.BLK_DOM_OR_HPREV)
                (by decide) (by decide) (by decide) hcC11
                f14 st14 (by rw [hst14]) trivial hrun14
            obtain ⟨f16, st16, hf16, hs16, hpc16, hq16, hrun16⟩ :=
              exec_jmp (pc := pc + 47) (target := pc + 91) hpc91Ord (codeAt_head hcJ11)
                f15 st15 (by clear * - hpc15; omega) trivial hrun15
            have hm14 : st14.mem = st9.mem := by rw [hst14, hs13_eq.2.2]
            simp only [hm14, h9_LH, h9_TB, h9_DP, GoldilocksExt5.embed, hpackBlk] at htLt hdom hcomp
            exact ⟨f16, st16, by clear * - hf12 hf13 hf14 hf15 hf16; omega,
              by clear * - hs12 hs13 hs14 hs15 hs16; omega, hpc16, htLt, (fun _ => hdom trivial), hcomp,
              by rw [hq16, hm15, hm14], hrun16⟩
        | false =>
          rcases hbrF with ⟨_, hst14⟩ | ⟨hne, _⟩
          · obtain ⟨f15, st15, hf15, hs15, hpc15, ⟨htLt, hdom, hcomp, hm15⟩, hrun15⟩ :=
              exec_emitB2CompressInitClean (pc := pc + 48) (hAddr := Ram.BLK_LAST_H)
                (tAddr := Ram.BLK_TOTAL_BYTES) (dpAddr := Ram.BLK_DOM_OR_HPREV)
                (by decide) (by decide) (by decide) hcC01
                f14 st14 (by rw [hst14]) trivial hrun14
            obtain ⟨f16, st16, hf16, hs16, hpc16, hq16, hrun16⟩ :=
              exec_jmp (pc := pc + 61) (target := pc + 91) hpc91Ord (codeAt_head hcJ01)
                f15 st15 (by clear * - hpc15; omega) trivial hrun15
            have hm14 : st14.mem = st9.mem := by rw [hst14, hs13_eq.2.2]
            simp only [hm14, h9_LH, h9_TB, h9_DP, GoldilocksExt5.embed, hpackBlk] at htLt hdom hcomp
            exact ⟨f16, st16, by clear * - hf12 hf13 hf14 hf15 hf16; omega,
              by clear * - hs12 hs13 hs14 hs15 hs16; omega, hpc16, htLt, (fun _ => hdom trivial), hcomp,
              by rw [hq16, hm15, hm14], hrun16⟩
          · simp only [VmState.getReg, hs13_eq.1, hs13_eq.2.1, Bool.false_eq_true, ↓reduceIte] at hne
            exact absurd rfl hne
    | false =>
      rcases hbrIF with ⟨_, hst12⟩ | ⟨hne, _⟩
      · obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨_, hq13⟩, hrun13⟩ :=
          exec_loadMem (codeAt_head hcChkF0) f12 st12 (by rw [hst12]) trivial hrun12
        have hs13_eq : st13.r0 = Goldilocks.ofNat (if f0 then 1 else 0) ∧
            st13.r1 = Goldilocks.ofNat 0 ∧ st13.mem = st9.mem := by
          rw [hq13, hst12]; simp [GoldilocksExt5.embed, hs11_eq.2.1, hs11_eq.2.2, hAS0, h9_S0]
        obtain ⟨f14, st14, hf14, hs14, hrun14, hbrF⟩ :=
          exec_beq_split (rs := 1) (target := pc + 78) (by decide) hpc78Ord
            (codeAt_head (codeAt_tail hcChkF0)) hpc13 hrun13
        cases f0 with
        | true =>
          rcases hbrF with ⟨heq, _⟩ | ⟨_, hst14⟩
          · simp only [VmState.getReg, hs13_eq.1, hs13_eq.2.1, ↓reduceIte] at heq
            exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; decide) heq) (by decide)
          · obtain ⟨f15, st15, hf15, hs15, hpc15, ⟨htLt, hdom, hcomp, hm15⟩, hrun15⟩ :=
              exec_emitB2CompressInitClean (pc := pc + 64) (hAddr := Ram.BLK_LAST_H)
                (tAddr := Ram.BLK_TOTAL_BYTES) (dpAddr := Ram.BLK_DOM_OR_HPREV)
                (by decide) (by decide) (by decide) hcC10
                f14 st14 (by rw [hst14]) trivial hrun14
            obtain ⟨f16, st16, hf16, hs16, hpc16, hq16, hrun16⟩ :=
              exec_jmp (pc := pc + 77) (target := pc + 91) hpc91Ord (codeAt_head hcJ10)
                f15 st15 (by clear * - hpc15; omega) trivial hrun15
            have hm14 : st14.mem = st9.mem := by rw [hst14, hs13_eq.2.2]
            simp only [hm14, h9_LH, h9_TB, h9_DP, GoldilocksExt5.embed, hpackBlk] at htLt hdom hcomp
            exact ⟨f16, st16, by clear * - hf12 hf13 hf14 hf15 hf16; omega,
              by clear * - hs12 hs13 hs14 hs15 hs16; omega, hpc16, htLt, hdom, hcomp,
              by rw [hq16, hm15, hm14], hrun16⟩
        | false =>
          rcases hbrF with ⟨_, hst14⟩ | ⟨hne, _⟩
          · obtain ⟨f15, st15, hf15, hs15, hpc15, ⟨htLt, hdom, hcomp, hm15⟩, hrun15⟩ :=
              exec_emitB2CompressInitClean (pc := pc + 78) (hAddr := Ram.BLK_LAST_H)
                (tAddr := Ram.BLK_TOTAL_BYTES) (dpAddr := Ram.BLK_DOM_OR_HPREV)
                (by decide) (by decide) (by decide) hcC00
                f14 st14 (by rw [hst14]) trivial hrun14
            have hm14 : st14.mem = st9.mem := by rw [hst14, hs13_eq.2.2]
            simp only [hm14, h9_LH, h9_TB, h9_DP, GoldilocksExt5.embed, hpackBlk] at htLt hdom hcomp
            exact ⟨f15, st15, by clear * - hf12 hf13 hf14 hf15; omega,
              by clear * - hs12 hs13 hs14 hs15; omega, by clear * - hpc15; omega, htLt, hdom, hcomp,
              by rw [hm15, hm14], hrun15⟩
          · simp only [VmState.getReg, hs13_eq.1, hs13_eq.2.1, Bool.false_eq_true, ↓reduceIte] at hne
            exact absurd rfl hne
      · simp only [VmState.getReg, hs11_eq.1, hs11_eq.2.1, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
  obtain ⟨fC, stC, hfC, hsC, hpcC, htLt, hdom, hcomp, hmC, hrunC⟩ := hcompReach
  -- Epilogue at `pc + 91`: `BLK_IS_FIRST := 0`, `BLK_DOM_OR_HPREV := hCur`, optional `zero_blk`, `pop_ra_and_ret`!
  obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
    exec_emitSetReg_ne0 (pc := pc + 91) (dst := 1) (val := 0) (by decide) (by decide) hcAfterS fC stC hpcC trivial hrunC
  have hADOM := zero_add_small (a := Ram.BLK_DOM_OR_HPREV) (by decide)
  obtain ⟨fb, stb, hfb, hsb, hpcb, hqb, hrunb⟩ := exec_moviNat 0 (codeAt_head hcAfterB) fa sta hpca trivial hruna
  obtain ⟨fc, stc, hfc, hsc, hpcc, hqc, hrunc⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcAfterB)) fb stb hpcb trivial hrunb
  obtain ⟨fd, std, hfd, hsd, hpcd, ⟨_, hqd⟩, hrund⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcAfterB))) fc stc hpcc trivial hrunc
  obtain ⟨fe, ste, hfe, hse, hpce, ⟨_, hqe⟩, hrune⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcAfterB)))) fd std hpcd trivial hrund
  obtain ⟨ff, stf, hff, hsf, hpcf, ⟨_, hqf⟩, hrunf⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcAfterB))))) fe ste hpce trivial hrune
  obtain ⟨fg, stg, hfg, hsg, hpcg, ⟨_, hqg⟩, hrung⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcAfterB)))))) ff stf hpcf trivial hrunf
  have hmG : stg.mem = memWrite (memWrite st9.mem
      Ram.BLK_IS_FIRST (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      Ram.BLK_DOM_OR_HPREV (GoldilocksExt5.embed hCur) := by
    rw [hqg, hqf, hqe, hqd, hqc, hqb, hqa]
    simp [VmState.setReg, hmC, hAIF, hALH, hADOM, memWrite_ne (show Ram.BLK_LAST_H ≠ Ram.BLK_IS_FIRST by decide), h9_LH]
  have hrG : stg.r0 = Goldilocks.ofNat (if f0 then 1 else 0) ∧ stg.r1 = Goldilocks.ofNat 0 := by
    rw [hqg]; dsimp only
    have h1 : stf.r1 = Goldilocks.ofNat 0 := by rw [hqf, hqe, hqd, hqc, hqb, hqa]; simp [VmState.setReg]
    have h2 : stf.mem = stg.mem := by rw [hqg]
    rw [h1, hAS0, h2, hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_S0]; exact ⟨rfl, rfl⟩
  have hpc101Ord : pc + 101 < Goldilocks.order :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 101 < 111) pc) hpcOrd
  obtain ⟨fh, sth, hfh, hsh, hrunh, hbrZ⟩ :=
    exec_bne_split (rs := 1) (target := pc + 101) (by decide) hpc101Ord
      (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcAfterB)))))))
      hpcg hrung
  have hprePop : ∃ fP stP, fP ≤ fh ∧ sth.step ≤ stP.step ∧ stP.pc = pc + 101 ∧
      stP.mem Ram.BLK_LAST_H = GoldilocksExt5.embed hCur ∧
      stP.mem Ram.BLK_DOM_OR_HPREV = GoldilocksExt5.embed hCur ∧
      stP.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
      stP.mem Ram.BLK_TOTAL_BYTES = st0.mem Ram.BLK_TOTAL_BYTES ∧
      stP.mem Ram.B2_NEXT_H = GoldilocksExt5.embed (hCur.add (Goldilocks.ofNat 26)) ∧
      stP.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (stP.mem sp).c0 = Goldilocks.ofNat retPc ∧
      (f0 = false →
        (∀ w < 16, stP.mem (Ram.BLK_W + w) = GoldilocksExt5.zero) ∧
        stP.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        stP.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        stP.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        stP.mem Ram.BLK_CUR_HI = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        stP.mem Ram.BLK_TMP = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        stP.mem Ram.BLK_BYTE_MUL = GoldilocksExt5.embed (Goldilocks.ofNat 1)) ∧
      MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
        ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem stP.mem ∧
      runMicroVmFuel prog pubIo memSize tape fP stP = some true := by
    have hSpRet9 : (st9.mem sp).c0 = Goldilocks.ofNat retPc := by
      rw [hfr9 sp ⟨by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega,
          by unfold Ram.SCRATCH0 Ram.CALL_STACK_BASE at *; omega, by omega⟩,
          hq8, hm7, memWrite_ne (by unfold Ram.B2_S1 Ram.CALL_STACK_BASE at *; omega),
          memWrite_ne (by unfold Ram.BLK_LAST_H Ram.CALL_STACK_BASE at *; omega),
          memWrite_ne (by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE at *; omega),
          hm1, memWrite_same, hr3]; rfl
    cases f0 with
    | true =>
      rcases hbrZ with ⟨_, hsth⟩ | ⟨heq, _⟩
      · have hmh : sth.mem = stg.mem := by rw [hsth]
        refine ⟨fh, sth, Nat.le_refl _, Nat.le_refl _, by rw [hsth], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun h => absurd h (by decide), ?_, hrunh⟩
        · rw [hmh, hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_LH]
        · rw [hmh, hmG, memWrite_same]
        · rw [hmh, hmG, memWrite_ne (by decide), memWrite_same]
        · rw [hmh, hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_TB]
        · rw [hmh, hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_BN]
        · rw [hmh, hmG, memWrite_ne (by decide), memWrite_ne (by decide), hSP9, hSP8]
        · rw [hmh, hmG, memWrite_ne (by unfold Ram.BLK_DOM_OR_HPREV Ram.CALL_STACK_BASE at *; omega),
              memWrite_ne (by unfold Ram.BLK_IS_FIRST Ram.CALL_STACK_BASE at *; omega), hSpRet9]
        · intro a ⟨haSP, haFoot, haStk⟩
          have hnf : a ≠ Ram.BLK_DOM_OR_HPREV ∧ a ≠ Ram.BLK_IS_FIRST ∧ a ≠ Ram.SCRATCH0 ∧
              a ≠ Ram.B2_S1 ∧ a ≠ Ram.BLK_LAST_H ∧ a ≠ Ram.B2_NEXT_H := by
            unfold B2StreamFootprint at haFoot
            exact ⟨fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h])⟩
          rw [hmh, hmG, memWrite_ne hnf.1, memWrite_ne hnf.2.1,
              h9_eq a haSP hnf.2.2.1 hnf.2.2.2.1 hnf.2.2.2.2.1 hnf.2.2.2.2.2 haStk]
      · simp only [VmState.getReg, hrG.1, hrG.2, ↓reduceIte] at heq
        exact absurd (gl_ofNat_inj_of_lt (by rw [gl_order_val]; decide) (by rw [gl_order_val]; decide) heq) (by decide)
    | false =>
      rcases hbrZ with ⟨hne, _⟩ | ⟨_, hsth⟩
      · simp only [VmState.getReg, hrG.1, hrG.2, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
      · obtain ⟨fi, sti, hfi, hsi, hpci, hqi, hruni⟩ :=
          exec_jal (pc := pc + 100) (target := zeroBlkPc) hzOrd
            (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcAfterB))))))))
            fh sth (by rw [hsth]) trivial hrunh
        obtain ⟨fj, stj, hfj, hsj, hpcj, ⟨hWj, hWIj, hBIWj, hLOj, hHIj, hTMPj, hMULj, _, hfrZ⟩, hrunj⟩ :=
          exec_subB2ZeroBlk (pc := zeroBlkPc) (retPc := pc + 101) hpc101Ord hcZero
            fi sti hpci (by rw [hqi]) hruni
        have hmi : sti.mem = stg.mem := by rw [hqi, hsth]
        have hKeep : ∀ a, ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 16) →
            a ≠ Ram.BLK_WORD_IDX → a ≠ Ram.BLK_BYTE_IN_WORD →
            a ≠ Ram.BLK_CUR_LO → a ≠ Ram.BLK_CUR_HI → a ≠ Ram.BLK_TMP → a ≠ Ram.BLK_BYTE_MUL →
            stj.mem a = stg.mem a := fun a h0 h1 h2 h3 h4 h5 h6 => by
          rw [hfrZ a ⟨h0, h1, h2, h3, h4, h5, h6⟩, hmi]
        refine ⟨fj, stj, by clear * - hfi hfj; omega, by clear * - hsi hsj; omega, hpcj,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨hWj, hWIj, hBIWj, hLOj, hHIj, hTMPj, hMULj⟩, ?_, hrunj⟩
        · rw [hKeep _ (by unfold Ram.BLK_W Ram.BLK_LAST_H; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_LH]
        · rw [hKeep _ (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hmG, memWrite_same]
        · rw [hKeep _ (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hmG, memWrite_ne (by decide), memWrite_same]
        · rw [hKeep _ (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_TB]
        · rw [hKeep _ (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hmG, memWrite_ne (by decide), memWrite_ne (by decide), h9_BN]
        · rw [hKeep _ (by unfold Ram.BLK_W Ram.SP; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hmG, memWrite_ne (by decide), memWrite_ne (by decide), hSP9, hSP8]
        · rw [hKeep sp (by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega)
              (by unfold Ram.BLK_WORD_IDX Ram.CALL_STACK_BASE at *; omega)
              (by unfold Ram.BLK_BYTE_IN_WORD Ram.CALL_STACK_BASE at *; omega)
              (by unfold Ram.BLK_CUR_LO Ram.CALL_STACK_BASE at *; omega)
              (by unfold Ram.BLK_CUR_HI Ram.CALL_STACK_BASE at *; omega)
              (by unfold Ram.BLK_TMP Ram.CALL_STACK_BASE at *; omega)
              (by unfold Ram.BLK_BYTE_MUL Ram.CALL_STACK_BASE at *; omega),
              hmG, memWrite_ne (by unfold Ram.BLK_DOM_OR_HPREV Ram.CALL_STACK_BASE at *; omega),
              memWrite_ne (by unfold Ram.BLK_IS_FIRST Ram.CALL_STACK_BASE at *; omega), hSpRet9]
        · intro a ⟨haSP, haFoot, haStk⟩
          have hnf : ¬ (Ram.BLK_W ≤ a ∧ a < Ram.BLK_W + 16) ∧
              a ≠ Ram.BLK_WORD_IDX ∧ a ≠ Ram.BLK_BYTE_IN_WORD ∧
              a ≠ Ram.BLK_CUR_LO ∧ a ≠ Ram.BLK_CUR_HI ∧ a ≠ Ram.BLK_TMP ∧ a ≠ Ram.BLK_BYTE_MUL ∧
              a ≠ Ram.BLK_DOM_OR_HPREV ∧ a ≠ Ram.BLK_IS_FIRST ∧ a ≠ Ram.SCRATCH0 ∧
              a ≠ Ram.B2_S1 ∧ a ≠ Ram.BLK_LAST_H ∧ a ≠ Ram.B2_NEXT_H := by
            unfold B2StreamFootprint at haFoot
            exact ⟨fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h]),
              fun h => haFoot (by simp [h])⟩
          rw [hKeep a hnf.1 hnf.2.1 hnf.2.2.1 hnf.2.2.2.1 hnf.2.2.2.2.1 hnf.2.2.2.2.2.1 hnf.2.2.2.2.2.2.1,
              hmG, memWrite_ne hnf.2.2.2.2.2.2.2.1, memWrite_ne hnf.2.2.2.2.2.2.2.2.1,
              h9_eq a haSP hnf.2.2.2.2.2.2.2.2.2.1 hnf.2.2.2.2.2.2.2.2.2.2.1
                hnf.2.2.2.2.2.2.2.2.2.2.2.1 hnf.2.2.2.2.2.2.2.2.2.2.2.2 haStk]
  obtain ⟨fP, stP, hfP, hsP, hpcP, hPLH, hPDP, hPIF, hPTB, hPBN, hPSP, hPSpRet, hPZ, hPFr, hrunP⟩ := hprePop
  obtain ⟨fZ, stZ, hfZ, hsZ, hpcZ, ⟨sp2, hsp2Ord, hsp2, hmZ⟩, hrunZ⟩ :=
    exec_emitPopRaAndRet (pc := pc + 101) (retPc := retPc) hret hcPop fP stP hpcP
      ⟨sp, hPSP, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hPSpRet,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrunP
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hPSP)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  refine ⟨fZ, stZ,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hfC hfa hfb hfc hfd hfe hff hfg hfh hfP hfZ; omega,
    by clear * - hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hsC hsa hsb hsc hsd hse hsf hsg hsh hsP hsZ; omega,
    hpcZ, ⟨htLt, hdom, hcomp,
      by rw [hmZ, memWrite_ne (by decide), hPLH],
      by rw [hmZ, memWrite_ne (by decide), hPDP],
      by rw [hmZ, memWrite_ne (by decide), hPIF],
      by rw [hmZ, memWrite_ne (by decide), hPTB],
      by rw [hmZ, memWrite_ne (by decide), hPBN],
      fun hf0 => by
        obtain ⟨hW, h1, h2, h3, h4, h5, h6⟩ := hPZ hf0
        exact ⟨fun w hw => by rw [hmZ, memWrite_ne (by unfold Ram.BLK_W Ram.SP; omega), hW w hw],
          by rw [hmZ, memWrite_ne (by decide), h1], by rw [hmZ, memWrite_ne (by decide), h2],
          by rw [hmZ, memWrite_ne (by decide), h3], by rw [hmZ, memWrite_ne (by decide), h4],
          by rw [hmZ, memWrite_ne (by decide), h5], by rw [hmZ, memWrite_ne (by decide), h6]⟩,
      by rw [hmZ, memWrite_same, hsp],
      fun a ha => by rw [hmZ, memWrite_ne ha.1, hPFr a ha]⟩, hrunZ⟩

/-- **Certified `sub_b2_finalize` (`76` instrs) — End-to-End RFC 7693 Digest Theorem!**
From `B2StreamInv tape st0.mem domId bs`, ANY accepting call to `sub_b2_finalize` returns a
handle in `RET0` satisfying
`tape.b2Table (st1.mem Ram.RET0).c0.toNat = Blake2b.hashWithInit (blake2bDomainH0 domId) ⟨bs.toArray⟩`! -/
theorem exec_subB2Finalize {pc flushPc feed5Pc feed8Pc zeroBlkPc retPc sp domId : Nat}
    {bs : List UInt8}
    (hret : retPc < Goldilocks.order) (hpcOrd : pc + 76 < Goldilocks.order)
    (hflOrd : flushPc + 111 < Goldilocks.order)
    (hf5Ord : feed5Pc < Goldilocks.order) (hf8Ord : feed8Pc + 100 < Goldilocks.order)
    (hzOrd : zeroBlkPc < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 4 < Ram.CALL_STACK_BASE + 32)
    (hc5 : CodeAt prog feed5Pc emitSubB2Feed5Pairs)
    (hc8 : CodeAt prog feed8Pc (emitSubB2Feed8Pairs feed5Pc))
    (hcZero : CodeAt prog zeroBlkPc emitSubB2ZeroBlk)
    (hcFlush : CodeAt prog flushPc (emitSubB2FlushBlock flushPc feed8Pc zeroBlkPc))
    (hcode : CodeAt prog pc (emitSubB2Finalize pc flushPc)) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * (st.mem Ram.B2_NEXT_H).c0.toNat + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem domId bs)
      (fun st0 st1 =>
        tape.b2Table (st1.mem Ram.RET0).c0.toNat =
          Blake2b.hashWithInit (blake2bDomainH0 domId) ⟨bs.toArray⟩ ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat = (st0.mem Ram.B2_NEXT_H).c0.toNat + 26 ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
          ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hsp, hhOrd, hInv⟩ hrun0
  obtain ⟨hdom, hbsLen, hTB, hIF, hDP, hWI, hBIW, hTMP, hMUL, hWlo, hWhi, hCurLH⟩ := hInv
  set nf := b2NumFull bs.length
  set rem := bs.length - 128 * nf
  set widx := rem / 8
  set biw := rem % 8
  set blk := bytesBlock ⟨bs.toArray⟩ (128 * nf)
  have hremLe : rem ≤ 128 := (b2NumFull_le_rem bs.length).2
  have hwidxLe : widx ≤ 16 := by omega
  have hlt : ∀ a, a < 300 → a < Goldilocks.order := fun _ ha => by rw [gl_order_val]; omega
  have hcodeR : CodeAt prog pc (emitPushRa ++ (emitLoadAbs Ram.BLK_BYTE_IN_WORD ++
      (emitBeqImm 0 (pc + 51) ++ (emitLoadAbs Ram.BLK_CUR_HI ++ ([insExt5FromR0] ++
      (emitStoreAbs StdRam.S14 ++ (emitLoadAbs Ram.BLK_CUR_LO ++ ([insMovFromR0 2] ++
      (emitLoadAbs StdRam.S14 ++ ([insMovToR0 2, insExt5MulXAddR0] ++
      (emitStoreAbs StdRam.S14 ++ (emitLoadAbs Ram.BLK_WORD_IDX ++ ([insAddi Ram.BLK_W, insMovFromR0 2] ++
      (emitLoadAbs StdRam.S14 ++ ([insMovToR0 2, insMovFromR0 1, insStoreMem 0] ++
      (([insMoviNat 1] ++ emitStoreR0Abs Ram.B2_S0) ++ ([insJal flushPc] ++
      (emitLoadAbs Ram.BLK_LAST_H ++ (emitStoreR0Abs Ram.RET0 ++ emitPopRaAndRet))))))))))))))))))) := by
    simpa only [emitSubB2Finalize, List.append_assoc] using hcode
  have ⟨hcPush, hr1⟩ := codeAt_split hcodeR (n := 14)
  have ⟨hcLdBiw, hr2⟩ := codeAt_split hr1 (n := 3)
  have ⟨hcBeq0, hr3'⟩ := codeAt_split (codeAt_reidx (pc + 17) hr2 (by clear * -; omega)) (n := 4)
  have ⟨hcLdHi, hr4⟩ := codeAt_split (codeAt_reidx (pc + 21) hr3' (by clear * -; omega)) (n := 3)
  have ⟨hcE5Hi, hr5⟩ := codeAt_split (codeAt_reidx (pc + 24) hr4 (by clear * -; omega)) (n := 1)
  have ⟨hcSt14a, hr6⟩ := codeAt_split (codeAt_reidx (pc + 25) hr5 (by clear * -; omega)) (n := 3)
  have ⟨hcLdLo, hr7⟩ := codeAt_split (codeAt_reidx (pc + 28) hr6 (by clear * -; omega)) (n := 3)
  have ⟨hcMv2, hr8⟩ := codeAt_split (codeAt_reidx (pc + 31) hr7 (by clear * -; omega)) (n := 1)
  have ⟨hcLd14a, hr9⟩ := codeAt_split (codeAt_reidx (pc + 32) hr8 (by clear * -; omega)) (n := 3)
  have ⟨hcPack2, hr10⟩ := codeAt_split (codeAt_reidx (pc + 35) hr9 (by clear * -; omega)) (n := 2)
  have ⟨hcSt14b, hr11⟩ := codeAt_split (codeAt_reidx (pc + 37) hr10 (by clear * -; omega)) (n := 3)
  have ⟨hcLdWi, hr12⟩ := codeAt_split (codeAt_reidx (pc + 40) hr11 (by clear * -; omega)) (n := 3)
  have ⟨hcAddW, hr13⟩ := codeAt_split (codeAt_reidx (pc + 43) hr12 (by clear * -; omega)) (n := 2)
  have ⟨hcLd14b, hr14⟩ := codeAt_split (codeAt_reidx (pc + 45) hr13 (by clear * -; omega)) (n := 3)
  have ⟨hcStW3, hr15⟩ := codeAt_split (codeAt_reidx (pc + 48) hr14 (by clear * -; omega)) (n := 3)
  have ⟨hcSet1, hr16⟩ := codeAt_split (codeAt_reidx (pc + 51) hr15 (by clear * -; omega)) (n := 6)
  have ⟨hcJalF, hr17⟩ := codeAt_split (codeAt_reidx (pc + 57) hr16 (by clear * -; omega)) (n := 1)
  have ⟨hcLdLH, hr18⟩ := codeAt_split (codeAt_reidx (pc + 58) hr17 (by clear * -; omega)) (n := 3)
  have ⟨hcStRet, hcPopR⟩ := codeAt_split (codeAt_reidx (pc + 61) hr18 (by clear * -; omega)) (n := 5)
  have hcPop := codeAt_reidx (pc + 66) hcPopR (by clear * -; omega)
  obtain ⟨f1, st1, hf1, hs1, hpc1, ⟨sp', _, _, hsp', hm1⟩, hrun1⟩ :=
    exec_emitPushRa hcPush fuel st0 hpc ⟨sp, hsp, hspLo, by omega⟩ hrun0
  have hspEq : sp' = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp'.symm.trans hsp)
    exact gl_ofNat_inj_of_lt (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega)
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
  subst sp'
  have hfr1 : MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem st1.mem :=
    fun a ⟨haSP, haStk⟩ => by rw [hm1, memWrite_ne (fun h => haStk (by omega)), memWrite_ne haSP]
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_emitLoadAbs (pc := pc + 14) (addr := Ram.BLK_BYTE_IN_WORD) (hlt _ (by decide)) hcLdBiw f1 st1 hpc1 trivial hrun1
  have hpc51Ord : pc + 51 < Goldilocks.order :=
    Nat.lt_trans (Nat.add_lt_add_left (by decide : 51 < 76) pc) hpcOrd
  obtain ⟨f3, st3, hf3, hs3, hrun3, hbrBiw⟩ :=
    exec_emitBeqImm_split (pc := pc + 17) (val := 0) (target := pc + 51) hpc51Ord hcBeq0 hpc2 hrun2
  have hBIW1 : st1.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat biw) := by
    rw [hfr1 _ ⟨by decide, by unfold Ram.BLK_BYTE_IN_WORD Ram.CALL_STACK_BASE at *; omega⟩, hBIW]
  -- After optional partial-word commit, we arrive at `pc + 51` with `BLK_W[0..15] == blk` word-for-word!
  have hPreFlush : ∃ fF stF, fF ≤ f3 ∧ st3.step ≤ stF.step ∧ stF.pc = pc + 51 ∧
      (∀ w < 16, stF.mem (Ram.BLK_W + w) = u64AsWordCell (blockWord blk w)) ∧
      stF.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) ∧
      (stF.mem sp).c0 = Goldilocks.ofNat retPc ∧
      stF.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      stF.mem Ram.BLK_TOTAL_BYTES = st0.mem Ram.BLK_TOTAL_BYTES ∧
      stF.mem Ram.BLK_IS_FIRST = st0.mem Ram.BLK_IS_FIRST ∧
      stF.mem Ram.BLK_DOM_OR_HPREV = st0.mem Ram.BLK_DOM_OR_HPREV ∧
      MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
        ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) st0.mem stF.mem ∧
      runMicroVmFuel prog pubIo memSize tape fF stF = some true := by
    have hSP1 : st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
      rw [hm1, memWrite_ne (by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega), memWrite_same]
    have hSpRet1 : (st1.mem sp).c0 = Goldilocks.ofNat retPc := by
      rw [hm1, memWrite_same, hr3]; rfl
    rcases hbrBiw with ⟨hbiw0, hst3⟩ | ⟨hbiwNe0, hst3⟩
    · -- `biw = 0`: every word `w ≥ widx` is past `bs.length`, so `blockWord blk w = 0`!
      rw [hq2, hBIW1] at hbiw0
      have hbiwZ : biw = 0 :=
        gl_ofNat_inj_of_lt (by rw [gl_order_val]; omega) (by rw [gl_order_val]; decide) hbiw0
      have hm3 : st3.mem = st1.mem := by rw [hst3, hq2]
      refine ⟨f3, st3, Nat.le_refl _, Nat.le_refl _, by rw [hst3], ?_,
        by rw [hm3, hSP1], by rw [hm3, hSpRet1],
        by rw [hm3, hfr1 _ ⟨by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE at *; omega⟩],
        by rw [hm3, hfr1 _ ⟨by decide, by unfold Ram.BLK_TOTAL_BYTES Ram.CALL_STACK_BASE at *; omega⟩],
        by rw [hm3, hfr1 _ ⟨by decide, by unfold Ram.BLK_IS_FIRST Ram.CALL_STACK_BASE at *; omega⟩],
        by rw [hm3, hfr1 _ ⟨by decide, by unfold Ram.BLK_DOM_OR_HPREV Ram.CALL_STACK_BASE at *; omega⟩],
        fun a ⟨haSP, _, haStk⟩ => by rw [hm3, hfr1 a ⟨haSP, haStk⟩], hrun3⟩
      intro w hw
      rw [hm3, hfr1 _ ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩]
      by_cases hltW : w < widx
      · exact hWlo w hltW
      · rw [hWhi w (by omega) hw]
        have hzero : blockWord blk w = 0 := by
          rw [blockWord_bytesBlock _ _ _ hw]
          have hge : bs.length ≤ 128 * nf + 8 * w := by omega
          unfold word64 byteOrZero
          have hsz : (⟨bs.toArray⟩ : ByteArray).size = bs.length := by simp [ByteArray.size]
          have h0 : ¬ 128 * nf + 8 * w < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h1 : ¬ 128 * nf + 8 * w + 1 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h2 : ¬ 128 * nf + 8 * w + 2 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h3 : ¬ 128 * nf + 8 * w + 3 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h4 : ¬ 128 * nf + 8 * w + 4 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h5 : ¬ 128 * nf + 8 * w + 5 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h6 : ¬ 128 * nf + 8 * w + 6 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          have h7 : ¬ 128 * nf + 8 * w + 7 < (⟨bs.toArray⟩ : ByteArray).size := by omega
          simp [h0, h1, h2, h3, h4, h5, h6, h7]
        rw [hzero]; rfl
    · -- `biw > 0` (`widx < 16`): commit `[BLK_CUR_LO, BLK_CUR_HI]` into `BLK_W[widx]`!
      simp only [hq2, hBIW1, GoldilocksExt5.embed] at hbiwNe0
      have hbiwPos : biw > 0 := by
        by_contra h0
        have h0' : biw = 0 := by omega
        exact hbiwNe0 (by rw [h0'])
      have hwidxLt : widx < 16 := by omega
      simp only [hwidxLt, ↓reduceIte] at hCurLH
      have hm3 : st3.mem = st1.mem := by rw [hst3, hq2]
      obtain ⟨fa, sta, hfa, hsa, hpca, hqa, hruna⟩ :=
        exec_emitLoadAbs (pc := pc + 21) (addr := Ram.BLK_CUR_HI) (hlt _ (by decide)) hcLdHi f3 st3 (by rw [hst3]) trivial hrun3
      obtain ⟨fb, stb, hfb, hsb, hpcb, hqb, hrunb⟩ := exec_ext5FromR0 (codeAt_head hcE5Hi) fa sta hpca trivial hruna
      obtain ⟨fc, stc, hfc, hsc, hpcc, hqc, hrunc⟩ :=
        exec_emitStoreAbs (pc := pc + 25) (addr := StdRam.S14) (hlt _ (by decide)) hcSt14a fb stb (by clear * - hpcb; omega) trivial hrunb
      have hmc : stc.mem = memWrite st1.mem StdRam.S14
          (GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord blk widx).toNat / 2 ^ 32))) := by
        rw [hqc]; dsimp only; rw [hqb, hqa]; dsimp only
        rw [hm3, hfr1 _ ⟨by decide, by unfold Ram.BLK_CUR_HI Ram.CALL_STACK_BASE at *; omega⟩, hCurLH.2]; rfl
      obtain ⟨fd, std, hfd, hsd, hpcd, hqd, hrund⟩ :=
        exec_emitLoadAbs (pc := pc + 28) (addr := Ram.BLK_CUR_LO) (hlt _ (by decide)) hcLdLo fc stc (by clear * - hpcc; omega) trivial hrunc
      obtain ⟨fe, ste, hfe, hse, hpce, hqe, hrune⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2) fd std hpcd trivial hrund
      obtain ⟨ff, stf, hff, hsf, hpcf, hqf, hrunf⟩ :=
        exec_emitLoadAbs (pc := pc + 32) (addr := StdRam.S14) (hlt _ (by decide)) hcLd14a fe ste (by clear * - hpce; omega) trivial hrune
      obtain ⟨fg, stg, hfg, hsg, hpcg, hqg, hrung⟩ := exec_movToR0 2 (by decide) (codeAt_head hcPack2) ff stf hpcf trivial hrunf
      have hsg_eq : stg.r0 = Goldilocks.ofNat ((blockWord blk widx).toNat % 2 ^ 32) ∧
          stg.e = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord blk widx).toNat / 2 ^ 32)) ∧
          stg.mem = stc.mem := by
        have hlo1 : stc.mem Ram.BLK_CUR_LO = GoldilocksExt5.embed (Goldilocks.ofNat ((blockWord blk widx).toNat % 2 ^ 32)) := by
          rw [hmc, memWrite_ne (by decide), hfr1 _ ⟨by decide, by unfold Ram.BLK_CUR_LO Ram.CALL_STACK_BASE at *; omega⟩, hCurLH.1]
        rw [hqg, hqf, hqe, hqd]
        simp [VmState.setReg, VmState.getReg, GoldilocksExt5.embed, hlo1, hmc, memWrite_same]
      obtain ⟨fh, sth, hfh, hsh, hpch, hqh, hrunh⟩ :=
        exec_ext5MulXAddR0 (codeAt_head (codeAt_tail hcPack2)) fg stg hpcg
          (by dsimp only; rw [hsg_eq.2.1]; rfl) hrung
      obtain ⟨fi, sti, hfi, hsi, hpci, hqi, hruni⟩ :=
        exec_emitStoreAbs (pc := pc + 37) (addr := StdRam.S14) (hlt _ (by decide)) hcSt14b fh sth (by clear * - hpch; omega) trivial hrunh
      have hmi : sti.mem = memWrite st1.mem StdRam.S14 (u64AsWordCell (blockWord blk widx)) := by
        have hE : sth.e = u64AsWordCell (blockWord blk widx) := by
          rw [hqh]; dsimp only; rw [hsg_eq.1, hsg_eq.2.1]; rfl
        have hmst : sth.mem = stc.mem := by rw [hqh, hsg_eq.2.2]
        rw [hqi]; dsimp only; rw [hE, hmst, hmc]
        funext a; by_cases ha : a = StdRam.S14
        · subst ha; simp [memWrite]
        · simp [memWrite, beq_false_of_ne ha]
      obtain ⟨fj, stj, hfj, hsj, hpcj, hqj, hrunj⟩ :=
        exec_emitLoadAbs (pc := pc + 40) (addr := Ram.BLK_WORD_IDX) (hlt _ (by decide)) hcLdWi fi sti (by clear * - hpci; omega) trivial hruni
      obtain ⟨fk, stk, hfk, hsk, hpck, hqk, hrunk⟩ := exec_addi Ram.BLK_W (codeAt_head hcAddW) fj stj hpcj trivial hrunj
      obtain ⟨fl, stl, hfl, hsl, hpcl, hql, hrunl⟩ := exec_movFromR0 2 (by decide) (codeAt_head (codeAt_tail hcAddW)) fk stk hpck trivial hrunk
      obtain ⟨fm, stm, hfm, hsm, hpcm, hqm, hrunm⟩ :=
        exec_emitLoadAbs (pc := pc + 45) (addr := StdRam.S14) (hlt _ (by decide)) hcLd14b fl stl (by clear * - hpcl; omega) trivial hrunl
      obtain ⟨fn, stn, hfn, hsn, hpcn, hqn, hrunn⟩ := exec_movToR0 2 (by decide) (codeAt_head hcStW3) fm stm hpcm trivial hrunm
      obtain ⟨fo, sto, hfo, hso, hpco, hqo, hruno⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcStW3)) fn stn hpcn trivial hrunn
      obtain ⟨fp, stp, hfp, hsp', hpcp, ⟨_, hqp⟩, hrunp⟩ :=
        exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcStW3))) fo sto hpco trivial hruno
      have hWIi : sti.mem Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat widx) := by
        rw [hmi, memWrite_ne (by decide), hfr1 _ ⟨by decide, by unfold Ram.BLK_WORD_IDX Ram.CALL_STACK_BASE at *; omega⟩, hWI]
      have haddrW : ((Goldilocks.ofNat (widx + Ram.BLK_W)).add (Goldilocks.ofNat 0)).toNat = Ram.BLK_W + widx := by
        rw [gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold Ram.BLK_W; omega)]; omega
      have hmp : stp.mem = memWrite (memWrite st1.mem StdRam.S14 (u64AsWordCell (blockWord blk widx)))
          (Ram.BLK_W + widx) (u64AsWordCell (blockWord blk widx)) := by
        have hsoR : sto.r1 = Goldilocks.ofNat (widx + Ram.BLK_W) ∧
            sto.e = u64AsWordCell (blockWord blk widx) ∧ sto.mem = sti.mem := by
          rw [hqo, hqn, hqm, hql, hqk, hqj]
          simp [VmState.setReg, VmState.getReg, GoldilocksExt5.embed, hWIi, hmi, memWrite_same, gl_add_ofNat_eq]
        rw [hqp]; dsimp only; rw [hsoR.1, hsoR.2.1, hsoR.2.2, haddrW, hmi]
      refine ⟨fp, stp,
        by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfl hfm hfn hfo hfp; omega,
        by clear * - hsa hsb hsc hsd hse hsf hsg hsh hsi hsj hsk hsl hsm hsn hso hsp'; omega,
        by clear * - hpcp; omega, ?_,
        by rw [hmp, memWrite_ne (by unfold Ram.BLK_W Ram.SP; omega), memWrite_ne (by decide), hSP1],
        by rw [hmp, memWrite_ne (by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega),
               memWrite_ne (by unfold StdRam.S14 Ram.CALL_STACK_BASE at *; omega), hSpRet1],
        by rw [hmp, memWrite_ne (by unfold Ram.BLK_W Ram.B2_NEXT_H; omega), memWrite_ne (by decide),
               hfr1 _ ⟨by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE at *; omega⟩],
        by rw [hmp, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_TOTAL_BYTES; omega), memWrite_ne (by decide),
               hfr1 _ ⟨by decide, by unfold Ram.BLK_TOTAL_BYTES Ram.CALL_STACK_BASE at *; omega⟩],
        by rw [hmp, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_IS_FIRST; omega), memWrite_ne (by decide),
               hfr1 _ ⟨by decide, by unfold Ram.BLK_IS_FIRST Ram.CALL_STACK_BASE at *; omega⟩],
        by rw [hmp, memWrite_ne (by unfold Ram.BLK_W Ram.BLK_DOM_OR_HPREV; omega), memWrite_ne (by decide),
               hfr1 _ ⟨by decide, by unfold Ram.BLK_DOM_OR_HPREV Ram.CALL_STACK_BASE at *; omega⟩],
        ?_, hrunp⟩
      · intro w hw
        by_cases hweq : w = widx
        · subst hweq; rw [hmp, memWrite_same]
        · rw [hmp, memWrite_ne (by omega), memWrite_ne (by unfold Ram.BLK_W StdRam.S14; omega),
              hfr1 _ ⟨by unfold Ram.BLK_W Ram.SP; omega, by unfold Ram.BLK_W Ram.CALL_STACK_BASE at *; omega⟩]
          by_cases hltW : w < widx
          · exact hWlo w hltW
          · rw [hWhi w (by omega) hw]
            have hzero : blockWord blk w = 0 := by
              rw [blockWord_bytesBlock _ _ _ hw]
              have hge : bs.length ≤ 128 * nf + 8 * w := by omega
              unfold word64 byteOrZero
              have hsz : (⟨bs.toArray⟩ : ByteArray).size = bs.length := by simp [ByteArray.size]
              have h0 : ¬ 128 * nf + 8 * w < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h1 : ¬ 128 * nf + 8 * w + 1 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h2 : ¬ 128 * nf + 8 * w + 2 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h3 : ¬ 128 * nf + 8 * w + 3 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h4 : ¬ 128 * nf + 8 * w + 4 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h5 : ¬ 128 * nf + 8 * w + 5 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h6 : ¬ 128 * nf + 8 * w + 6 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              have h7 : ¬ 128 * nf + 8 * w + 7 < (⟨bs.toArray⟩ : ByteArray).size := by omega
              simp [h0, h1, h2, h3, h4, h5, h6, h7]
            rw [hzero]; rfl
      · intro a ⟨haSP, haFoot, haStk⟩
        have hnf : a ≠ Ram.BLK_W + widx ∧ a ≠ StdRam.S14 := by
          unfold B2StreamFootprint at haFoot
          refine ⟨fun h => haFoot ?_, fun h => haFoot (by simp [h])⟩
          simp only [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))))))))
        rw [hmp, memWrite_ne hnf.1, memWrite_ne hnf.2, hfr1 a ⟨haSP, haStk⟩]
  obtain ⟨fF, stF, hfF, hsF, hpcF, hFW, hFSP, hFSpRet, hFBN, hFTB, hFIF, hFDP, hFFr, hrunF⟩ := hPreFlush
  obtain ⟨f4, st4, hf4, hs4, hpc4, hq4, hrun4⟩ :=
    exec_moviStoreR0_core (pc := pc + 51) (val := 1) (addr := Ram.B2_S0) (hlt _ (by decide)) hcSet1 fF stF hpcF trivial hrunF
  obtain ⟨f5, st5, hf5, hs5, hpc5, hq5, hrun5⟩ :=
    exec_jal (pc := pc + 57) (target := flushPc) (by clear * - hflOrd; omega) (codeAt_head hcJalF) f4 st4 hpc4 trivial hrun4
  have hm5 : st5.mem = memWrite stF.mem Ram.B2_S0 (GoldilocksExt5.embed (Goldilocks.ofNat 1)) := by
    rw [hq5, hq4]
  set isF : Bool := decide (nf = 0)
  have hIF5 : st5.mem Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat (if isF then 1 else 0)) := by
    rw [hm5, memWrite_ne (by decide), hFIF, hIF]
    by_cases h0 : nf = 0 <;> simp [isF, h0]
  obtain ⟨f6, st6, hf6, hs6, hpc6,
      ⟨_, _, hcomp6, hLH6, _, _, _, hB2N6, _, hSP6, hfr6⟩, hrun6⟩ :=
    exec_subB2FlushBlock (pc := flushPc) (feed5Pc := feed5Pc) (feed8Pc := feed8Pc)
      (zeroBlkPc := zeroBlkPc) (retPc := pc + 58) (sp := sp + 1)
      (isFirst := isF) (f0 := true) (blk := blk)
      (by clear * - hpcOrd; omega) hflOrd hf5Ord (by clear * - hf8Ord; omega) hf8Ord hzOrd
      (by omega) (by omega) hc5 hc8 hcZero hcFlush f5 st5 hpc5
      ⟨by rw [hq5],
       by rw [hm5, memWrite_ne (by decide), hFSP],
       (by rw [hm5, memWrite_ne (by decide), hFBN]; exact hhOrd),
       hIF5, (by rw [hm5, memWrite_same]; rfl),
       fun w hw => by rw [hm5, memWrite_ne (by unfold Ram.BLK_W Ram.B2_S0; omega), hFW w hw]⟩ hrun5
  -- Connect `hcomp6` directly to `Blake2b.hashWithInit (blake2bDomainH0 domId) ⟨bs.toArray⟩`!
  have hDig6 : tape.b2Table (st6.mem Ram.BLK_LAST_H).c0.toNat =
      Blake2b.hashWithInit (blake2bDomainH0 domId) ⟨bs.toArray⟩ := by
    have hLH_eq : (st6.mem Ram.BLK_LAST_H).c0.toNat = (st5.mem Ram.B2_NEXT_H).c0.toNat := by
      rw [hLH6]; rfl
    rw [hLH_eq, hcomp6]
    have hTB5 : (st5.mem Ram.BLK_TOTAL_BYTES).c0.toNat = bs.length := by
      rw [hm5, memWrite_ne (by decide), hFTB, hTB]
      exact gl_toNat_ofNat_of_lt (by rw [gl_order_val]; omega)
    have hHprev : (if isF then blake2bDomainH0 (st5.mem Ram.BLK_DOM_OR_HPREV).c0.toNat
        else tape.b2Table (st5.mem Ram.BLK_DOM_OR_HPREV).c0.toNat) =
        (chainBlocks (blake2bDomainH0 domId) (fun i => bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 nf).1 := by
      have hDP5 : st5.mem Ram.BLK_DOM_OR_HPREV = st0.mem Ram.BLK_DOM_OR_HPREV := by
        rw [hm5, memWrite_ne (by decide), hFDP]
      rw [hDP5]
      by_cases h0 : nf = 0
      · simp only [isF, h0, decide_true, ↓reduceIte, chainBlocks] at hDP ⊢
        rw [hDP, GoldilocksExt5.embed, gl_toNat_ofNat_of_lt (by rw [gl_order_val]; unfold numBlake2bDomains at hdom; omega)]
      · simp only [isF, h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hDP ⊢
        exact hDP
    rw [hTB5, hHprev]
    have hsz : (⟨bs.toArray⟩ : ByteArray).size = bs.length := by simp [ByteArray.size]
    simpa only [hsz, nf, blk] using hashWithInit_from_lazy (blake2bDomainH0 domId) ⟨bs.toArray⟩ (by omega)
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_emitLoadAbs (pc := pc + 58) (addr := Ram.BLK_LAST_H) (hlt _ (by decide)) hcLdLH f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_emitStoreR0Abs (pc := pc + 61) (addr := Ram.RET0) (hlt _ (by decide)) hcStRet f7 st7 hpc7 trivial hrun7
  have hm8 : st8.mem = memWrite st6.mem Ram.RET0 (GoldilocksExt5.embed (st6.mem Ram.BLK_LAST_H).c0) := by
    rw [hq8]; dsimp only; rw [hq7]
  have hSP8 : st8.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat (sp + 1)) := by
    rw [hm8, memWrite_ne (by decide), hSP6, hm5, memWrite_ne (by decide), hFSP]
  have hSpRet8 : (st8.mem sp).c0 = Goldilocks.ofNat retPc := by
    rw [hm8, memWrite_ne (by unfold Ram.RET0 Ram.CALL_STACK_BASE at *; omega),
        hfr6 sp ⟨by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega,
          by unfold B2StreamFootprint Ram.CALL_STACK_BASE Ram.B2_NEXT_H Ram.SCRATCH0 Ram.RET0
              Ram.B2_S0 Ram.B2_S1 StdRam.S14 Ram.BLK_TOTAL_BYTES Ram.BLK_IS_FIRST
              Ram.BLK_DOM_OR_HPREV Ram.BLK_LAST_H Ram.BLK_WORD_IDX Ram.BLK_BYTE_IN_WORD
              Ram.BLK_CUR_LO Ram.BLK_CUR_HI Ram.BLK_BYTE_MUL Ram.BLK_TMP Ram.BLK_W at *; omega,
          by omega⟩,
        hm5, memWrite_ne (by unfold Ram.B2_S0 Ram.CALL_STACK_BASE at *; omega), hFSpRet]
  obtain ⟨f9, st9, hf9, hs9, hpc9, ⟨sp2, hsp2Ord, hsp2, hm9⟩, hrun9⟩ :=
    exec_emitPopRaAndRet (pc := pc + 66) (retPc := retPc) hret hcPop f8 st8 hpc8
      ⟨sp, hSP8, by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega, hSpRet8,
        by unfold Ram.SP Ram.CALL_STACK_BASE at *; omega⟩ hrun8
  have hsp2Eq : sp2 = sp := by
    have h := congrArg GoldilocksExt5.c0 (hsp2.symm.trans hSP8)
    have h1 := gl_ofNat_inj_of_lt (a := sp2 + 1) (b := sp + 1) hsp2Ord
      (by rw [gl_order_val]; unfold Ram.CALL_STACK_BASE at *; omega) (by simpa [GoldilocksExt5.embed] using h)
    omega
  subst sp2
  refine ⟨f9, st9,
    by clear * - hf1 hf2 hf3 hfF hf4 hf5 hf6 hf7 hf8 hf9; omega,
    by clear * - hs1 hs2 hs3 hsF hs4 hs5 hs6 hs7 hs8 hs9; omega,
    hpc9, ⟨?_, by rw [hm9, memWrite_same, hsp], ?_, ?_⟩, hrun9⟩
  · rw [hm9, memWrite_ne (by decide), hm8, memWrite_same]; exact hDig6
  · rw [hm9, memWrite_ne (by decide), hm8, memWrite_ne (by decide), hB2N6]
    have hBN5 : st5.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
      rw [hm5, memWrite_ne (by decide), hFBN]
    rw [hBN5]
    dsimp only [GoldilocksExt5.embed]
    rw [gl_add_toNat_of_lt (by
          rw [gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
          have hord := gl_order_val; clear * - hhOrd hord; omega),
        gl_toNat_ofNat_of_lt (by rw [gl_order_val]; decide)]
  · intro a ⟨haSP, haFoot, haStk⟩
    have hnf : a ≠ Ram.RET0 ∧ a ≠ Ram.B2_S0 := by
      unfold B2StreamFootprint at haFoot
      exact ⟨fun h => haFoot (by simp [h]), fun h => haFoot (by simp [h])⟩
    rw [hm9, memWrite_ne haSP, hm8, memWrite_ne hnf.1,
        hfr6 a ⟨haSP, haFoot, by omega⟩, hm5, memWrite_ne hnf.2, hFFr a ⟨haSP, haFoot, haStk⟩]

end CoreProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
