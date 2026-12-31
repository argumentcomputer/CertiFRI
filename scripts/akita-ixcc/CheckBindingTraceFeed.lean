import CheckBindingTraceRounds

/-!
# Compression boundaries in the field constraints

The two XOR layers of the BLAKE2b feedforward use an explicit
intermediate bit vector. An arbitrary supplied intermediate need not
be Boolean a priori. Vanishing equations force each of its bits and
every output bit to the unique correct value.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimTrace

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake
open Cryptix.CertiBlake2b
open Fp128 (F)

open Compression (Round Working)
open scoped Fin.CommRing

private theorem xor_bit (x y : Bool) :
    bit (x ^^ y) = bit x + bit y - 2 * bit x * bit y := by
  cases x <;> cases y <;> decide +kernel

private theorem all_zero {n : ℕ} (f : Fin n → F) :
    zero (List.ofFn f) = true ↔ ∀ i, f i = 0 := by
  rw [zero,List.all_eq_true]
  constructor
  · exact fun h i => beq_iff_eq.mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h a mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact beq_iff_eq.mpr (h i)

theorem xor_zero (x y : UInt64) (z : Word) :
    zero (xorGates 0 (word x) (word y) z) = true ↔ z = word (x ^^^ y) := by
  rw [xorGates,all_zero,funext_iff]
  refine forall_congr' fun i => ?_
  have j : Fin.ofNat 64 (i.val + (0 : UInt64).toNat) = i := Fin.ofNat_val_eq_self i
  dsimp only
  rw [j,sub_eq_zero]
  simp only [word,UInt64.toBitVec_xor,BitVec.getLsbD_xor,xor_bit]

def layer (x y z : Eight) : List F :=
  (List.ofFn fun i => xorGates 0 (x i) (y i) (z i)).flatten

theorem layer_zero (x y z : Eight) :
    zero (layer x y z) = true ↔ ∀ i, zero (xorGates 0 (x i) (y i) (z i)) = true := by
  simp only [layer,zero,List.all_eq_true,List.mem_flatten,List.mem_ofFn]
  constructor
  · exact fun h i a ha => h a ⟨_,⟨i,rfl⟩,ha⟩
  · rintro h a ⟨l,⟨i,rfl⟩,mem⟩
    exact h i a mem

def lower (v : Sixteen) : Eight := fun i => v ⟨i.val,by omega⟩
def upper (v : Sixteen) : Eight := fun i => v ⟨i.val+8,by omega⟩

def feed (h : Eight) (v : Sixteen) (mid out : Eight) :=
  layer h (lower v) mid ++ layer mid (upper v) out

def partialXor (h : Digest64) (s : Working) : Eight :=
  eight (word (h.w0 ^^^ s.v0)) (word (h.w1 ^^^ s.v1))
    (word (h.w2 ^^^ s.v2)) (word (h.w3 ^^^ s.v3))
    (word (h.w4 ^^^ s.v4)) (word (h.w5 ^^^ s.v5))
    (word (h.w6 ^^^ s.v6)) (word (h.w7 ^^^ s.v7))

attribute [local irreducible] word xorGates

theorem feed_iff (h : Digest64) (s : Working) (mid out : Eight) :
    zero (feed (digest h) (state s) mid out) = true ↔
      mid = partialXor h s ∧ out = digest (finalizeCompress h s) := by
  rw [feed,zero_append,Bool.and_eq_true,layer_zero]
  have a : (∀ i, zero (xorGates 0 (digest h i) (lower (state s) i) (mid i)) = true) ↔
      mid = partialXor h s := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    fin_cases i <;> exact xor_zero _ _ _
  rw [a]
  apply and_congr_right
  intro eq
  rw [eq,layer_zero,funext_iff]
  refine forall_congr' fun i => ?_
  fin_cases i <;> exact xor_zero _ _ _

theorem layer_size (x y z : Eight) : (layer x y z).length = 512 := by
  simp only [layer,List.length_flatten,List.map_ofFn,Function.comp_def,xorGates,List.length_ofFn]
  rfl

/-- Both blocks in the claim calculation have zero high counter.
The low counter and finalization flag are public constants. -/
def start (h : Eight) (count : UInt64) (last : Bool) : Sixteen :=
  sixteen (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)
    (word iv.w0) (word iv.w1) (word iv.w2) (word iv.w3)
    (word (iv.w4 ^^^ count)) (word (iv.w5 ^^^ 0))
    (word (iv.w6 ^^^ (if last then 0xffffffffffffffff else 0))) (word iv.w7)

theorem start_eq (h : Digest64) (count : UInt64) (last : Bool) :
    start (digest h) count last = state (initCompressState h count 0 last) := rfl

def compression (h : Eight) (m : Sixteen) (count : UInt64) (last : Bool)
    (rs : List Round) (mid out : Eight) :=
  let s := start h count last
  walk 0 s m rs ++ feed h (finish s rs) mid out

def xorWitness (h : Digest64) (m : Block) (count : UInt64) (last : Bool) :=
  partialXor h (rounds12 (initCompressState h count 0 last) m)

theorem compression_iff (h : Digest64) (m : Block) (count : UInt64) (last : Bool)
    (rs : List Round) (mid out : Eight) (len : rs.length = 12) :
    zero (compression (digest h) (block m) count last rs mid out) = true ↔
      rs = Compression.trace h m count 0 last ∧ mid = xorWitness h m count last ∧
      out = digest (compress h m count 0 last) := by
  unfold compression
  dsimp only
  rw [start_eq,zero_append,Bool.and_eq_true,walk_iff,len]
  unfold Compression.trace
  apply and_congr_right
  intro correct
  rw [correct,finish_generated,feed_iff]
  rfl

theorem compression_size (h : Eight) (m : Sixteen) (count : UInt64) (last : Bool)
    (rs : List Round) (mid out : Eight) (len : rs.length = 12) :
    (compression h m count last rs mid out).length = 51328 := by
  simp only [compression,feed,List.length_append,walk_length,len,layer_size]

end Ix.Cert.Akita.Binding.QromBridge.ClaimTrace
