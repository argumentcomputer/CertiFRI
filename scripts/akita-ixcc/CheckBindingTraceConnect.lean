import CheckBindingTraceFeed

/-!
# Connecting the two compression traces

The first 128-byte block uses counter 128 and no last-block flag.
Its constrained digest cells are the chaining input of the second
block. The second counter is 144 and the last-block flag is set.
All advice consists of field cells and the two lists of mixing rows.
The checker constrains both lists to length 12.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimTrace

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake
open Cryptix.CertiBlake2b
open Fp128 (F)

open Compression (Round)
open ClaimHash (initial)

structure Cells where
  first : List Round
  firstXor : Eight
  link : Eight
  last : List Round
  lastXor : Eight

def Shape (t : Cells) := t.first.length = 12 ∧ t.last.length = 12

/-- The exact same `t.link` wires are used on both sides. -/
def gates (msg : ByteArray) (out : Eight) (t : Cells) : List F :=
  compression (digest initial) (input msg 0) 128 false t.first t.firstXor t.link ++
  compression t.link (input msg 128) 144 true t.last t.lastXor out

theorem gates_length (msg : ByteArray) (out : Eight) (t : Cells) (shape : Shape t) :
    (gates msg out t).length = 102656 := by
  rw [gates,List.length_append,compression_size _ _ _ _ _ _ _ shape.1,
    compression_size _ _ _ _ _ _ _ shape.2]

def chained (msg : ByteArray) :=
  compress initial (bytesBlock msg 0) 128 0 false

def result (msg : ByteArray) :=
  compress (chained msg) (bytesBlock msg 128) 144 0 true

/-- The native compressor is used only to construct the honest advice
and to state the refinement target. -/
def generate (msg : ByteArray) : Cells :=
  let first := bytesBlock msg 0
  let last := bytesBlock msg 128
  ⟨Compression.trace initial first 128 0 false,xorWitness initial first 128 false,
    digest (chained msg),Compression.trace (chained msg) last 144 0 true,
    xorWitness (chained msg) last 144 true⟩

theorem generate_shape (msg : ByteArray) : Shape (generate msg) := by
  simp only [Shape,generate,Compression.trace,Compression.length,and_self]

attribute [local irreducible] compress initial bytesBlock digest compression

theorem result_hash {msg : ByteArray} (size : msg.size = 144) :
    result msg = hashWithInit initial msg := by
  rw [hashWithInit,size]
  rfl

theorem constraints (msg : ByteArray) (out : Eight) (t : Cells) (shape : Shape t) :
    zero (gates msg out t) = true ↔ t = generate msg ∧ out = digest (result msg) := by
  rw [gates,zero_append,Bool.and_eq_true,input_eq,input_eq,
    compression_iff _ _ _ _ _ _ _ shape.1]
  constructor
  · rintro ⟨⟨front,a,link⟩,tail⟩
    rw [link,compression_iff _ _ _ _ _ _ _ shape.2] at tail
    obtain ⟨last,b,finalEq⟩ := tail
    refine ⟨?_,finalEq⟩
    cases t
    exact Cells.mk.injEq .. |>.mpr ⟨front,a,link,last,b⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    exact (compression_iff _ _ _ _ _ _ _ shape.2).mpr ⟨rfl,rfl,rfl⟩

theorem zero_iff (xs : List F) : zero xs = true ↔ ∀ residual ∈ xs, residual = 0 := by
  simp only [zero,List.all_eq_true,beq_iff_eq]

/-- For these byte lengths, solving all the field equations is equivalent
to the declared digest and the uniquely determined internal witness. -/
theorem correspondence {msg out : ByteArray} (size : msg.size = 144) (width : out.size = 64)
    (t : Cells) :
    (Shape t ∧ ∀ z ∈ gates msg (output out) t, z = 0) ↔
      t = generate msg ∧ out = (hashWithInit initial msg).toBytes := by
  rw [←zero_iff,←result_hash size]
  constructor
  · rintro ⟨shape,h⟩
    rw [constraints msg _ _ shape,output_iff width] at h
    exact h
  · rintro ⟨rfl,h⟩
    have shape := generate_shape msg
    exact ⟨shape,(constraints msg _ _ shape).mpr ⟨rfl,(output_iff width _).mpr h⟩⟩

end Ix.Cert.Akita.Binding.QromBridge.ClaimTrace
