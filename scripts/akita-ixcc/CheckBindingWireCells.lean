import CheckBindingWireCodec

/-!
# The original batch and digest supply the compression wires

All 20 batch words, 18 range slacks and eight digest words are
advice. Their equations force one value for every cell. The expected
row is the policy output already derived by Ix. The caller supplies
the actual byte values and the three saturated physical lengths.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

open ClaimTrace (Eight Sixteen claimed)

structure Channels where
  batch : Words 20
  gaps : Words 18
  result : Words 8

def actual (i : Issue) : Channels :=
  ⟨bytes 20 i.claims,fun j => slack (read i.claims j),bytes 8 (claimed i)⟩

def expected (p : Policy) : Row18 := ⟨ClaimHash.row p,ClaimHash.row_size p⟩

theorem represents_policy (p : Policy) : Represents p.claimsBytes (expected p) :=
  (decode_iff p.claimsBytes (expected p)).mp (ClaimHash.decode_policy p)

def equality (p : Policy) (v : Words 20) :=
  List.ofFn fun i : Fin 18 => pack (body v i) - pack (word ((expected p).get i).val)

theorem equality_iff (p : Policy) (b : ByteArray) :
    zero (equality p (bytes 20 b)) = true ↔
      ∀ i, read b i = ((expected p).get i).val := by
  rw [equality,vector_zero]
  simp only [body_bytes,word_eq]

def publicGates (p : Policy) (i : Issue) (v : Channels) :=
  layout i.claims v.batch v.gaps ++ equality p v.batch ++
    [lengthGate 144 p.allowed.size,lengthGate 64 (claimed i).size] ++
    decompose (claimed i) v.result

theorem public_size (p : Policy) (i : Issue) (v : Channels) :
    (publicGates p i v).length = 3209 := by
  simp only [publicGates,List.length_append,layout_size,equality,List.length_ofFn,
    List.length_cons,List.length_nil,decompose_size]

private theorem physical (a b : ℕ) :
    zero [lengthGate 144 a,lengthGate 64 b] = true ↔ a = 144 ∧ b = 64 := by
  simp only [zero,List.all_cons,List.all_nil,Bool.and_eq_true,beq_iff_eq,and_true,
    length_iff 144 _ (by decide),length_iff 64 _ (by decide)]

theorem public_iff (p : Policy) (i : Issue) (v : Channels) :
    zero (publicGates p i v) = true ↔
      p.expects i.claims = true ∧ (claimed i).size = 64 ∧ v = actual i := by
  rw [expects_iff]
  obtain ⟨batch,gaps,out⟩ := v
  simp only [publicGates,ClaimTrace.zero_append,Bool.and_eq_true,layout_iff,physical,decompose_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨size,one,len,_⟩,rfl,rfl⟩,same⟩,allowed,width⟩,rfl⟩
    have decoded := (decode_iff i.claims (expected p)).mpr
      ⟨size,one,len,(equality_iff ..).mp same⟩
    have wire := (encoded_of_decode decoded).trans (ClaimHash.stored p).symm
    exact ⟨⟨allowed,size,wire⟩,width,rfl⟩
  · rintro ⟨⟨allowed,_,same⟩,width,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := Channels.mk.inj eq
    have decoded : Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims = some #[(expected p).toArray] :=
      same.symm ▸ ClaimHash.decode_policy p
    have canon := (canonical_iff i.claims).mpr ⟨expected p,decoded⟩
    exact ⟨⟨⟨⟨canon,rfl,rfl⟩,(equality_iff ..).mpr ((decode_iff ..).mp decoded).2.2.2⟩,
      allowed,width⟩,rfl⟩

/-- These selectors consume the actual checked field cells. Neither
bincode length participates in the v7 digest. -/
def first (v : Channels) : Sixteen := fun i => body v.batch ⟨i.val,by omega⟩

def last (v : Channels) : Sixteen := fun i =>
  if h : i.val < 2 then body v.batch ⟨16+i.val,by omega⟩ else word 0

private theorem value {p : Policy} {i : Issue} (h : p.expects i.claims = true) (j : Fin 18) :
    body (actual i).batch j = ClaimTrace.byteWord (ClaimHash.message p) (8*j.val) := by
  have same := ((expects_iff ..).mp h).2.2
  rw [actual]
  dsimp only
  rw [body_bytes,same,(represents_policy p).2.2.2 j,ClaimTrace.source_word]
  rfl

theorem inputs {p : Policy} {i : Issue} (h : p.expects i.claims = true) :
    first (actual i) = ClaimTrace.input (ClaimHash.message p) 0 ∧
    last (actual i) = ClaimTrace.input (ClaimHash.message p) 128 ∧
    (actual i).result = ClaimTrace.output (claimed i) := by
  refine ⟨?_,?_,?_⟩
  · funext j
    rw [first,value h,ClaimTrace.input,Nat.zero_add]
  · funext j
    by_cases bound : j.val < 2
    · rw [last,dite_eq_left bound,value h,ClaimTrace.input]
      dsimp only
      rw [show 8*(16+j.val) = 128+8*j.val by omega]
    · rw [last,dite_eq_right bound,ClaimTrace.second_padding p j (by omega)]
  · funext j
    exact (ClaimTrace.little_endian _ _).symm

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire
