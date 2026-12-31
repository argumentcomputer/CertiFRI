import CheckBindingTraceConnect

/-!
# Field-equation correspondence for the original v7 aggregation claim

The policy fixes the bytes. The checker decodes those bytes, takes
the 64 digest bytes directly from the APQ2 packet and checks two
connected blocks of field equations. It computes no native hash to
decide those equations. This local relation leaves the rest of the
Ix verifier and its trace encoding separate.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimTrace

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake
open Cryptix.CertiBlake2b
open Fp128 (F)

open Cryptix.CertiFRI.P3 (Goldilocks)
open ClaimHash (message row)

/-- Extending an already complete word cannot change its value. -/
private theorem keep (xs : List Goldilocks) (b : ByteArray) (off : ℕ)
    (done : off + 8 ≤ b.size) :
    word64 (xs.foldl Goldilocks.pushBytes b) off = word64 b off := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    change word64 (xs.foldl Goldilocks.pushBytes (pushWord64 b x.val)) off = _
    rw [ih _ (by rw [pushWord64_size];omega),word64_pushWord64_lt done]

private theorem field_at (xs : List Goldilocks) (b : ByteArray) (i : ℕ)
    (hi : i < xs.length) :
    word64 (xs.foldl Goldilocks.pushBytes b) (b.size+8*i) = (xs[i]'hi).val := by
  induction xs generalizing i b with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldl_cons]
    change word64 (xs.foldl Goldilocks.pushBytes (pushWord64 b x.val)) _ = _
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,keep _ _ _ (by rw [pushWord64_size]),word64_pushWord64]
      rfl
    | succ i =>
      have hit : i < xs.length := Nat.lt_of_succ_lt_succ hi
      rw [show b.size+8*(i+1) = (pushWord64 b x.val).size+8*i by rw [pushWord64_size];omega,
        ih _ i hit]
      rfl

theorem source_word (p : Policy) (i : Fin 18) :
    byteWord (message p) (8*i.val) =
      word (((row p)[i.val]'(i.isLt.trans_eq (ClaimHash.row_size p).symm)).val) := by
  have hi : i.val < (row p).toList.length := by rw [Array.length_toList,ClaimHash.row_size];exact i.isLt
  have seen := field_at (row p).toList .empty i.val hi
  rw [Array.foldl_toList,ByteArray.size_empty,Nat.zero_add,Array.getElem_toList] at seen
  rw [little_endian]
  exact congrArg word seen

theorem second_padding (p : Policy) (i : Fin 16) (hi : 2 ≤ i.val) :
    input (message p) 128 i = word 0 := by
  rw [input]
  exact padded _ _ (by rw [ClaimHash.message_size];omega)

def claimed (i : Issue) := i.packet.extract 4 68

def check (p : Policy) (i : Issue) (t : Cells) : Bool :=
  p.expects i.claims && decide ((claimed i).size = 64) &&
    decide (t.first.length = 12 ∧ t.last.length = 12) &&
    (Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims).any fun cs =>
      zero (gates (ClaimHash.flatten cs) (output (claimed i)) t)

attribute [local irreducible] hashWithInit gates ClaimHash.message
  Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes

theorem equations (p : Policy) (i : Issue) (t : Cells) :
    check p i t = true ↔ p.expects i.claims = true ∧ (claimed i).size = 64 ∧
      Shape t ∧ ∀ z ∈ gates (message p) (output (claimed i)) t, z = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc,Shape]
  apply and_congr_right
  intro ok
  rw [((expects_iff ..).mp ok).2.2,ClaimHash.decode_policy,Option.any_some,zero_iff]
  rw [ClaimHash.message]

theorem check_iff (p : Policy) (i : Issue) (t : Cells) :
    check p i t = true ↔
      ClaimHash.replay p i (ClaimHash.trace p) = true ∧ t = generate (message p) := by
  rw [equations,ClaimHash.replay_iff]
  constructor
  · rintro ⟨expected,width,h⟩
    obtain ⟨unique,bytes⟩ := (correspondence (ClaimHash.message_size p) width t).mp h
    refine ⟨⟨expected,rfl,?_⟩,unique⟩
    rw [((expects_iff ..).mp expected).2.2,ClaimHash.digest_policy]
    exact congrArg Except.ok bytes.symm
  · rintro ⟨⟨expected,_,hash⟩,eq⟩
    rw [((expects_iff ..).mp expected).2.2,ClaimHash.digest_policy] at hash
    have bytes : claimed i = (hashWithInit ClaimHash.initial (message p)).toBytes :=
      (Except.ok.inj hash).symm
    have width : (claimed i).size = 64 := by rw [bytes,Digest64.toBytes_size]
    exact ⟨expected,width,(correspondence (ClaimHash.message_size p) width t).mpr ⟨eq,bytes⟩⟩

theorem gate_count {p : Policy} {i : Issue} {t : Cells} (ok : check p i t = true) :
    (gates (message p) (output (claimed i)) t).length = 102656 :=
  gates_length _ _ _ ((equations ..).mp ok).2.2.1

theorem solve {p : Policy} {i : Issue} (r : ClaimHash.Receipt p i) :
    ∃! t, check p i t = true := by
  have canonical := (r.2.2.2.2.1 _).mpr rfl
  exact ⟨generate (message p),(check_iff ..).mpr ⟨canonical,rfl⟩,
    fun _ h => ((check_iff ..).mp h).2⟩

theorem linked {p : Policy} {i : Issue}
    (yes : verifyLinked p i.vk i.claims i.envelope i.packet = true) :
    ∃! t, check p i t = true :=
  solve (ClaimHash.linked yes)

theorem oracle {p : Policy} {i : Issue} {s : OuterAir.FirstFold.Setup}
    (setup : Fp128.setup? Fp128.seed = some s) {H : OuterAir.Paired.Public.Hash}
    (yes : (program p i).run H = true) : ∃! t, check p i t = true :=
  solve (ClaimHash.oracle setup yes)

theorem reject_modified {p : Policy} {i : Issue} {t : Cells}
    (different : t ≠ generate (message p)) : check p i t = false :=
  Bool.eq_false_iff.mpr fun ok => different ((check_iff ..).mp ok).2

/-- Eliminating the advice yields exactly the digest relation.
Authorization of the full Ix issue still requires the separate
inner and APQ2 verifier calls. -/
theorem solvable_iff (p : Policy) (i : Issue) :
    (∃ t, check p i t = true) ↔ p.expects i.claims = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes i.claims =
        .ok (i.packet.extract 4 68) := by
  simp only [check_iff,ClaimHash.replay_iff,true_and]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem agreement {p : Policy} {i : Issue}
    (yes : verifyLinked p i.vk i.claims i.envelope i.packet = true) :
    let t := generate (message p)
    check p i t = true ∧
    (gates (message p) (output (claimed i)) t).length = 102656 ∧
    (∀ residual ∈ gates (message p) (output (claimed i)) t, residual = 0) ∧
    (∀ u, check p i u = true → u = t) := by
  intro t
  obtain ⟨u,ok,_⟩ := linked (p := p) (i := i) yes
  have h := (check_iff p i t).mpr ⟨((check_iff ..).mp ok).1,rfl⟩
  exact ⟨h,gate_count h,((equations ..).mp h).2.2.2,fun _ hu => ((check_iff ..).mp hu).2⟩

#print axioms little_endian
#print axioms input_eq
#print axioms output_iff
#print axioms schedule_eq
#print axioms source_word
#print axioms second_padding
#print axioms round_iff
#print axioms walk_iff
#print axioms finish_generated
#print axioms feed_iff
#print axioms compression_iff
#print axioms constraints
#print axioms correspondence
#print axioms equations
#print axioms check_iff
#print axioms solvable_iff
#print axioms reject_modified
#print axioms gate_count
#print axioms agreement
#print axioms linked
#print axioms oracle

end Ix.Cert.Akita.Binding.QromBridge.ClaimTrace
