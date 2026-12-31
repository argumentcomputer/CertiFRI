import CheckBindingWireCells

/-!
# Fixed-width v7 claim and digest constraints

No decoder result, expected digest, compression state or dynamic
choice of trace length is accepted as an unconstrained witness.
Both blocks have 12 rounds by construction. The first 3,209
residuals constrain the 160 input bytes, 64 claimed digest bytes,
the saturated lengths, word ranges and policy values. The rest are
the connected BLAKE2b equations on these very same wires.

The public inputs are still host values. They comprise the policy
row computed from the allowed identity and output claim, the actual
claim bytes, the APQ2 byte slice at offsets 4 through 67, and their
physical lengths. These equations do not compute the policy's B2M16
roots or verify either proof body.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

open ClaimTrace (Eight Cells claimed compression digest)
open ClaimHash (message initial)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64OfBytes)

structure Advice where
  wires : Channels
  front : Vector Compression.Round 12
  frontXor : Eight
  link : Eight
  back : Vector Compression.Round 12
  backXor : Eight

def Advice.cells (w : Advice) : Cells :=
  ⟨w.front.toList,w.frontXor,w.link,w.back.toList,w.backXor⟩

theorem shape (w : Advice) : ClaimTrace.Shape w.cells := by
  simp [ClaimTrace.Shape,Advice.cells]

private theorem same {a b : Advice} (channels : a.wires = b.wires) (cells : a.cells = b.cells) :
    a = b := by
  cases a
  cases b
  simp only [Advice.cells,Cells.mk.injEq,Advice.mk.injEq] at cells ⊢
  exact ⟨channels,Vector.toList_inj.mp cells.1,cells.2.1,cells.2.2.1,
    Vector.toList_inj.mp cells.2.2.2.1,cells.2.2.2.2⟩

def honest (p : Policy) (i : Issue) : Advice :=
  let t := ClaimTrace.generate (message p)
  let h := ClaimTrace.generate_shape (message p)
  ⟨actual i,⟨t.first.toArray,by rw [List.size_toArray];exact h.1⟩,
    t.firstXor,t.link,⟨t.last.toArray,by rw [List.size_toArray];exact h.2⟩,t.lastXor⟩

theorem honest_cells (p : Policy) (i : Issue) :
    (honest p i).cells = ClaimTrace.generate (message p) := by
  simp [Advice.cells,honest]

def hashGates (v : Channels) (t : Cells) :=
  compression (digest initial) (first v) 128 false t.first t.firstXor t.link ++
  compression t.link (last v) 144 true t.last t.lastXor v.result

def constraints (p : Policy) (i : Issue) (w : Advice) : List F :=
  publicGates p i w.wires ++ hashGates w.wires w.cells

def check (p : Policy) (i : Issue) (w : Advice) := zero (constraints p i w)

theorem count (p : Policy) (i : Issue) (w : Advice) :
    (constraints p i w).length = 105865 := by
  rw [constraints,List.length_append,public_size,hashGates,List.length_append,
    ClaimTrace.compression_size _ _ _ _ _ _ _ (shape w).1,
    ClaimTrace.compression_size _ _ _ _ _ _ _ (shape w).2]

attribute [local irreducible] ClaimTrace.compression ClaimTrace.generate
  ClaimTrace.check ClaimHash.trace v7ClaimDigest64OfBytes

theorem connect {p : Policy} {i : Issue} (ok : p.expects i.claims = true) (t : Cells) :
    hashGates (actual i) t = ClaimTrace.gates (message p) (ClaimTrace.output (claimed i)) t := by
  obtain ⟨front,back,d⟩ := inputs ok
  rw [hashGates,front,back,d]
  rfl

theorem check_iff (p : Policy) (i : Issue) (w : Advice) :
    check p i w = true ↔
      w.wires = actual i ∧ ClaimTrace.check p i w.cells = true := by
  rw [check,constraints,ClaimTrace.zero_append,Bool.and_eq_true,public_iff,
    ClaimTrace.equations,←ClaimTrace.zero_iff]
  constructor
  · rintro ⟨⟨ok,len,eq⟩,g⟩
    rw [eq,connect ok] at g
    exact ⟨eq,ok,len,shape w,g⟩
  · rintro ⟨eq,ok,len,_,g⟩
    exact ⟨⟨ok,len,eq⟩,by rw [eq,connect ok];exact g⟩

theorem faithful (p : Policy) (i : Issue) (w : Advice) :
    check p i w = true ↔ w = honest p i ∧ p.expects i.claims = true ∧
      v7ClaimDigest64OfBytes i.claims = .ok (claimed i) := by
  rw [check_iff,ClaimTrace.check_iff,ClaimHash.replay_iff]
  constructor
  · rintro ⟨wires,⟨ok,_,hash⟩,trace⟩
    exact ⟨same wires (trace.trans (honest_cells p i).symm),ok,hash⟩
  · rintro ⟨rfl,ok,hash⟩
    exact ⟨rfl,⟨ok,rfl,hash⟩,honest_cells p i⟩

theorem equations (p : Policy) (i : Issue) (w : Advice) :
    (∀ z ∈ constraints p i w, z = 0) ↔
      w = honest p i ∧ p.allowed.size = 144 ∧
      Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims = some #[(expected p).toArray] ∧
      v7ClaimDigest64OfBytes i.claims = .ok (claimed i) := by
  rw [←ClaimTrace.zero_iff,←check,faithful,expects_iff]
  constructor
  · rintro ⟨eq,⟨size,_,source⟩,digestEq⟩
    exact ⟨eq,size,source.symm ▸ ClaimHash.decode_policy p,digestEq⟩
  · rintro ⟨eq,size,read,digestEq⟩
    have source := (encoded_of_decode read).trans (ClaimHash.stored p).symm
    exact ⟨eq,⟨size,by rw [source,ClaimHash.stored_size],source⟩,digestEq⟩

theorem unique_iff (p : Policy) (i : Issue) :
    (∃! w, ∀ z ∈ constraints p i w, z = 0) ↔
      p.allowed.size = 144 ∧
      Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims = some #[(expected p).toArray] ∧
      v7ClaimDigest64OfBytes i.claims = .ok (i.packet.extract 4 68) := by
  constructor
  · rintro ⟨w,h,_⟩
    exact ((equations ..).mp h).2
  · intro ok
    exact ⟨honest p i,(equations ..).mpr ⟨rfl,ok⟩,fun _ h => ((equations ..).mp h).1⟩

theorem solve {p : Policy} {i : Issue} (receipt : ClaimHash.Receipt p i) :
    ∃! w, ∀ z ∈ constraints p i w, z = 0 :=
  (unique_iff p i).mpr ⟨((expects_iff ..).mp receipt.1).1,receipt.2.2.1,receipt.2.2.2.1⟩

theorem linked {p : Policy} {i : Issue}
    (yes : verifyLinked p i.vk i.claims i.envelope i.packet = true) :
    ∃! w, ∀ z ∈ constraints p i w, z = 0 :=
  solve (ClaimHash.linked yes)

theorem oracle {p : Policy} {i : Issue} {s : OuterAir.FirstFold.Setup}
    (setup : Fp128.setup? Fp128.seed = some s) {H : OuterAir.Paired.Public.Hash}
    (yes : (program p i).run H = true) :
    ∃! w, ∀ z ∈ constraints p i w, z = 0 :=
  solve (ClaimHash.oracle setup yes)

theorem invalid_encoding {p : Policy} {i : Issue}
    (bad : Cryptix.CertiFRI.P3.Wire.decodeClaims i.claims ≠ some #[(expected p).toArray])
    (w : Advice) : check p i w = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact bad ((equations ..).mp ((ClaimTrace.zero_iff ..).mp h)).2.2.1

theorem changed_cells {p : Policy} {i : Issue} {w : Advice} (h : w ≠ honest p i) :
    check p i w = false :=
  Bool.eq_false_iff.mpr fun ok => h ((faithful ..).mp ok).1

theorem claim_mismatch {p : Policy} {i : Issue}
    (h : v7ClaimDigest64OfBytes i.claims ≠ .ok (i.packet.extract 4 68)) (w : Advice) :
    check p i w = false :=
  Bool.eq_false_iff.mpr fun ok => h ((faithful ..).mp ok).2.2

#print axioms length_iff
#print axioms octet_word
#print axioms byte_iff
#print axioms bindWord_iff
#print axioms decompose_iff
#print axioms balance_iff
#print axioms range_iff
#print axioms layout_iff
#print axioms encoded_of_decode
#print axioms complete_bytes
#print axioms decode_iff
#print axioms canonical_iff
#print axioms public_iff
#print axioms inputs
#print axioms connect
#print axioms count
#print axioms check_iff
#print axioms equations
#print axioms unique_iff
#print axioms linked
#print axioms oracle
#print axioms invalid_encoding
#print axioms changed_cells
#print axioms claim_mismatch

/-- The output wires are the actual typed APQ2 claim. The same
eighteen payload words passed to the hash agree with the host's
Goldilocks row, coefficient for coefficient. -/
theorem checked_statement {p : Policy} {i : Issue} {w : Advice} (ok : check p i w = true) :
    ∃ st : OuterAir.Paired.Public.Statement, statement? i.claims p.cm = some st ∧
      st.claim.toBytes = i.packet.extract 4 68 ∧ st.cm = p.cm ∧
      w.wires.result = ClaimTrace.digest st.claim ∧
      ∀ j, body w.wires.batch j = word ((expected p).get j).val := by
  obtain ⟨rfl,source,digestEq⟩ := (faithful ..).mp ok
  let d := hashWithInit initial (message p)
  have same := ((expects_iff ..).mp source).2.2
  have encoded : v7ClaimDigest64OfBytes i.claims = .ok d.toBytes := by
    rw [same,ClaimHash.digest_policy]
  have claim : d.toBytes = claimed i := Except.ok.inj (encoded.symm.trans digestEq)
  refine ⟨⟨d,p.cm⟩,(statement_iff ..).mpr ⟨encoded,rfl⟩,claim,rfl,?_,?_⟩
  · change (actual i).result = ClaimTrace.digest d
    rw [(inputs source).2.2,←claim,ClaimTrace.output_eq]
  · intro j
    change body (bytes 20 i.claims) j = _
    rw [body_bytes,same,(represents_policy p).2.2.2 j]

#print axioms checked_statement

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire
