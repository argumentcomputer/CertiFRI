import CheckV7Raw

/-!
# A single shard of Ix's transparent v7 byte verifier

The one-header condition is supplied explicitly. The batch messages
remain part of the transcript and of the residual equation. The proof
separates the fixed-trace activity policy from the checks performed by
the raw byte verifier.
-/

set_option autoImplicit false

namespace Ix.Cert.Akita.Binding.V7Raw

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiWHIR
open Ix.Cert.MultiStark.V7PureVerifier

abbrev Header := ShardHeader Goldilocks Digest64
abbrev Shard := Stark.Proof Goldilocks GoldilocksExt5 Digest64
  (PrunedPaths Digest64) (PrunedPaths Digest64)
abbrev PinRows := Array (Array GoldilocksExt5)

variable (k : DecodedV7Key) (pb : Body)

def pinning := challenger.sampleExt (challenger.observeAll (initial k.seed k.vkDigest64)
  (batchFirstMessage k.sys pb.batch.preamble))

def lookup := lookupChallenges challenger
  (challenger.observeAll (pinning k pb).2 (pinnedMessage pb.pinned))

def messageSum := messagesAccumulator (lookup k pb).1 (lookup k pb).2.1
  (pb.batch.preamble.messages.toList.map fun m => (m.args,m.multiplicity))

attribute [local irreducible] challenger initial batchFirstMessage lookupChallenges
  messagesAccumulator claimsAccumulator checkAfterChallengesPinned Stark.shapeOk
  decodeV7Key decodeClaims run orderedClaims canonical

variable {k pb} {h : Header} {shard : Shard} {pins : PinRows}
  {expected : Array (Array Goldilocks)}

theorem single_claims (hs : pb.batch.preamble.headers = #[h]) :
    orderedClaims pb = h.claims := by
  rw [claims_map,Hop3Air.v7BatchClaims,hs]
  simp

theorem typed_layout (yes : typed k pb = true) :
    pb.batch.preamble.headers.size ≠ 0 ∧
    pb.batch.preamble.headers.size = pb.batch.proofs.size ∧
    pinsOk k.sys pb.batch.preamble pb.pinned = true := by
  simp only [typed,verifyBatchPinned,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at yes
  exact ⟨yes.1.1.1,yes.1.1.2,yes.1.2⟩

theorem typed_one_iff (hs : pb.batch.preamble.headers = #[h])
    (ps : pb.batch.proofs = #[shard]) (zs : pb.pinned = #[pins]) :
    typed k pb = true ↔
      shardPinsOk k.sys h.active pins = true ∧
      (messageSum k pb).1 = true ∧
      shardOkPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
        challenger k.sys (lookup k pb).2.2 (lookup k pb).1 (lookup k pb).2.1
        (pinning k pb).1 0 h pins shard = true ∧
      (messageSum k pb).2 + residual shard = 0 := by
  obtain ⟨⟨⟨headers,msgs⟩,proofs⟩,allPins⟩ := pb
  dsimp only at hs ps zs
  subst headers proofs allPins
  simp [typed,verifyBatchPinned,pinsOk,messageSum,lookup,pinning,Array.getD]
  constructor
  · rintro ⟨⟨_,layout⟩,⟨good,each⟩,balance⟩
    exact ⟨layout,good,each h shard 0 (List.Mem.head _),balance⟩
  · rintro ⟨layout,good,yes,balance⟩
    refine ⟨⟨rfl,layout⟩,⟨good,?_⟩,balance⟩
    intro a b i mem
    change ((a,b),i) ∈ [((h,shard),0)] at mem
    cases List.mem_singleton.mp mem
    exact yes

theorem shard_iff (s : State) (beta gamma z0 : GoldilocksExt5) :
    shardOkPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
      challenger k.sys s beta gamma z0 0 h pins shard = true ↔
    Stark.shapeOk k.sys shard = true ∧ h.active = shard.active ∧
    h.stage1Commit = shard.stage1Commit ∧ h.logDegrees = shard.logDegrees ∧
    (claimsAccumulator beta gamma h.claims).1 = true ∧
    checkAfterChallengesPinned (decide (1 < k.sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs
      challenger k.sys shard (challenger.observe s (observeNat 0)) beta gamma
      (claimsAccumulator beta gamma h.claims).2 z0 pins = true := by
  simp only [shardOkPinned,Bool.and_eq_true,beq_iff_eq,and_assoc]
  rfl

/-- Facts about the actual decoded header, proof and opening rows. -/
structure Single (k : DecodedV7Key) (expected : Array (Array Goldilocks))
    (pb : Body) (h : Header) (shard : Shard) (pins : PinRows) : Prop where
  headers : pb.batch.preamble.headers = #[h]
  proofs : pb.batch.proofs = #[shard]
  pinned : pb.pinned = #[pins]
  claims : h.claims = expected
  layout : shardPinsOk k.sys h.active pins = true
  messages : (messageSum k pb).1 = true
  shape : Stark.shapeOk k.sys shard = true
  active : h.active = shard.active
  stage1 : h.stage1Commit = shard.stage1Commit
  degrees : h.logDegrees = shard.logDegrees
  accumulator : (claimsAccumulator (lookup k pb).1 (lookup k pb).2.1 h.claims).1 = true
  checked : checkAfterChallengesPinned (decide (1 < k.sys.fri.maxLogArity))
    v7InputMmcs v7FriMmcs challenger k.sys shard
    (challenger.observe (lookup k pb).2.2 (observeNat 0)) (lookup k pb).1 (lookup k pb).2.1
    (claimsAccumulator (lookup k pb).1 (lookup k pb).2.1 h.claims).2
    (pinning k pb).1 pins = true
  balanced : (messageSum k pb).2 + residual shard = 0

theorem one_shard (size : pb.batch.preamble.headers.size = 1)
    (claims : orderedClaims pb = expected) (yes : typed k pb = true) :
    ∃ h shard pins, Single k expected pb h shard pins := by
  obtain ⟨_,same,layout⟩ := typed_layout yes
  have pinSize := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp layout).1).trans size
  obtain ⟨h,hs⟩ := Array.size_eq_one_iff.mp size
  obtain ⟨shard,ps⟩ := Array.size_eq_one_iff.mp (same.symm.trans size)
  obtain ⟨pins,zs⟩ := Array.size_eq_one_iff.mp pinSize
  obtain ⟨layout,ms,accept,bal⟩ := (typed_one_iff hs ps zs).mp yes
  obtain ⟨shape,active,stage1,logs,acc,checked⟩ := (shard_iff ..).mp accept
  exact ⟨h,shard,pins,hs,ps,zs,(single_claims hs).symm.trans claims,layout,ms,shape,active,
    stage1,logs,acc,checked,bal⟩

theorem Single.verified (s : Single k expected pb h shard pins) : typed k pb = true :=
  (typed_one_iff s.headers s.proofs s.pinned).mpr
    ⟨s.layout,s.messages,(shard_iff ..).mpr
      ⟨s.shape,s.active,s.stage1,s.degrees,s.accumulator,s.checked⟩,s.balanced⟩

theorem raw_one {vk claims proof : ByteArray}
    (key : decodeV7Key vk = some k) (cl : decodeClaims claims = some expected)
    (body : run bodyDecoder proof = some pb) (size : pb.batch.preamble.headers.size = 1) :
    verifyProtocolV7Bytes vk claims proof = true ↔
      canonical k.sys.fri pb = true ∧ ∃ h shard pins, Single k expected pb h shard pins := by
  rw [raw_iff]
  constructor
  · rintro ⟨k',c',b',hk,hc,hb,_,same,pow,yes⟩
    cases Option.some.inj (key.symm.trans hk)
    cases Option.some.inj (cl.symm.trans hc)
    cases Option.some.inj (body.symm.trans hb)
    exact ⟨pow,one_shard size same yes⟩
  · rintro ⟨pow,h,shard,pins,s⟩
    exact ⟨k,expected,pb,key,cl,body,by rw [size]; rfl,
      (single_claims s.headers).trans s.claims,pow,s.verified⟩

/-- A separate policy needed by Hop 3. Raw acceptance alone does not
supply the activation of every fixed trace. -/
theorem fixed_iff (sys : System Goldilocks Digest64)
    (hs : pb.batch.preamble.headers = #[h]) :
    Admissible.fixedActiveOk sys pb.batch.preamble = true ↔
      ∀ ci < sys.circuits.size, Admissible.hasFixed sys ci = true →
        h.active.getD ci false = true := by
  rw [Admissible.fixedActiveOk,hs,Array.all_eq_true_iff_forall_mem]
  constructor
  · intro all ci hi fixed
    have yes := List.all_eq_true.mp (all h (by simp)) ci (List.mem_range.mpr hi)
    simpa [fixed] using yes
  · intro active hdr member
    have same : hdr = h := by simpa using member
    subst hdr
    apply List.all_eq_true.mpr
    intro ci inside
    cases fixed : Admissible.hasFixed sys ci with
    | false => simp
    | true => simp [active ci (List.mem_range.mp inside) fixed]

theorem Single.fixed_iff (s : Single k expected pb h shard pins) :
    Admissible.fixedActiveOk k.sys pb.batch.preamble = true ↔
      ∀ ci < k.sys.circuits.size, Admissible.hasFixed k.sys ci = true →
        shard.active.getD ci false = true := by
  rw [V7Raw.fixed_iff k.sys s.headers,s.active]

end Ix.Cert.Akita.Binding.V7Raw
