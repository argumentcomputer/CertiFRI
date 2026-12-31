import CheckV7Envelope

/-!
# Route A with the deployed Ix policy

The caller selects a transparent policy before verification. The
manifest supplies the embedded and whole-key digests as well as the
authorized IxVM and aggregator identities. Here the exact 160-byte
aggregation claim remains an input of the raw verifier. The envelope
itself binds the 64-byte digest of its decoded and flattened words.
-/

namespace Ix.Cert.Akita.Binding.V7Envelope

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Cryptix.CertiAkita.OuterAir.Paired (Public.Statement)
open Ix.Cert.MultiStark.V7PureVerifier

variable {p : Policy} {r : Root} {pins : Pins} {st : Public.Statement}
    {claim : Digest64} {vk claims e : ByteArray}

theorem Authorized.claim_digest (ok : Authorized pins claim vk claims e) :
    v7ClaimDigest64OfBytes claims = .ok claim.toBytes := by
  obtain ⟨words,read,digest⟩ := ok.1.2.1
  rw [v7ClaimDigest64OfBytes,read]
  exact congrArg Except.ok (digest.symm.trans ok.2.2)

theorem Authorized.key (ok : Authorized pins claim vk claims e) :
    ∃ k, decodeV7Key vk = some k ∧ k.vkDigest64.toBytes = pins.embedded.toBytes ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      (parameters e).logBlowup = k.sys.fri.logBlowup ∧
      (parameters e).numQueries = k.sys.fri.numQueries ∧
      (parameters e).queryPowBits = k.sys.fri.queryPowBits ∧
      (parameters e).maxLogArity = k.sys.fri.maxLogArity ∧
      (parameters e).logFinalPolyLen = k.sys.fri.logFinalPolyLen ∧
      k.sys.fri.commitPowBits = 0 := by
  obtain ⟨k,read,digest,lb,queries,qpow,mla,lfp,cpow⟩ := ok.1.2.2
  refine ⟨k,read,digest.symm.trans ok.2.1,?_,lb,queries,qpow,mla,lfp,cpow⟩
  rw [meetsCdhz25FloorFri,←lb,←queries,←qpow,←mla,←lfp,cpow]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,floor,_⟩ := ok.1.1
  exact floor

/-- The header policy is a floor, including the 136-query special
case. The equality to the actual key parameters is separate. -/
theorem Header.profile (ok : Header e) :
    (parameters e).queryPowBits = 28 ∧
    (parameters e).logFinalPolyLen = 8 ∧
    ((parameters e).maxLogArity = 3 ∨ (parameters e).maxLogArity = 4) ∧
    ((parameters e).logBlowup = 3 ∧ 187 ≤ (parameters e).numQueries ∨
     (parameters e).logBlowup = 4 ∧ 142 ≤ (parameters e).numQueries ∨
     (parameters e).logBlowup = 4 ∧ (parameters e).maxLogArity = 3 ∧
       (parameters e).numQueries = 136) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,floor,_⟩ := ok
  simp only [V7.meetsCdhz25Floor,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at floor
  obtain ⟨⟨_,pow⟩,(lb3|lb4)|ep⟩ := floor
  · exact ⟨pow,lb3.1.2,lb3.1.1.2,.inl ⟨lb3.1.1.1,lb3.2⟩⟩
  · exact ⟨pow,lb4.1.2,lb4.1.1.2,.inr (.inl ⟨lb4.1.1.1,lb4.2⟩)⟩
  · exact ⟨pow,ep.1.2,.inl ep.1.1.2,.inr (.inr ⟨ep.1.1.1,ep.1.1.2,ep.2⟩)⟩

/-- All caller and manifest bindings for Route A, excluding only the
single raw-verifier invocation. No policy, key or digest is inferred
from the first four bytes of the envelope. -/
def Pinned (p : Policy) (r : Root) (pins : Pins) (st : Public.Statement)
    (vk claims e : ByteArray) : Prop :=
  p.route = .transparent r ∧
  p.allowed.size = 144 ∧ claims.size = 160 ∧ claims = p.claimsBytes ∧
  st.cm = p.cm ∧ KeyBinding r pins vk ∧ allowed? r pins = some p.allowed ∧
  Authorized pins st.claim vk claims e

theorem Pinned.identity (ok : Pinned p r pins st vk claims e) :
    Identity r pins p.allowed :=
  identity_of_allowed ok.2.2.2.2.2.2.1

theorem Pinned.authorized (ok : Pinned p r pins st vk claims e) :
    Authorized pins st.claim vk claims e :=
  ok.2.2.2.2.2.2.2

theorem Pinned.key_bytes (ok : Pinned p r pins st vk claims e) :
    vk.extract 6 70 = pins.embedded.toBytes ∧
    Cryptix.B2M16.root vk = pins.whole ∧
    e.extract 13 77 = vk.extract 6 70 ∧
    e.extract 77 141 = st.claim.toBytes := by
  obtain ⟨_,embedded,whole,_⟩ := (checkKey_iff ..).mp ok.2.2.2.2.2.1.2.1
  exact ⟨embedded,whole,ok.authorized.2.1.trans embedded.symm,ok.authorized.2.2⟩

attribute [local irreducible] checkTransparent verifyProtocolV7Bytes
  checkKey pins? allowed? statement? Policy.expects

theorem inner_iff (p : Policy) (r : Root) (route : p.route = .transparent r)
    (vk claims e : ByteArray) (pins : Pins) (st : Public.Statement) :
    inner? p vk claims e = some (pins,st) ↔
      Pinned p r pins st vk claims e ∧ verifyProtocolV7Bytes vk claims (body e) = true := by
  rw [Binding.inner_iff,route,Route.root,Route.check,transparent_iff]
  constructor
  · rintro ⟨expects,statement,manifest,allowed,key,envelope,raw⟩
    obtain ⟨size,len,same⟩ := (expects_iff ..).mp expects
    have cm := ((statement_iff ..).mp statement).2
    exact ⟨⟨route,size,len,same,cm,key_binding manifest key,allowed,envelope⟩,raw⟩
  · rintro ⟨⟨_,size,len,same,cm,key,allowed,envelope⟩,raw⟩
    exact ⟨(expects_iff ..).mpr ⟨size,len,same⟩,
      (statement_iff ..).mpr ⟨envelope.claim_digest,cm⟩,key.1,allowed,key.2.1,envelope,raw⟩

theorem verify_iff (p : Policy) (r : Root) (route : p.route = .transparent r)
    (vk claims e : ByteArray) :
    verifyInner p vk claims e = true ↔
      (∃ pins st, Pinned p r pins st vk claims e) ∧
        verifyProtocolV7Bytes vk claims (body e) = true := by
  rw [verifyInner,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨pins,st⟩,ok⟩
    obtain ⟨pinned,raw⟩ := (inner_iff p r route ..).mp ok
    exact ⟨⟨pins,st,pinned⟩,raw⟩
  · rintro ⟨⟨pins,st,pinned⟩,raw⟩
    exact ⟨(pins,st),(inner_iff p r route ..).mpr ⟨pinned,raw⟩⟩

theorem no_bypass (route : p.route = .transparent r)
    (bad : verifyProtocolV7Bytes vk claims (body e) = false) :
    verifyInner p vk claims e = false := by
  rw [← Bool.not_eq_true,verify_iff p r route,bad]
  simp

end Ix.Cert.Akita.Binding.V7Envelope
