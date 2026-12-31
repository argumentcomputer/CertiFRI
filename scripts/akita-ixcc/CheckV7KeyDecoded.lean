import CheckV7KeyFields

/-!
# Successful Ix v7 key decoding binds the batch parameters

Invert the shipped decoder on the original key. The consumed prefix
contains the version, extension degree, batching tag, embedded digest,
FRI parameters, pinning flag and circuit count. The remaining checks
bind the decoded system and validated circuit digest to that prefix.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.V7
open Ix.Cert.MultiStark.V7PureVerifier
open private digest64Dec keyCommit64Dec validateV7Circuit v7VkDigestPreimage trailer64Ok
  v7KeyCircuitToCircuit from Ix.Cert.MultiStark.V7PureVerifier

attribute [local irreducible] u16 digest64Dec many keyCommit64Dec validateV7Circuit
  v7VkDigestPreimage trailer64Ok v7KeyCircuitToCircuit Blake2bDomain.hashBytes

def CircuitSource (k : DecodedV7Key) : Prop :=
  ∃ (cs : Array KeyCircuit) (maxes : Array Nat),
    cs.mapM (validateV7Circuit k.sys.fri.logBlowup false) = some maxes ∧
    k.sys.circuits = cs.map v7KeyCircuitToCircuit ∧
    Blake2bDomain.v7VerifyingKey.hashBytes (v7VkDigestPreimage cs maxes) = k.vkDigest64

theorem decoded_source {vk : ByteArray} {k : DecodedV7Key}
    (read : decodeV7Key vk = some k) : Facts vk k ∧ CircuitSource k := by
  have auth := auth_eq read
  unfold decodeV7Key at read
  replace h := run_success read
  obtain ⟨v,t₀,hv,h⟩ := bind_eq_some_inv h
  obtain ⟨vok,h⟩ := ensure_success h
  obtain ⟨ext,t₁,hext,h⟩ := bind_eq_some_inv h
  obtain ⟨extok,h⟩ := ensure_success h
  obtain ⟨batch,t₂,hbatch,h⟩ := bind_eq_some_inv h
  obtain ⟨batchok,h⟩ := ensure_success h
  obtain ⟨dig,t₃,hdig,h⟩ := bind_eq_some_inv h
  obtain ⟨lb,t₄,hlb,h⟩ := bind_eq_some_inv h
  obtain ⟨cap,t₅,hcap,h⟩ := bind_eq_some_inv h
  obtain ⟨lf,t₆,hlf,h⟩ := bind_eq_some_inv h
  obtain ⟨arity,t₇,harity,h⟩ := bind_eq_some_inv h
  obtain ⟨nq,t₈,hnq,h⟩ := bind_eq_some_inv h
  obtain ⟨cp,t₉,hcp,h⟩ := bind_eq_some_inv h
  obtain ⟨qp,t₁₀,hqp,h⟩ := bind_eq_some_inv h
  obtain ⟨pin,t₁₁,hpin,h⟩ := bind_eq_some_inv h
  obtain ⟨gates,h⟩ := ensure_success h
  obtain ⟨n,tail,hn,h⟩ := bind_eq_some_inv h
  obtain ⟨nonempty,h⟩ := ensure_success h
  obtain ⟨cs,t₁₂,hcs,h⟩ := bind_eq_some_inv h
  obtain ⟨prep,t₁₃,hprep,h⟩ := bind_eq_some_inv h
  obtain ⟨idx,t₁₄,hidx,h⟩ := bind_eq_some_inv h
  dsimp only at h
  cases validated : cs.mapM (validateV7Circuit lb false) with
  | none =>
    rw [validated] at h
    exact (fail_ne_some h).elim
  | some maxes =>
    rw [validated] at h
    obtain ⟨trailer,finish⟩ := ensure_success h
    have output := (Prod.mk.inj (pure_eq_some_inv finish)).1
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at vok extok batchok gates nonempty trailer
    obtain ⟨⟨⟨⟨⟨⟨capok,pinok⟩,pos⟩,upper⟩,commit⟩,query⟩,floor⟩ := gates
    subst v ext batch cap pin
    have count := (many_reads keyCircuit_reads hcs).1
    have indices := (many_reads prepIndex_reads hidx).1
    have bytes : vk.data.toList = headerBytes ++ dig.toBytes.data.toList ++
        paramsBytes ⟨lb,lf,arity,nq,cp,qp⟩ n ++ tail := by
      rw [←u16_reads' hv,←u16_reads' hext,←u16_reads' hbatch,←digest_reads hdig,
        ←u16_reads' hlb,←u16_reads' hcap,←u16_reads' hlf,←u16_reads' harity,
        ←u16_reads' hnq,←u16_reads' hcp,←u16_reads' hqp,←u16_reads' hpin,←u16_reads' hn]
      simp only [headerBytes,paramsBytes,List.append_assoc]
    have f : vk.data.toList = headerBytes ++ k.vkDigest64.toBytes.data.toList ++
        paramsBytes k.sys.fri k.sys.circuits.size ++ tail := by
      rw [output]
      simpa only [Array.size_map,count] using bytes
    obtain ⟨size,header,embedded,params⟩ := raw f
    refine ⟨⟨size,header,embedded,params,?_,?_,?_,?_,?_,?_,?_,?_,?_,auth⟩,?_⟩
    · rw [output]
      simpa only [Array.size_map,count] using And.intro nonempty (u16_reads hn).1
    · rw [output]
      simp only [Array.size_map,count,indices]
    · rw [output]
      exact ⟨pos,upper⟩
    · rw [output]
      exact ⟨commit,query⟩
    · rw [output]
      exact (u16_reads hnq).1
    · rw [output]
    · rw [output]
      exact floor
    · rw [output,←floor_eq]
      exact floor
    · rw [output]
      rfl
    · rw [output]
      exact ⟨cs,maxes,validated,rfl,trailer.1⟩

theorem decoded {vk : ByteArray} {k : DecodedV7Key}
    (read : decodeV7Key vk = some k) : Facts vk k := (decoded_source read).1

end Ix.Cert.Akita.V7Key
