import CheckDeploymentLayout
import CheckV7Prefix
import CheckV7FixedDegree
import Cryptix.CertiAkita.V7System

/-!
# Fixed-key admission of a successful transparent v7 batch

Every successfully decoded key carries the structural checks and
a small enough circuit count. Before execution the remaining checks
are the public size limits and the fixed trace heights at the chosen
degree. On a successful singleton carrying the activity guard, those
heights are already checked by the verifier.

This implication applies to the production verifier while preserving
its actual bytes and the independently selected key. It supplies no
concrete deployed key preimage or accepted proof.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.V7Raw.Deployment

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.V7PureVerifier

/-- Only the public bounds that are encoded into field elements enter
the characteristic check. The two row budgets are handled by the profile. -/
def SizeOk (b : BatchBounds) : Prop :=
  max (max b.shards b.claims) (max b.messages b.len) < Goldilocks.order

variable {vk raw claims : ByteArray} {k : DecodedV7Key} {pb : Body}
  (key : decodeV7Key vk = some k)

include key

theorem range_iff (b : BatchBounds) :
    Admissible.boundsMax (Profile.capped k.sys) b < Goldilocks.order ↔ SizeOk b := by
  have n : (Profile.capped k.sys).circuits.size < Goldilocks.order :=
    Nat.lt_trans (V7Key.decoded key).count.2 (by decide)
  have d : (Profile.capped k.sys).maxLogDegree < Goldilocks.order := by
    change (Profile.schedule k.sys).maximum < Goldilocks.order
    cases Profile.schedule k.sys <;> decide
  simp only [Admissible.boundsMax,SizeOk]
  omega

theorem check_iff (b : BatchBounds) :
    FixedKey.check (Profile.capped k.sys) b = true ↔
      Admissible.heightOk (Profile.capped k.sys) = true ∧ SizeOk b := by
  obtain ⟨main,fixed,plain⟩ := V7Key.layout key
  rw [FixedKey.check_iff,range_iff key]
  constructor
  · exact fun h => ⟨(Admissible.admissible_spec h.1).2.1,h.2.2⟩
  · rintro ⟨height,size⟩
    refine ⟨?_,main,size⟩
    rw [System.admissible,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨fixed,height⟩,plain⟩

theorem core_iff (one : pb.batch.preamble.headers.size = 1) {claim : Digest64}
    (yes : Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core (Profile.capped k.sys)
      k.vkDigest64 claim pb = true) (b : BatchBounds) :
    FixedKey.check (Profile.capped k.sys) b = true ↔ SizeOk b := by
  obtain ⟨h,hs⟩ := Array.size_eq_one_iff.mp one
  exact (check_iff key b).trans (and_iff_right (Fixed.height key hs yes))

variable (body : Decoder.run bodyDecoder raw = some pb)
  (accepted : verifyProtocolV7Bytes vk claims raw = true) (b : BatchBounds)
include body accepted

theorem height (prefixOk : Prefix.check k.sys b raw = true) :
    Admissible.heightOk (Profile.capped k.sys) = true := by
  obtain ⟨guard,within⟩ := (prefix_iff key body accepted b).mp prefixOk
  obtain ⟨k',expected,pb',hk,_,hb,_,ordered,_,yes⟩ := (raw_iff ..).mp accepted
  cases Option.some.inj (key.symm.trans hk)
  cases Option.some.inj (body.symm.trans hb)
  have size := (one_iff body).mp (Bool.and_eq_true_iff.mp guard).1
  obtain ⟨h,shard,pins,s⟩ := one_shard size ordered yes
  have active := (s.mask body).mp (Bool.and_eq_true_iff.mp guard).2
  have limit := of_decide_eq_true (Bool.and_eq_true_iff.mp within).2
  exact s.heights active (s.degree_eq ▸ limit)

/-- On a successfully verified transparent proof the entire executable
policy is equivalent to its public size condition and the typed guards. -/
theorem admission_iff :
    (FixedKey.check (Profile.capped k.sys) b && Prefix.check k.sys b raw) = true ↔
      SizeOk b ∧ V7Guard.eligible k.sys raw = true ∧ Profile.within k.sys b pb = true := by
  rw [Bool.and_eq_true,check_iff key,← prefix_iff key body accepted]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨height key body accepted b h.2,h.1⟩,h.2⟩⟩

end Ix.Cert.Akita.Binding.V7Raw.Deployment
