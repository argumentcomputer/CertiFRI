import CryptixProofs.CertiAkita.WeightedRecorder

/-!
# The five-digest observation buffer

The weighted verifier observes the root and four tagged hashes, including
an 800-byte vector of twenty field elements. Its first 320-byte pending
buffer requires a separate inverse. The ordinary WHIR parser expects a pair.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

abbrev Table := WhirQromX → Option WhirQromY
abbrev Answers := WhirQromX → WhirQromY

structure Pending where
  root : Digest64
  mask : Digest64
  coord : Digest64
  dots : Digest64
  value : Digest64

def Pending.bytes (p : Pending) :=
  digest64PairBytes p.root p.mask ++ digest64Bytes p.coord ++
    digest64Bytes p.dots ++ digest64Bytes p.value

theorem Pending.size (p : Pending) : p.bytes.size = 320 := by
  simp only [bytes,byteArray_size_append_eq,digest64PairBytes_size,digest64Bytes_size]

private theorem split {a b x y : ByteArray} (h : a ++ x = b ++ y) (sz : a.size = b.size) :
    a = b ∧ x = y := by
  have eq := ByteArray.append_inj_left h sz
  rw [eq,ByteArray.append_right_inj] at h
  exact ⟨eq,h⟩

theorem Pending.injective : Function.Injective Pending.bytes := by
  rintro ⟨r,m,c,d,v⟩ ⟨r',m',c',d',v'⟩ h
  simp only [bytes,ByteArray.append_assoc] at h
  obtain ⟨h1,h⟩ := split h (by rw [digest64PairBytes_size,digest64PairBytes_size])
  obtain ⟨h2,h⟩ := split h (by rw [digest64Bytes_size,digest64Bytes_size])
  obtain ⟨h3,h4⟩ := split h (by rw [digest64Bytes_size,digest64Bytes_size])
  have p : (r,m) = (r',m') := digest64PairBytes_injective h1
  cases p
  rw [digest64Bytes_injective h2,digest64Bytes_injective h3,digest64Bytes_injective h4]

open Classical in
def Pending.read (b : ByteArray) : Option Pending :=
  if h : ∃ p : Pending, p.bytes = b then some h.choose else none

theorem Pending.read_bytes (p : Pending) : Pending.read p.bytes = some p := by
  have h : ∃ x : Pending, x.bytes = p.bytes := ⟨p,rfl⟩
  rw [read,dite_eq_left h,injective h.choose_spec]

theorem Pending.absorb_size (p : Pending) (s : Digest64) : (absorbMsg 1 s p.bytes).size = 392 := by
  rw [absorbMsg_size,p.size]

theorem Pending.fits (p : Pending) (s : Digest64) :
    (absorbMsg 1 s p.bytes).size ≤ whirMaxHashBytes := by rw [p.absorb_size s]; decide

def Pending.key (p : Pending) (s : Digest64) : WhirQromX :=
  .hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg 1 s p.bytes) (p.fits s))

theorem dots_size (em : ExtraMaskOpening) (sz : em.rDots.size = 20) :
    (encodeExt5Arr em.rDots).size = 800 := by rw [encodeExt5Arr_size,sz]

def observed (H : WhirHashOracle) (ch : V7Challenger) (root : Digest64) (mask : EF)
    (em : ExtraMaskOpening) : V7Challenger :=
  let mt := observeTaggedWith H (ch.observeDigest64 root) .whirSumcheck
    (GoldilocksExt5.pushBytes .empty mask)
  let coord := observeTaggedWith H mt .whirSumcheck (GoldilocksExt5.pushBytes .empty em.msbCoord)
  let dots := observeTaggedWith H coord .whirSumcheck (encodeExt5Arr em.rDots)
  observeTaggedWith H dots .whirSumcheck (GoldilocksExt5.pushBytes .empty em.maskEval)

def Tags (D : Table) (p : Pending) (root : Digest64) (mask : EF) (em : ExtraMaskOpening) : Prop :=
  ∃ (sz : em.rDots.size = 20) (y₁ y₂ y₃ y₄ : WhirQromY),
    D (ext5HashKey .whirSumcheck mask) = some y₁ ∧
    D (ext5HashKey .whirSumcheck em.msbCoord) = some y₂ ∧
    D (resHashKey em.rDots (sz ▸ (by decide : 20 ≤ 512))) = some y₃ ∧
    D (ext5HashKey .whirSumcheck em.maskEval) = some y₄ ∧
    p = ⟨root,y₁ 0,y₂ 0,y₃ 0,y₄ 0⟩

private theorem add_digest {ch : V7Challenger} {r : UInt64} {s : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r s pend) (d : Digest64) :
    ChMeta (ch.observeDigest64 d) r s (pend ++ digest64Bytes d) := by
  refine ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,?_⟩
  change ch.pending ++ digest64Bytes d = _
  rw [hm.2.2.2.2]

theorem observations {H : Answers} {D : Table} {ch : V7Challenger}
    {root : Digest64} {mask : EF} {em : ExtraMaskOpening} (sz : em.rDots.size = 20)
    (hm : ChMeta ch 0 ch.state .empty) (all : AllQueriesInDb H D (qWeightedObserve ch root mask em)) :
    let t := observed (whirOracleOfDbFor 5 D) ch root mask em
    (qWeightedObserve ch root mask em).run H = t ∧
      ∃ p : Pending, Tags D p root mask em ∧ ChMeta t 0 ch.state p.bytes := by
  have fits : em.rDots.size ≤ 512 := by omega
  unfold qWeightedObserve at all ⊢
  obtain ⟨a,b⟩ := allQueriesInDb_bind.mp all
  obtain ⟨k₁,r₁,h₁⟩ := qObserveTagged_allInDb_for (R := 5) (by decide) (ext5Bytes_size_le _) a
  rw [r₁] at b
  obtain ⟨a,b⟩ := allQueriesInDb_bind.mp b
  obtain ⟨k₂,r₂,h₂⟩ := qObserveTagged_allInDb_for (R := 5) (by decide) (ext5Bytes_size_le _) a
  rw [r₂] at b
  obtain ⟨a,b⟩ := allQueriesInDb_bind.mp b
  obtain ⟨k₃,r₃,h₃⟩ := qObserveTagged_allInDb_for (R := 5) (by decide) (resArrBytes_size_le fits) a
  rw [r₃] at b
  obtain ⟨k₄,r₄,h₄⟩ := qObserveTagged_allInDb_for (R := 5) (by decide) (ext5Bytes_size_le _) b
  refine ⟨?_,_,⟨sz,_,_,_,_,k₁,k₂,k₃,k₄,rfl⟩,?_⟩
  · rw [run_bind_whir,r₁,run_bind_whir,r₂,run_bind_whir,r₃,r₄]
    rfl
  · unfold observed observeTaggedWith
    rw [h₁,h₂,h₃,h₄]
    exact add_digest (add_digest (add_digest
      (observeDigest64_meta_one (observeDigest64_meta_empty hm root) _) _) _) _

end Cryptix.CertiAkita.BlindedHop.Weighted
