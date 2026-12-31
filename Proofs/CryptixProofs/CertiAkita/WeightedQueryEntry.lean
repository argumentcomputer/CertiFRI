import CryptixProofs.CertiAkita.WeightedQueryRead
import CryptixProofs.CertiAkita.WeightedPeelRecover

/-!
# The weighted round-one entry reconstructed at absorption eight

The work state is checked against the pending digest's recorded preimage.
All sampled positions and the shift come from the same work answer.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
open scoped Classical

def entry (i : ShiftInput) (y : WhirQromY) (α : EF) : RoundEntryState 20 :=
  let q := indices y
  ⟨i.next.root,
    Peel.shiftedWeight i.next.third.weight i.next.x.toModel i.next.z.toModel q α.toModel,
    Peel.shiftedClaim i.next.third.word i.next.third.claim i.y.toModel i.t.toModel q α.toModel⟩

def seed (scope : Scope) (D : Table) (st : Digest64) : Option (RoundEntryState 20) := do
  let (r,prev,bytes,_) ← dbAbsorbInfo D st
  if r != 8 then failure
  let hash ← decodeDigest64 bytes
  let (_,parent,y) ← dbPowInfo D hash
  if prev != parent then failure
  let i ← readShift scope D prev
  let (_,α) ← xofScanExt5 (wordsOf y) 123
  return entry i y α

variable {scope : Scope} {D : Table} {c : TwoCursor} {t : V7Challenger} {v : EF}
  {root : Digest64} {γ ρ : EF}

attribute [local irreducible] readShift dbPowInfo xofScanExt5 dbAbsorbInfo

theorem seed_root (scope : Scope) (D : Table) (st : Digest64) (e : RoundEntryState 20)
    (run : seed scope D st = some e) : e.root ∈ dbMentionedDigests D := by
  unfold seed at run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  split at run
  · cases run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  split at run
  · cases run
  obtain ⟨i,read,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  exact shift_mentioned scope read

private theorem stopped {α β : Type} (f g : α → Option β) :
    (none >>= f) = (none >>= g) := rfl

theorem seed_stable (scope : Scope) (D : Table) (x : WhirQromX) (u : WhirQromY) (st : Digest64)
    (nc : ¬DbHasCollision whirObs D) (absent : D x = none) (fresh : u 0 ∉ touched D)
    (safe : u 0 ≠ st) : seed scope (Function.update D x (some u)) st = seed scope D st := by
  rw [seed,seed,dbAbsorbInfo_update_of_ne nc absent safe]
  apply Option.bind_congr
  rintro ⟨r,s,b,y⟩ lookup
  have prior := dbAbsorbInfo_mem_mentioned lookup
  have ne {d : Digest64} (h : d ∈ dbMentionedDigests D) : u 0 ≠ d :=
    fun e => fresh_old fresh (mem_dbTouched_of_mentioned (e ▸ h))
  dsimp only
  rw [shift_stable scope nc absent fresh s (ne prior.1)]
  by_cases other : (r != 8) = true
  · rw [ite_eq_left other,ite_eq_left other]
    exact stopped ..
  rw [ite_eq_right other,ite_eq_right other]
  apply Option.bind_congr
  intro hash h
  rw [dbPowInfo_update_of_ne nc absent (ne (prior.2.1 hash h))]

theorem seed_eq {i : ShiftInput} {st : Digest64} {y z : WhirQromY}
    {nonce : UInt64} {n : ℕ} {α : EF}
    (nc : ¬ DbHasCollision whirObs D)
    (absorb : D (absorb1Key 8 st (y 0)) = some z)
    (pow : D (powKey nonce st) = some y)
    (shift : readShift scope D st = some i)
    (scan : xofScanExt5 (wordsOf y) 123 = some (n,α)) :
    seed scope D (z 0) = some (entry i y α) := by
  unfold absorb1Key at absorb
  rw [seed,dbAbsorbInfo_of_noCol nc absorb,Steps.some_do]
  dsimp only
  rw [ite_eq_right (by decide),decodeDigest64_digest64Bytes,Steps.some_do,
    dbPowInfo_of_noCol nc pow,Steps.some_do]
  dsimp only
  rw [ite_eq_right (by simp),shift,Steps.some_do,scan,Steps.some_do]
  rfl

/-- Absorption eight identifies the same candidate, including its
scalar, even when positions repeat. No extra random sample is used. -/
theorem advance (rd : Round D c t v root γ ρ) (keys : Keys rd)
    (clean : ¬Trouble (joint scope) D) (a : Alignment rd keys)
    {e : Third} (read : readThird scope D rd.t1.state = some e) :
    let s := atShift rd e
    seed scope D (keys.yAbsPow 0) = some (entry s keys.yPow rd.shiftRand) ∧
    (¬∀ j, indices keys.yPow j ∈ s.exception D) ∧
    ¬s.test D (indices keys.yPow) rd.shiftRand.toModel := by
  intro s
  have nc : ¬DbHasCollision whirObs D := fun h => clean (.inl h)
  obtain ⟨notAll,n,α,scan,no⟩ :=
    Query.clean a.pow (query_clean rd keys clean a read)
  have same := a.shift n α scan
  subst α
  have sh := read_shift nc rd keys a read
  exact ⟨seed_eq nc keys.hAbsPowDb keys.hPowDb sh scan,notAll,no⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
