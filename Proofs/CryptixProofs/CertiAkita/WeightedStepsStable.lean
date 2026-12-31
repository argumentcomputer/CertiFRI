import CryptixProofs.CertiAkita.WeightedSteps

/-!
# Stability of reconstructed step predicates

Each step reads a single prior-state digest and a single digest for its
two coefficients. A previous absorption links recursively to earlier
steps. None of those references can change on a fresh insertion whose
primary output avoids the database's touched set and the current key.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Steps

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

variable {D : Table} {x : WhirQromX} {u : WhirQromY}

private theorem refs (s : Digest64) (o : Option Digest64) (other : Option (Digest64 × Digest64)) :
    s ∈ keyRefAbsorbAux s o other ∧ ∀ d, o = some d → d ∈ keyRefAbsorbAux s o other := by
  cases o with
  | none => cases other <;> simp [keyRefAbsorbAux]
  | some d => simp [keyRefAbsorbAux]

private theorem key_prior {key : WhirQromX} {r : UInt64} {s : Digest64} {b : ByteArray}
    (decoded : absorbKeyInfoOfOpt (some key) = some (r,s,b)) :
    s ∈ keyRefDigests key ∧ ∀ d, decodeDigest64 b = some d → d ∈ keyRefDigests key := by
  cases key with
  | compress => cases decoded
  | hash dom bytes =>
    unfold absorbKeyInfoOfOpt at decoded
    by_cases isAbs : (dom == Blake2bDomain.whirAbsorb) = true
    · simp only [isAbs,ite_true] at decoded
      simp only [keyRefDigests, List.mem_toFinset,keyRefList,isAbs,ite_true,decoded,
        keyRefAbsorbOpt]
      exact refs s _ _
    · simp only [ite_eq_right isAbs] at decoded
      cases decoded

private theorem stored_not {d : Digest64} (fresh : u 0 ∉ touched D)
    (prior : d ∈ dbMentionedDigests D) : u 0 ≠ d :=
  fun eq => fresh_old fresh (mem_dbTouched_of_mentioned (eq ▸ prior))

private theorem no_step {A B : Type} (f g : A → Option B) :
    (none >>= f) = (none >>= g) := by
  exact (show (none >>= f) = none from rfl).trans (show none = (none >>= g) from rfl)

attribute [local irreducible] dbAbsorbInfo readSecond dbPreimageSc xofScanExt5
  decodeDigest64 decodeDigest64Pair

variable (scope : Scope) (nc : ¬DbHasCollision whirObs D) (absent : D x = none)
  (fresh : u 0 ∉ touched D)

include nc absent in
private theorem message_stable {b : ByteArray} (safe : ∀ d, decodeDigest64 b = some d → u 0 ≠ d) :
    message (Function.update D x (some u)) b = message D b := by
  unfold message
  cases dec : decodeDigest64 b with
  | none => rw [Option.bind_none,Option.bind_none]
  | some d =>
    rw [Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne nc absent (safe d dec)]

include nc absent fresh

theorem start_stable (st : Digest64) (safe : u 0 ≠ st) :
    readStart scope (Function.update D x (some u)) st = readStart scope D st := by
  unfold readStart
  rw [dbAbsorbInfo_update_of_ne nc absent safe]
  cases h : dbAbsorbInfo D st with
  | none => exact no_step ..
  | some a =>
    obtain ⟨r,s,b,y⟩ := a
    have prior := dbAbsorbInfo_mem_mentioned h
    have avoid : u 0 ∉ secondRefs s b := by
      simp only [secondRefs,List.mem_cons,not_or]
      refine ⟨stored_not fresh prior.1,?_⟩
      cases pair : decodeDigest64Pair b with
      | none => exact List.not_mem_nil
      | some p =>
        obtain ⟨a,b'⟩ := p
        have both := prior.2.2 a b' pair
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨stored_not fresh both.1,stored_not fresh both.2⟩
    rw [some_do,some_do]
    dsimp only
    simp only [second_stable scope nc absent fresh s b avoid]

attribute [local irreducible] message readStart

theorem aux_stable (j : ℕ) (s : Digest64) (b : ByteArray) (st : u 0 ≠ s)
    (safe : ∀ d, decodeDigest64 b = some d → u 0 ≠ d) :
    readAux scope (Function.update D x (some u)) j s b = readAux scope D j s b := by
  induction j generalizing s b with
  | zero =>
    simp only [readAux, start_stable scope nc absent fresh s st,
      message_stable nc absent safe]
  | succ j ih =>
    rw [readAux,readAux,dbAbsorbInfo_update_of_ne nc absent st]
    cases h : dbAbsorbInfo D s with
    | none => exact no_step ..
    | some a =>
      obtain ⟨r,v,d,y⟩ := a
      have prior := dbAbsorbInfo_mem_mentioned h
      have prev := ih v d (stored_not fresh prior.1) fun z hz =>
        stored_not fresh (prior.2.1 z hz)
      rw [some_do,some_do]
      dsimp only
      simp only [prev,message_stable nc absent safe]

theorem current_stable (k : WhirQromX) (safe : u 0 ∉ keyRefDigests k) :
    current scope (Function.update D x (some u)) k = current scope D k := by
  unfold current
  cases eq : decodeKey k with
  | none => rw [Option.bind_none, Option.bind_none]
  | some info =>
    unfold decodeKey at eq
    obtain ⟨⟨r,s,b⟩,key,eq⟩ := Option.bind_eq_some_iff.mp eq
    have prior := key_prior key
    dsimp only at eq
    split at eq
    · cases eq
      rw [Option.bind_some,Option.bind_some]
      exact aux_stable scope nc absent fresh _ s b
        (fun e => safe (e ▸ prior.1)) (fun d hd e => safe (e ▸ prior.2 d hd))
    · cases eq

omit nc absent fresh in
theorem stable_joint : Stable (joint scope) := by
  intro D x u clean free remote k y safe
  have safe' : u 0 ∉ keyRefDigests k := fun h => safe (Finset.mem_union_right _ h)
  unfold joint marked
  rw [stable_setup scope D x u clean free remote k y safe,
    current_stable scope clean free remote k safe']

end Cryptix.CertiAkita.BlindedHop.Weighted.Steps
