import CryptixProofs.CertiAkita.WeightedEntryFinal

/-!
# Intermediate readers under the weighted fresh-insertion condition

Each successful absorption identifies its predecessor state and either
one message digest or an OOD digest pair. The weighted reference set
contains all the ordinary WHIR references. These facts propagate the
seed's stability through the generic WHIR readers.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Entry

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

attribute [local irreducible] dbAbsorbInfo dbPreimageSc dbPreimageExt5 dbPreimageRes
  dbPowInfo dbExtractRoundWord xofWords xofScanExt5 xofScanTwoExt5

theorem different {u : WhirQromY} {D : Table} {s : Digest64}
    (fresh : u 0 ∉ touched D) (old : s ∈ dbMentionedDigests D) : u 0 ≠ s :=
  fun h => fresh_old fresh (mem_dbTouched_of_mentioned (h ▸ old))

/-- The payload associated with a single digest can depend on the
predecessor, the full answer and the database. The dependent check
only needs to hold at a successful predecessor read. -/
private theorem propagate {A B : Type} {f : Table → Digest64 → Option A}
    (stable : Steady f) (tag : UInt64) (body : Table → Digest64 → WhirQromY → A → Option B)
    (safe : ∀ D x u st d y a, ¬DbHasCollision whirObs D → D x = none → u 0 ∉ touched D →
      u 0 ≠ d → f D st = some a → body (Function.update D x (some u)) d y a = body D d y a) :
    Steady (fun D s => (dbAbsorbInfo D s).bind fun info =>
      if info.1 == tag then (decodeDigest64 info.2.2.1).bind fun d =>
        (f D info.2.1).bind fun a => body D d info.2.2.2 a
      else none) := by
  intro D x u st nc absent fresh neq
  dsimp only
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some a =>
    rw [Option.bind_some,Option.bind_some]
    by_cases ok : (a.1 == tag) = true
    · rw [ite_eq_left ok,ite_eq_left ok]
      cases d : decodeDigest64 a.2.2.1 with
      | none => rw [Option.bind_none,Option.bind_none]
      | some t =>
        have refs := dbAbsorbInfo_mem_mentioned h
        rw [Option.bind_some,Option.bind_some,stable D x u a.2.1 nc absent fresh (different fresh refs.1)]
        cases r : f D a.2.1 with
        | none => rw [Option.bind_none,Option.bind_none]
        | some v =>
          rw [Option.bind_some,Option.bind_some]
          exact safe D x u _ t _ v nc absent fresh (different fresh (refs.2.1 t d)) r
    · rw [ite_eq_right ok,ite_eq_right ok]

variable {m : ℕ} {f : Table → Digest64 → Option (RoundEntryState (m+3))}
  (stable : Steady f) (r : UInt64)

include stable

theorem sc1_stable : Steady (dbInterSc1 f r) := by
  intro D x u st nc absent fresh neq
  unfold dbInterSc1
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some a =>
    rw [Option.bind_some,Option.bind_some]
    by_cases good : (a.1 == r+1) = true
    · rw [ite_eq_left good,ite_eq_left good]
      cases d : decodeDigest64 a.2.2.1 with
      | none => rw [Option.bind_none,Option.bind_none]
      | some v =>
        have refs := dbAbsorbInfo_mem_mentioned h
        have same := stable D x u a.2.1 nc absent fresh (different fresh refs.1)
        rw [Option.bind_some,Option.bind_some,same]
        rw [dbPreimageSc_update_of_ne nc absent (different fresh (refs.2.1 v d))]
    · rw [ite_eq_right good,ite_eq_right good]

theorem sc2_stable : Steady (dbInterSc2 f r) := by
  intro D x u st nc absent fresh neq
  unfold dbInterSc2
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some a =>
    rw [Option.bind_some,Option.bind_some]
    by_cases good : (a.1 == r+2) = true
    · rw [ite_eq_left good,ite_eq_left good]
      cases d : decodeDigest64 a.2.2.1 with
      | none => rw [Option.bind_none,Option.bind_none]
      | some v =>
        have refs := dbAbsorbInfo_mem_mentioned h
        have same := sc1_stable stable r D x u a.2.1 nc absent fresh (different fresh refs.1)
        rw [Option.bind_some,Option.bind_some,same]
        rw [dbPreimageSc_update_of_ne nc absent (different fresh (refs.2.1 v d))]
    · rw [ite_eq_right good,ite_eq_right good]

theorem sc3_stable : Steady (dbInterSc3 f r) := by
  intro D x u st nc absent fresh neq
  unfold dbInterSc3
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some a =>
    rw [Option.bind_some,Option.bind_some]
    by_cases good : (a.1 == r+3) = true
    · rw [ite_eq_left good,ite_eq_left good]
      cases d : decodeDigest64 a.2.2.1 with
      | none => rw [Option.bind_none,Option.bind_none]
      | some v =>
        have refs := dbAbsorbInfo_mem_mentioned h
        have same := sc2_stable stable r D x u a.2.1 nc absent fresh (different fresh refs.1)
        rw [Option.bind_some,Option.bind_some,same]
        rw [dbPreimageSc_update_of_ne nc absent (different fresh (refs.2.1 v d))]
    · rw [ite_eq_right good,ite_eq_right good]

theorem oodPt_stable : Steady (dbInterOodPt f r) := by
  intro D x u st nc absent fresh neq
  unfold dbInterOodPt
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some a =>
    rw [Option.bind_some,Option.bind_some]
    have refs := dbAbsorbInfo_mem_mentioned h
    rw [sc3_stable stable r D x u a.2.1 nc absent fresh (different fresh refs.1)]

theorem oodVal_stable : Steady (dbInterOodVal f r) := by
  intro D x u st nc absent fresh neq
  unfold dbInterOodVal
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some a =>
    rw [Option.bind_some,Option.bind_some]
    by_cases ok : (a.1 == r + 5) = true
    · rw [ite_eq_left ok,ite_eq_left ok]
      cases d : decodeDigest64Pair a.2.2.1 with
      | none => rw [Option.bind_none,Option.bind_none]
      | some pair =>
        have refs := dbAbsorbInfo_mem_mentioned h
        have digs := refs.2.2 _ _ d
        rw [Option.bind_some,Option.bind_some,oodPt_stable stable r D x u a.2.1 nc absent fresh
          (different fresh refs.1)]
        simp only [dbPreimageExt5_update_of_ne nc absent (different fresh digs.1),
          dbPreimageExt5_update_of_ne nc absent (different fresh digs.2)]
    · rw [ite_eq_right ok,ite_eq_right ok]

omit stable in
theorem residual_stable {prior : FinalReader} (h : Steady prior) : Steady (residual prior) :=
  propagate h 30
    (fun D d _ v => (dbPreimageRes D 256 d).map fun coeffs => (⟨v,coeffs⟩ : FinalResStateGen Inter.ctx))
    (by
      intro D x u _ d _ _ nc absent _ ne _
      rw [dbPreimageRes_update_of_ne nc absent ne])

end Cryptix.CertiAkita.BlindedHop.Weighted.Entry
