import CryptixProofs.CertiAkita.WeightedEntryReaders
import CryptixProofs.CertiAkita.WeightedEntryTerminal

/-!
# Lawful propagation from the weighted round-one reader

A successful intermediate read mentions its root in a recorded query.
That gives the freshness condition for the authenticated word in the
next round. The additional references used by the weighted setup are
kept in the freshness condition throughout the chain.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Entry

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

attribute [local irreducible] dbAbsorbInfo dbInterOodVal dbExtractRoundWord dbPowInfo
  dbPreimageRes xofScanExt5

private theorem inter_stable {m : ℕ}
    {f : Table → Digest64 → Option (RoundEntryState (m+3))}
    (mem : ∀ D st e, f D st = some e → e.root ∈ dbMentionedDigests D)
    (stable : Steady f) (k : ℕ) (r : UInt64) :
    Steady (dbInterNextEntryGen Inter.ctx k f r) := by
  intro D x u st nc absent fresh neq
  unfold dbInterNextEntryGen
  split_ifs with l q
  · rw [dbAbsorbInfo_update_of_ne nc absent neq]
    cases h : dbAbsorbInfo D st with
    | none => rw [Option.bind_none,Option.bind_none]
    | some a =>
      rw [Option.bind_some,Option.bind_some]
      by_cases role : (a.1 == r+6) = true
      · rw [ite_eq_left role,ite_eq_left role]
        cases d : decodeDigest64 a.2.2.1 with
        | none => rw [Option.bind_none,Option.bind_none]
        | some pow =>
          have refs := dbAbsorbInfo_mem_mentioned h
          have same := oodVal_stable stable r D x u a.2.1 nc absent fresh (different fresh refs.1)
          rw [Option.bind_some,Option.bind_some,same]
          cases ho : dbInterOodVal f r D a.2.1 with
          | none => rw [Option.bind_none,Option.bind_none]
          | some v =>
            have root := (dbInterOodVal_roots_mem mem ho).1
            rw [Option.bind_some,Option.bind_some,
              dbPowInfo_update_of_ne nc absent (different fresh (refs.2.1 pow d)),
              dbExtractRoundWord_update_of_not_touched nc absent (fresh_old fresh) root]
      · rw [ite_eq_right role,ite_eq_right role]
  · rfl
  · rfl

variable (seed : Seed) (law : Lawful seed)
include law

theorem read_mem : ∀ (k : ℕ) D st (e : RoundEntryState (Inter.ctx.mAt k)),
    read seed k D st = some e → e.root ∈ dbMentionedDigests D
  | 0, _, _, _, h => by rw [read] at h; cases h
  | 1, D, st, e, h => law.mem D st e h
  | k+2, D, st, e, h => by
    rw [read] at h
    split at h
    · refine dbInterNextEntryGen_root_mem (ctx := Inter.ctx) (k := k+1)
        (mOut := Inter.ctx.mAt (k+2)) (fun d s t ht => ?_) h
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ht
      rw [castRoundEntry_root]
      exact read_mem (k+1) d s v hv
    · cases h

theorem atRound_mem (k : ℕ) (D : Table) (st : Digest64)
    (e : RoundEntryState (Inter.ctx.mAt (k+1)+3))
    (h : atRound seed k D st = some e) : e.root ∈ dbMentionedDigests D := by
  unfold atRound at h
  split at h
  · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [castRoundEntry_root]
    exact read_mem seed law k D st v hv
  · cases h

theorem read_stable : ∀ k : ℕ, Steady (read seed k)
  | 0 => by
    intro D x u st _ _ _ _
    rw [read,read]
  | 1 => law.stable
  | k+2 => by
    intro D x u st nc absent fresh neq
    rw [read,read]
    split
    · next hk =>
      let f := fun D' s' => (read seed (k+1) D' s').map
        (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk))
      have mem : ∀ D' s' e, f D' s' = some e → e.root ∈ dbMentionedDigests D' := by
        intro D' s' e he
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
        rw [castRoundEntry_root]
        exact read_mem seed law (k+1) D' s' v hv
      have stable : Steady f := by
        intro d z y s clean free untouched diff
        unfold f
        rw [read_stable (k+1) d z y s clean free untouched diff]
      exact inter_stable mem stable (k+1) _ D x u st nc absent fresh neq
    · rfl

theorem atRound_stable (k : ℕ) : Steady (atRound seed k) := by
  intro D x u st nc absent fresh neq
  unfold atRound
  rw [read_stable seed law k D x u st nc absent fresh neq]

theorem beforeTerminal_stable : Steady (beforeTerminal seed) :=
  sc3_stable (atRound_stable seed law 4) 26

theorem finalRes_mem {D : Table} {st : Digest64} {v : FinalResStateGen Inter.ctx}
    (h : finalRes seed D st = some v) : v.s3.s2.s1.entry.root ∈ dbMentionedDigests D := by
  unfold finalRes residual at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact dbInterSc3_root_mem (atRound_mem seed law 4) hs
  · cases h

theorem finalRes_stable : Steady (finalRes seed) :=
  residual_stable (beforeTerminal_stable seed law)

omit law in
theorem terminal_of_stable {reader : FinalReader} (stable : Steady reader) :
    Steady (Terminal.fromFinal reader) := by
  intro D x u st nc absent fresh neq
  unfold Terminal.fromFinal
  rw [dbAbsorbInfo_update_of_ne nc absent neq]
  cases h : dbAbsorbInfo D st with
  | none => rw [Option.bind_none,Option.bind_none]
  | some info =>
    rw [Option.bind_some,Option.bind_some,
      residual_stable stable D x u info.2.1 nc absent fresh
        (different fresh (dbAbsorbInfo_mem_mentioned h).1)]

theorem terminal_stable : Steady (terminal seed) :=
  terminal_of_stable (beforeTerminal_stable seed law)

end Cryptix.CertiAkita.BlindedHop.Weighted.Entry
