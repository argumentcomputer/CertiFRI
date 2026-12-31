import CryptixProofs.CertiAkita.WeightedLaterUpdate
import CryptixProofs.CertiAkita.WeightedEntryStable
import CryptixProofs.CertiAkita.WeightedQueryStable

/-!
# Stability of the weighted suffix marker

Each active absorb key references its previous state and message.
Work keys reference the previous state, which selects one round.
A lawful seed propagates the freshness assumptions through all four
readers, including the residual check against the last folded word.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Later

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

attribute [local irreducible] Entry.atRound Entry.finalRes dbInterSc1 dbInterSc2 dbInterOodVal
  Steps.message dbAbsorbInfo Inter.test₁ Inter.test₂ Inter.test₃
  Inter.queryAnswer Inter.terminalBad absorbKeyInfoOfOpt powKeyInfoOfOpt

private theorem msg_iff {A : Type} {read : Option A} {coeff : Option (EF × EF)}
    {f g : A → EF → EF → Fp5Model → Prop} {y : WhirQromY}
    (same : ∀ e a b, read = some e → f e a b = g e a b) :
    message read coeff f y ↔ message read coeff g y := by
  unfold message
  refine exists_congr fun e => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun h => ?_
  rw [same e a b h]

private theorem work_ref {key : WhirQromX} {st : Digest64}
    (h : branch key = .work st) : st ∈ keyRefDigests key := by
  obtain ⟨n,p⟩ := work_source h
  apply Query.work_key
  unfold branch at h
  unfold Query.branch
  cases read : absorbKeyInfoOfOpt (some key) with
  | some data =>
    obtain ⟨r,s,b⟩ := data
    rw [read] at h
    cases h
  | none => rw [p]; rfl

variable {seed : Entry.Seed} (law : Entry.Lawful seed)
  {D : Table} {x : WhirQromX} {u : WhirQromY}
  (nc : ¬DbHasCollision whirObs D) (absent : D x = none) (fresh : u 0 ∉ touched D)
include law nc absent fresh

theorem tag_stable (j k : ℕ) {st : Digest64} {b : ByteArray} (ne : u 0 ≠ st)
    (safe : ∀ d, decodeDigest64 b = some d → u 0 ≠ d) (y : WhirQromY) :
    tag seed k (Function.update D x (some u)) st b j y ↔ tag seed k D st b j y := by
  have msg := coefficients_eq nc absent safe
  have mem := Entry.atRound_mem seed law k
  have steady := Entry.atRound_stable seed law k
  unfold tag
  split
  · rw [sc₁,sc₁,steady D x u st nc absent fresh ne,msg]
    apply msg_iff
    intro e a c h
    exact test₁_eq (k := k) nc absent fresh (e := e) (mem D st e h) a c
  · rw [sc₂,sc₂,Entry.sc1_stable steady (base k) D x u st nc absent fresh ne,msg]
    apply msg_iff
    intro e a c h
    exact test₂_eq (k := k) (e := e) nc absent fresh (dbInterSc1_root_mem mem h) a c
  · rw [sc₃,sc₃,Entry.sc2_stable steady (base k) D x u st nc absent fresh ne,msg]
    apply msg_iff
    intro e a c h
    exact test₃_eq (k := k) (e := e) nc absent fresh (dbInterSc2_root_mem mem h) a c
  · exact ood_eq nc absent fresh safe y
  · exact Iff.rfl

theorem powInter_stable (k : ℕ) {st : Digest64} (ne : u 0 ≠ st) (y : WhirQromY) :
    powInter seed k (Function.update D x (some u)) st y ↔ powInter seed k D st y := by
  unfold powInter
  rw [Entry.oodVal_stable (Entry.atRound_stable seed law k) (base k) D x u st nc absent fresh ne]
  refine exists_congr fun h => exists_congr fun q => exists_congr fun s =>
    and_congr_right fun hs => ?_
  rw [inter_eq (s := s) nc absent fresh
    (dbInterOodVal_roots_mem (Entry.atRound_mem seed law k) hs) h q]

theorem powFinal_stable {st : Digest64} (ne : u 0 ≠ st) (y : WhirQromY) :
    powFinal seed (Function.update D x (some u)) st y ↔ powFinal seed D st y := by
  unfold powFinal
  rw [Entry.finalRes_stable seed law D x u st nc absent fresh ne]
  refine exists_congr fun v => and_congr_right fun h => ?_
  rw [final_eq (v := v) nc absent fresh (Entry.finalRes_mem seed law h)]

theorem work_stable {st : Digest64} (ne : u 0 ≠ st) (y : WhirQromY) :
    work seed (Function.update D x (some u)) st y ↔ work seed D st y := by
  unfold work
  rw [dbAbsorbInfo_update_of_ne nc absent ne]
  refine exists_congr fun r => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold powAt
  split
  · exact powFinal_stable law nc absent fresh ne y
  split
  · exact powInter_stable law nc absent fresh _ ne y
  · exact Iff.rfl

omit nc absent fresh in
theorem stable : Stable (mark seed) := by
  intro D x u nc absent fresh k y safe
  have free (d : Digest64) (h : d ∈ keyRefDigests k) : u 0 ≠ d :=
    fun e => safe (Finset.mem_union_right _ (e ▸ h))
  unfold mark
  cases branchEq : branch k with
  | disabled => exact Iff.rfl
  | absorb r s b =>
    have refs := Steps.key_prior (absorb_source branchEq)
    exact and_congr_right fun _ => and_congr_right fun _ =>
      tag_stable law nc absent fresh _ _ (free s refs.1) (fun d hd => free d (refs.2 d hd)) y
  | work s => exact work_stable law nc absent fresh (free s (work_ref branchEq)) y

end Cryptix.CertiAkita.BlindedHop.Weighted.Later
