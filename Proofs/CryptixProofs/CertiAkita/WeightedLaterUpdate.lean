import CryptixProofs.CertiAkita.WeightedLaterClean
import CryptixProofs.CertiAkita.WeightedEntryReaders

/-!
# Stability of individual later-round targets at fixed histories

The incoming root fixes both the word and the Johnson list. The work
test also sees the next root, whose list determines its exceptional
leaf set and its shift discrepancy. Freshness is used at both roots.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Later

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

variable {D : Table} {x : WhirQromX} {u : WhirQromY}
  (nc : ¬DbHasCollision whirObs D) (absent : D x = none)
  (fresh : u 0 ∉ touched D) {k m : ℕ}

attribute [local irreducible] dbRoundJohnsonList dbExtractRoundWord
  dbAbsorbInfo dbPreimageSc decodeDigest64
  Inter.queryAnswer Inter.line Inter.answer

include nc absent in
theorem coefficients_eq {b : ByteArray}
    (safe : ∀ d, decodeDigest64 b = some d → u 0 ≠ d) :
    Steps.message (Function.update D x (some u)) b = Steps.message D b := by
  unfold Steps.message
  cases dec : decodeDigest64 b with
  | none => rw [Option.bind_none, Option.bind_none]
  | some d =>
    rw [Option.bind_some, Option.bind_some, dbPreimageSc_update_of_ne nc absent (safe d dec)]

include nc absent fresh

theorem word_eq {root : Digest64} (mem : root ∈ dbMentionedDigests D) :
    Inter.word k (Function.update D x (some u)) root = Inter.word k D root :=
  dbExtractRoundWord_update_of_ne_root nc absent (fresh_old fresh) (Entry.different fresh mem)

theorem list_eq {root : Digest64} (mem : root ∈ dbMentionedDigests D) :
    Inter.candidates k (Function.update D x (some u)) root = Inter.candidates k D root :=
  dbRoundJohnsonList_update_of_ne_root nc absent (fresh_old fresh) (Entry.different fresh mem)

theorem test₁_eq {e : RoundEntryState (m+3)} (mem : e.root ∈ dbMentionedDigests D)
    (a b : EF) :
    Inter.test₁ k (Function.update D x (some u)) e a b = Inter.test₁ k D e a b := by
  funext α
  rw [Inter.test₁,Inter.test₁,word_eq nc absent fresh mem,list_eq nc absent fresh mem]

theorem test₂_eq {e : InterSc1State m} (mem : e.entry.root ∈ dbMentionedDigests D)
    (a b : EF) :
    Inter.test₂ k (Function.update D x (some u)) e a b = Inter.test₂ k D e a b := by
  funext α
  simp only [Inter.test₂,word_eq nc absent fresh mem,list_eq nc absent fresh mem]

theorem test₃_eq {e : InterSc2State m} (mem : e.s1.entry.root ∈ dbMentionedDigests D)
    (a b : EF) :
    Inter.test₃ k (Function.update D x (some u)) e a b = Inter.test₃ k D e a b := by
  funext α
  simp only [Inter.test₃,word_eq nc absent fresh mem,list_eq nc absent fresh mem]

theorem ood_eq {b : ByteArray} (safe : ∀ d, decodeDigest64 b = some d → u 0 ≠ d)
    (y : WhirQromY) :
    ood k (Function.update D x (some u)) b y ↔ ood k D b y := by
  unfold ood
  refine and_congr_right fun _ => exists_congr fun d => and_congr_right fun hd => ?_
  rw [Inter.candidates,Inter.candidates,dbRoundJohnsonList_update_of_ne_root
    nc absent (fresh_old fresh) (safe d hd)]

theorem inter_eq {s : InterOodValState m}
    (mem : s.s4.s3.s2.s1.entry.root ∈ dbMentionedDigests D ∧
      s.s4.nextRoot ∈ dbMentionedDigests D)
    (h : Inter.leaves k < 64) (q : Inter.count k + 60 ≤ 192) :
    Inter.queryAnswer h q (Inter.badLeaves k (Function.update D x (some u)) s)
        (Inter.shift k (Function.update D x (some u)) s) =
      Inter.queryAnswer h q (Inter.badLeaves k D s) (Inter.shift k D s) := by
  have bad : Inter.badLeaves k (Function.update D x (some u)) s = Inter.badLeaves k D s := by
    rw [Inter.badLeaves,Inter.badLeaves,interBadQuerySetGen,interBadQuerySetGen,
      dbExtractRoundWord_update_of_not_touched nc absent (fresh_old fresh) mem.1,
      dbRoundJohnsonList_update_of_not_touched nc absent (fresh_old fresh) mem.2]
  have shift : Inter.shift k (Function.update D x (some u)) s = Inter.shift k D s := by
    funext qs
    simp only [Inter.shift,Inter.thirdWord,word_eq nc absent fresh mem.1,
      list_eq nc absent fresh mem.2]
  rw [bad,shift]

theorem final_eq {v : FinalResStateGen Inter.ctx} (mem : v.s3.s2.s1.entry.root ∈ dbMentionedDigests D) :
    Inter.terminalBad (Function.update D x (some u)) v.s3 v.residual =
    Inter.terminalBad D v.s3 v.residual := by
  funext y
  simp only [Inter.terminalBad,Inter.terminalLeaves,Inter.agreeOn,
    Inter.thirdWord,word_eq nc absent fresh mem]
  rfl

end Cryptix.CertiAkita.BlindedHop.Weighted.Later
