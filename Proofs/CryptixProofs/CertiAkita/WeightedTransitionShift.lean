import CryptixProofs.CertiAkita.WeightedTransitionWork

/-!
# One shifted entry in the weighted M22 execution

Transport the actual OOD and folded query claims to the next entry.
The two components of an authenticated query play distinct roles.
Its point enters the shifted weight, and its value enters the claim.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {k m off : ℕ} {c : TwoCursor} {t : V7Challenger}
  {v γ ρ : EF} {root : Digest64}

variable (rd : Round D k c t v root γ ρ off) (keys : Keys rd)

def oodState (e : RoundEntryState (m+3)) : InterOodValState m :=
  ⟨⟨(mid rd keys).out e,rd.nextRoot,(rd.nextOod[0]!).1,(rd.nextOod[1]!).1⟩,
    (rd.nextOod[0]!).2,(rd.nextOod[1]!).2⟩

def next (w : Query.Weight (m+3)) : RoundEntryState m :=
  ⟨rd.nextRoot,Query.shiftRound rd w,rd.claimOut.toModel⟩

section
attribute [local irreducible] Inter.thirdWord Inter.point whirWeightShift

theorem shifted (e : RoundEntryState (m+3)) (hr : e.root = root) (hv : e.claim = v.toModel)
    (nc : ¬DbHasCollision whirObs D) (lo : 1 ≤ k) (hi : k < 5)
    {q : Inter.Queries k} (draws : Draws rd.queries q) :
    Inter.out D (oodState rd keys e) q rd.shiftRand.toModel = next rd e.wt := by
  have align := folded rd keys e hr nc lo hi draws
  have pts : (fun j : Fin (Inter.count k) => (rd.foldedQueries[j.val]!).1.toModel) =
      Inter.point k ∘ q := funext fun j => (align j).1
  have size : rd.nextOod.size = 2 := (readOodSamplesWith_extract rd.hoods).choose
  have len := rd.hfqSz.trans draws.1
  unfold Inter.out oodState next Query.shiftRound
  dsimp only
  rw [pts,Path.weight,Path.claim _ hv,rd.hclOut,ood_sum rd.shiftRand rd.nextOod size,←add_assoc]
  congr 1
  rw [add_right_inj]
  rw [← Equiv.sum_comp (finCongr len.symm)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply,← (align j).2]
  simp only [size,finCongr_apply,Fin.val_cast,getElem!_pos rd.foldedQueries j.val
    (j.isLt.trans_eq len.symm)]

end

attribute [local irreducible] dbInterNextEntryGen dbInterOodVal dbExtractRoundWord whirWeightShift
theorem next_read {seed : Entry.Seed} (nc : ¬DbHasCollision whirObs D)
    (lo : 1 ≤ k) (hi : k < 5) {s : InterOodValState (Inter.ctx.mAt (k+1))}
    (prev : dbInterOodVal (Entry.atRound seed k) (Later.base k) D (keys.yFl 0) = some s)
    {n : ℕ} (scan : xofScanExt5 (wordsOf keys.yPow) (Inter.count k) = some (n,rd.shiftRand)) :
    Entry.read seed (k+1) D rd.t6.state =
      some (Inter.out D s (positions lo hi keys.yPow) rd.shiftRand.toModel) := by
  have cap := Inter.constants lo hi
  rw [Entry.read_succ seed lo hi,keys.hMetaOut.2.2.2.1]
  exact dbInterNextEntryGen_eq (ctx := Inter.ctx) (k := k) cap.2.2.1 cap.2.1
    (dbAbsorbInfo_of_noCol nc keys.hAbsPowDb) prev (dbPowInfo_of_noCol nc keys.hPowDb) scan

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
