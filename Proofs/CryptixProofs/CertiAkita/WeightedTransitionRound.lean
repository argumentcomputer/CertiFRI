import CryptixProofs.CertiAkita.WeightedTransitionShift

/-!
# From a weighted input to the next intermediate M22 entry

Read the root and the two OOD samples, then use the work stream
both for recovery of the next entry and for its shift test. The
result includes the exact weight for the execution's glued claims.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {k m off : ℕ} {c : TwoCursor} {t : V7Challenger}
  {v γ ρ : EF} {root : Digest64}

variable (rd : Round D k c t v root γ ρ off) (keys : Keys rd) {seed : Entry.Seed}

private theorem schedule (lo : 1 ≤ k) (hi : k+1 < 5) :
    isWhirAbsSqzRoundFor 5 (Later.base k+4) = true ∧
    isWhirPowRoundFor 5 (Later.base k+5+1) = true ∧
    Later.base k+4+1 = Later.base k+5 ∧ Later.base k+5+1 = Later.base k+6 ∧
    Later.base k+6 = Later.base (k+1) := by
  have : k < 4 := by omega
  interval_cases k <;> decide +kernel

attribute [local irreducible] dbInterOodVal dbInterOodPt dbInterSc3
  dbPreimageExt5 Inter.candidates Inter.badLeaves Inter.shift Inter.positions

theorem ood {e : RoundEntryState (Inter.ctx.mAt (k+1)+3)}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Later.Hit seed D) (lo : 1 ≤ k) (hi : k+1 < 5)
    (hm : ChMeta rd.t1 (Later.base k+3) rd.t1.state .empty)
    (db : dbInterSc3 (Entry.atRound seed k) (Later.base k) D rd.t1.state =
      some ((mid rd keys).out e)) :
    dbInterOodVal (Entry.atRound seed k) (Later.base k) D (keys.yFl 0) =
      some (oodState rd keys e) ∧
    ¬Peel.oodBad (Inter.candidates (k+1) D rd.nextRoot) (rd.nextOod[0]!).1.toModel ∧
    ChMeta rd.t3 (Later.base k+4) (keys.yRoot 0)
      (digest64PairBytes (keys.yOod0 0) (keys.yOod1 0)) := by
  have prev := Later.no_ood clean lo hi keys.hRootDb
  obtain ⟨_,correct,pending⟩ := root_stream nc rd keys hm (schedule lo hi).1
  obtain ⟨_,_,_,_,_,_,scan,_,_⟩ := xofHit2_not_elim prev
  obtain ⟨rfl,rfl⟩ := correct _ _ _ scan
  have pts := dbInterOodPt_eq (dbAbsorbInfo_of_noCol nc keys.hRootDb) db scan
  exact ⟨dbInterOodVal_eq (dbAbsorbInfo_of_noCol nc keys.hFlDb) pts
    (dbPreimageExt5_of_noCol nc keys.hOod0Db) (dbPreimageExt5_of_noCol nc keys.hOod1Db),
    Peel.ood_clean _ scan prev,pending⟩

theorem shift {s : InterOodValState (Inter.ctx.mAt (k+1))}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Later.Hit seed D) (lo : 1 ≤ k) (hi : k+1 < 5)
    (db : dbInterOodVal (Entry.atRound seed k) (Later.base k) D (keys.yFl 0) = some s)
    (unique : ¬Peel.oodBad (Inter.candidates (k+1) D s.s4.nextRoot) s.s4.oodPt0.toModel)
    (pending : ChMeta rd.t3 (Later.base k+4) (keys.yRoot 0)
      (digest64PairBytes (keys.yOod0 0) (keys.yOod1 0))) :
    ∃ q : Inter.Queries k, Draws rd.queries q ∧ Inter.CleanShift D s q rd.shiftRand.toModel ∧
      Entry.read seed (k+1) D rd.t6.state = some (Inter.out D s q rd.shiftRand.toModel) := by
  have bound : k < 5 := by omega
  obtain ⟨_,role,a,b,_⟩ := schedule lo hi
  have key : D (absorb2Key (Later.base k+4+1) (keys.yRoot 0) (keys.yOod0 0)
      (keys.yOod1 0)) = some keys.yFl := by rw [a]; exact keys.hFlDb
  obtain ⟨flushed,_,_,_⟩ := chFlushWith_meta_for (R := 5) pending
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le _ _ _ _) key
  rw [a] at flushed
  obtain ⟨pow,draws,aligned⟩ := work (nonce := keys.nonce) nc lo bound role flushed
    keys.hPowDb (by rw [b];exact keys.hAbsPowDb) keys.hPowExt.2 rd.hqs
  have cap := Inter.constants lo bound
  have good := Later.no_pow clean lo hi cap.2.2.1 cap.2.1 db keys.hPowDb
  obtain ⟨n,x,scan,avoid⟩ := xofHitAt_not_elim (fun hit => good (Or.inr hit))
  have eq := (sampleChallengeExt5With_eq_of_aligned_some aligned scan rd.hshift).1
  subst x
  exact ⟨_,draws,⟨unique,fun all => good (.inl ⟨pow,all⟩),avoid⟩,next_read rd keys nc lo bound db scan⟩

theorem step {w : Query.Weight (Inter.ctx.mAt (k+1)+3)}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Later.Hit seed D) (lo : 1 ≤ k) (hi : k+1 < 5)
    (hm : ChMeta t (Later.base k) t.state .empty)
    (entry : Entry.atRound seed k D t.state = some ⟨root,w,v.toModel⟩) :
    let s := oodState rd keys ⟨root,w,v.toModel⟩
    Inter.Link k D s (next rd w) ∧
    Entry.read seed (k+1) D rd.t6.state = some (next rd w) ∧
    ChMeta rd.t6 (Later.base (k+1)) rd.t6.state .empty := by
  intro s
  have h : k < 5 := by omega
  obtain ⟨db,good,after⟩ := (mid rd keys).triple nc clean lo h hm entry
  obtain ⟨prev,unique,pending⟩ := ood rd keys nc clean lo hi after db
  obtain ⟨q,draws,avoid,read⟩ := shift rd keys nc clean lo hi prev unique pending
  have eq := shifted rd keys ⟨root,w,v.toModel⟩ rfl rfl nc lo h draws
  rw [eq] at read
  refine ⟨⟨good,q,_,avoid,eq⟩,read,?_⟩
  rw [keys.hMetaOut.2.2.2.1,← (schedule lo hi).2.2.2.2]
  exact keys.hMetaOut

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
