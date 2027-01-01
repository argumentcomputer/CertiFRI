import CryptixProofs.CertiAkita.WideChallenge
import CryptixProofs.CertiAkita.WideAirPrefix

/-!
# Three recorded addresses for the first wide AIR draws

In the WHIR block-oracle model a recorded absorb answer includes
its 24 digest expansion blocks. This accounts for the seed, initial
state and first absorbing flush. It does not price the later GKR
rounds or the separate Akita commitment computation.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideBalance

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Qrom
open BlindedHop.Weighted

attribute [local irreducible] AllQueriesInDb sampleChallengeExt5With

def db (D : Table) := whirOracleOfDbFor 5 D

def beginRecord (msg : ByteArray) (next : Digest64 → ByteArray) : WhirComp Digest64 :=
  (qHashDigest .whirTranscriptInit msg).bind fun seed => qHashDigest .whirAbsorb (next seed)

def headMsg (seed : Digest64) : ByteArray :=
  absorbMsg 0 V7Challenger.zeroDigest (pushDigest64 ByteArray.empty seed)

def initRecord (msg : ByteArray) := beginRecord msg headMsg

def rootRecord (root st : Digest64) : WhirComp Unit :=
  .queryBind (absorb1Key 1 st root) fun _ => .pure ()

def record (s : WideAir.Shape) (ctx : ByteArray) (root : Digest64) : WhirComp Unit :=
  (initRecord (s.params.encodeSeedHeader ++ ctx)).bind (rootRecord root)

theorem init_calls (msg : ByteArray) : (initRecord msg).QueryBound 2 :=
  (queryBound_qHashDigest _ _).bind fun _ => queryBound_qHashDigest _ _

theorem root_calls (root st : Digest64) : (rootRecord root st).QueryBound 1 := by
  intro _
  trivial

theorem calls (s : WideAir.Shape) (ctx : ByteArray) (root : Digest64) :
    (record s ctx root).QueryBound 3 :=
  (init_calls _).bind (root_calls root)

variable {s : WideAir.Shape} {ctx air : ByteArray} {root : Digest64}
  {D : Table} {H : Answers} {x : WideAir.Public}

def state (D : Table) (s : WideAir.Shape) (ctx : ByteArray) :=
  (initAirChallengerWith (db D) s.params ctx).state

theorem init_run {msg : ByteArray} {f : Digest64 → ByteArray}
    (all : AllQueriesInDb H D (beginRecord msg f)) :
    (beginRecord msg f).run H =
      (whirOracleOfDbFor 5 D).hashBytes .whirAbsorb
        (f ((whirOracleOfDbFor 5 D).hashBytes .whirTranscriptInit msg)) := by
  unfold beginRecord at all ⊢
  obtain ⟨first,next⟩ := allQueriesInDb_bind.mp all
  have one := qHashDigest_run_eq_for (R := 5) (by decide) first
  rw [one] at next
  rw [run_bind_whir,one]
  exact qHashDigest_run_eq_for (R := 5) (by decide) next

theorem state_eq (O : WhirHashOracle) (p : WhirParams) (bs : ByteArray) :
    (initAirChallengerWith O p bs).state =
      O.hashBytes .whirAbsorb (headMsg (O.hashBytes .whirTranscriptInit (p.encodeSeedHeader ++ bs))) :=
  rfl

theorem getState (all : AllQueriesInDb H D (initRecord (s.params.encodeSeedHeader ++ ctx))) :
    (initRecord (s.params.encodeSeedHeader ++ ctx)).run H = state D s ctx := by
  unfold initRecord at all ⊢
  unfold state db
  rw [state_eq]
  exact init_run all

theorem root_stored {st : Digest64} (all : AllQueriesInDb H D (rootRecord root st)) :
    ∃ y, D (absorb1Key 1 st root) = some y := by
  unfold rootRecord AllQueriesInDb at all
  exact ⟨_,all.1⟩

theorem stored (all : AllQueriesInDb H D (record s ctx root)) :
    ∃ y, D (absorb1Key 1 (state D s ctx) root) = some y := by
  unfold record at all
  obtain ⟨init,rest⟩ := allQueriesInDb_bind.mp all
  rw [getState init] at rest
  exact root_stored rest

theorem aligned {y : WhirQromY} (nc : ¬ DbHasCollision whirObs D)
    (key : D (absorb1Key 1 (state D s ctx) root) = some y) :
    XofStreamAligned (db D) (words y)
      (chFlushWith (db D) ((initAirChallengerWith (db D) s.params ctx).observeDigest64 root)) 0 := by
  have hm : ChMeta (initAirChallengerWith (db D) s.params ctx) 0 (state D s ctx) .empty :=
    chInitWith_meta _ _
  have prep := observeDigest64_meta_empty hm root
  exact (chFlushWith_aligned_abs_for (R := 5) nc prep
    (by rw [digest64Bytes_size]; decide) (by decide)
    (absorbMsg_digest64_size_le _ _ _) key).2

theorem good_draws {α β : GoldilocksExt5} {p : Policy}
    (receipt : WideAirPrefix.Receipt (db D) x ctx air s root α β)
    (all : AllQueriesInDb H D (record s ctx root))
    (ok : ¬ Trouble (mark p) D) :
    ¬ first (p.items root) α.toModel ∧ ¬ second (p.items root) α.toModel β.toModel := by
  obtain ⟨y,h⟩ := stored all
  obtain ⟨t,u,ra,rb⟩ := receipt.draws
  apply clean (aligned (fun clash => ok (.inl clash)) h) ra rb
  exact fun hit => ok (.inr ⟨_,_,h,_,_,rfl,hit⟩)

end Cryptix.CertiAkita.WideBalance
