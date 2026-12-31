import CryptixProofs.CertiAkita.WeightedQueryStable
import CryptixProofs.CertiAkita.WeightedQueryAlign

/-!
# The work key selects the executed first-round shift

Reconstruct the fold history and both outside-domain pairs from the
recorded keys. In particular the shift test uses the third sum-check
claim and the weighted table determined by the same three answers.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

variable {D : Table} {scope : Scope} {b : Steps.Start} {c : TwoCursor}
  {t : V7Challenger} {u : Updates} {root : Digest64} {γ ρ : EF} {v : EF}

theorem next_branch (state root : Digest64) : branch (absorb1Key 6 state root) = .ood root := by
  simp only [branch,absorbKeyInfoOfOpt,absorb1Key,beq_self_eq_true,ite_true,
    BoundedBytes.toByteArray_ofByteArray,decodeAbsorbMsg_absorbMsg,
    decodeDigest64_digest64Bytes,Option.elim_some]

theorem work_branch (n : UInt64) (state : Digest64) :
    branch (powKey n state) = .work state := by
  simp only [branch,absorbKeyInfoOfOpt,powKeyInfoOfOpt,powKey,
    show (Blake2bDomain.whirPow == .whirAbsorb) = false by decide,
    Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
    BoundedBytes.toByteArray_ofByteArray,decodePowMsg_powMsg,Option.elim_some]

attribute [local irreducible] dbAbsorbInfo xofScanTwoExt5 readOodSamplesWith
  sampleChallengeExt5With FoldMarker.history Steps.readAux

def third (b : Steps.Start) (u : Updates) : Third :=
  ⟨Peel.folded b.active b.rho.toModel b.gamma.toModel u,
    (u.afterThree b.weight).weight,(u.value 3).toModel⟩

theorem final_step (run : u.Replay D c t b.claim) :
    finish b (u.project b.weight b.claim 2) (u.alpha 0) (u.alpha 1) (u.alpha 2) =
      third b u := by
  have next (j : Fin 3) :
      u.value j.succ = Updates.advance (u.value j.castSucc) (u.c₀ j) (u.c₂ j) (u.alpha j) := by
    obtain ⟨_,_,_,_,_,_,_,e⟩ := run.2.2.2.2.1 j
    exact e
  have e₀ : u.value 1 = Updates.advance b.claim (u.c₀ 0) (u.c₂ 0) (u.alpha 0) := by
    rw [← run.2.2.1]; exact next 0
  have e₁ : u.value 2 = Updates.advance (u.value 1) (u.c₀ 1) (u.c₂ 1) (u.alpha 1) := next 1
  have e₂ : u.value 3 = Updates.advance (u.value 2) (u.c₀ 2) (u.c₂ 2) (u.alpha 2) := next 2
  rw [third,e₂,e₁,e₀]
  rfl

theorem read_third (earlier : ¬Trouble (Steps.joint scope) D)
    (start : Steps.readStart scope D t.state = some b)
    (init : ChMeta t 2 t.state .empty) (run : u.Replay D c t b.claim) :
    readThird scope D (u.ch 3).state = some (third b u) := by
  have live := run.2.2.2.2.1 2
  have meta₂ := (FoldMarker.observed earlier start init run 2).2
  have state : (u.ch 3).state = u.block 2 0 := (Steps.advance_meta 2 meta₂ live).2.2.2.1
  obtain ⟨_,_,_,_,key,_⟩ := live
  have ht := Steps.rebuild earlier start init run 2
  have history := FoldMarker.history₃ earlier start init run
  rw [state] at history
  unfold absorb1Key at key
  rw [state,readThird,dbAbsorbInfo_of_noCol (Steps.no_collision earlier) key, Steps.some_do]
  dsimp only
  rw [ite_eq_right (by decide),show Steps.readAux scope D 2 (u.ch (2 : Fin 3).castSucc).state
    (digest64Bytes (u.msg 2 0)) = some (b,u.project b.weight b.claim 2) from ht, Steps.some_do]
  dsimp only
  rw [history,Steps.some_do]
  exact congrArg some (final_step run)

theorem aligned (rd : Round D c t v root γ ρ) (keys : Keys rd)
    (clean : ¬Trouble (joint scope) D)
    (hm : ChMeta rd.t1 5 rd.t1.state .empty) : Alignment rd keys := by
  refine align (fun h => clean (.inl h)) rd keys hm ?_
  intro hit
  refine clean (.inr ⟨_,_,keys.hRootDb,?_⟩)
  change joint scope D (absorb1Key 6 rd.t1.state rd.nextRoot) keys.yRoot
  rw [joint,next_branch]
  exact hit

def atRoot (rd : Round D c t v root γ ρ) (e : Third) : NextRoot :=
  ⟨e,rd.nextRoot,(rd.nextOod[0]!).1,(rd.nextOod[1]!).1⟩

def atShift (rd : Round D c t v root γ ρ) (e : Third) : ShiftInput :=
  ⟨atRoot rd e,(rd.nextOod[0]!).2,(rd.nextOod[1]!).2⟩

theorem read_root (nc : ¬DbHasCollision whirObs D) (rd : Round D c t v root γ ρ)
    (keys : Keys rd) (a : Alignment rd keys) {e : Third}
    (read : readThird scope D rd.t1.state = some e) :
    readRoot scope D (keys.yRoot 0) = some (atRoot rd e) := by
  have key := keys.hRootDb
  unfold absorb1Key at key
  obtain ⟨n,scan⟩ := a.scan
  rw [readRoot,dbAbsorbInfo_of_noCol nc key,Steps.some_do]
  dsimp only
  rw [ite_eq_right (by decide),decodeDigest64_digest64Bytes,Steps.some_do,read,
    Steps.some_do,scan,Steps.some_do]
  rfl

theorem read_shift (nc : ¬DbHasCollision whirObs D) (rd : Round D c t v root γ ρ)
    (keys : Keys rd) (a : Alignment rd keys) {e : Third}
    (read : readThird scope D rd.t1.state = some e) :
    readShift scope D (keys.yFl 0) = some (atShift rd e) := by
  have key := keys.hFlDb
  unfold absorb2Key at key
  rw [readShift,dbAbsorbInfo_of_noCol nc key,Option.bind_some]
  dsimp only
  rw [ite_eq_left (by decide),read_root nc rd keys a read,values,decodeDigest64Pair_eq,
    Steps.some_do]
  dsimp only
  rw [dbPreimageExt5_of_noCol nc keys.hOod0Db,Steps.some_do,
    dbPreimageExt5_of_noCol nc keys.hOod1Db,Steps.some_do]
  rfl

theorem query_clean (rd : Round D c t v root γ ρ) (keys : Keys rd)
    (clean : ¬Trouble (joint scope) D) (a : Alignment rd keys) {e : Third}
    (read : readThird scope D rd.t1.state = some e) :
    ¬(atShift rd e).mark D keys.yPow := by
  intro hit
  have h := read_shift (fun h => clean (.inl h)) rd keys a read
  refine clean (.inr ⟨_,_,keys.hPowDb,?_⟩)
  rw [joint,work_branch]
  exact ⟨_,h,hit⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
