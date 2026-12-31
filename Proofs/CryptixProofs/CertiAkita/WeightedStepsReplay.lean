import CryptixProofs.CertiAkita.WeightedSteps

/-!
# The actual recorded sum-check inputs select the three step tests

If a previous scan failed, its own key would already be marked. A
clean record therefore determines each subsequent input without any
assumption about the contents of the next answer.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Steps

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

variable {scope : Scope} {D : Table} {base : Start} {u : Updates}
  {c : TwoCursor} {t : V7Challenger}

theorem decode_key (j : Fin 3) (st d : Digest64) :
    decodeKey (absorb1Key (2 + (j.val+1).toUInt64) st d) = some (j,st,digest64Bytes d) := by
  have h : absorbKeyInfoOfOpt (some (absorb1Key (2 + (j.val+1).toUInt64) st d)) =
      some (2 + (j.val+1).toUInt64,st,digest64Bytes d) := by
    simp only [absorb1Key,absorbKeyInfoOfOpt,beq_self_eq_true,ite_true,
      BoundedBytes.toByteArray_ofByteArray,decodeAbsorbMsg_absorbMsg]
  rw [decodeKey,h,some_do]
  fin_cases j <;> rfl

theorem message_eq (nc : ¬ DbHasCollision whirObs D) {p q : EF} {y : WhirQromY}
    (h : D (scHashKey p q) = some y) : message D (digest64Bytes (y 0)) = some (p,q) := by
  rw [message,decodeDigest64_digest64Bytes,Option.bind_some,dbPreimageSc_of_noCol nc h]

private theorem successor_read (nc : ¬ DbHasCollision whirObs D)
    {s d : Digest64} {y : WhirQromY} {p q α : EF} {n i : ℕ}
    {prior next : StepTarget} {bytes : ByteArray}
    (lookup : D (absorb1Key (3+n).toUInt64 s d) = some y)
    (prev : readAux scope D n s (digest64Bytes d) = some (base,prior))
    (scan : xofScanExt5 (wordsOf y) 0 = some (i,α))
    (msg : message D bytes = some (p,q))
    (step : after α p q prior = some next) :
    readAux scope D (n+1) (y 0) bytes = some (base,next) := by
  unfold absorb1Key at lookup
  rw [readAux,dbAbsorbInfo_of_noCol nc lookup,some_do]
  dsimp only
  rw [ite_eq_right (by simp : ¬ ((3+n).toUInt64 != (3+n).toUInt64) = true),prev,some_do]
  dsimp only
  rw [scan,some_do]
  dsimp only
  rw [msg,some_do]
  dsimp only
  rw [step,some_do]
  rfl

def stepKey (u : Updates) (j : Fin 3) :=
  absorb1Key (2 + (j.val+1).toUInt64) (u.ch j.castSucc).state (u.msg j 0)

def Rebuilt (scope : Scope) (D : Table) (u : Updates) (b : Start) (j : Fin 3) :=
  readAux scope D j.val (u.ch j.castSucc).state (digest64Bytes (u.msg j 0)) =
    some (b, u.project b.weight b.claim j)

theorem Rebuilt.current_eq {j : Fin 3} (h : Rebuilt scope D u base j) :
    current scope D (stepKey u j) = some (base,u.project base.weight base.claim j) := by
  rw [current,stepKey,decode_key,Option.bind_some]
  exact h

attribute [local irreducible] dbAbsorbInfo xofScanExt5 Instance.candidates
  sampleChallengeExt5With runSumcheckRoundsWith chFlushWith XofStreamAligned

private theorem clean_block {j : Fin 3} (clean : ¬ Trouble (joint scope) D)
    (h : Rebuilt scope D u base j) (live : u.Read D j) :
    ¬(u.project base.weight base.claim j).bad
      (base.active.candidates base.rho.toModel base.gamma.toModel) (u.block j) := by
  obtain ⟨_,_,_,_,key,_⟩ := live
  intro bad
  exact clean (.inr ⟨stepKey u j,u.block j,key,.inr ⟨_,_,h.current_eq,bad⟩⟩)

private theorem next_scan {j : Fin 3} (clean : ¬ Trouble (joint scope) D)
    (h : Rebuilt scope D u base j) (live : u.Read D j) :
    ∃ n, xofScanExt5 (wordsOf (u.block j)) 0 = some (n,u.alpha j) := by
  have notBad := clean_block clean h live
  obtain ⟨_,_,_,_,_,hal,sample,_⟩ := live
  unfold StepTarget.bad Stage.bad at notBad
  cases scan : xofScanExt5 (wordsOf (u.block j)) 0 with
  | none => rw [scan] at notBad; exact False.elim (notBad trivial)
  | some out =>
    obtain ⟨n,x⟩ := out
    have eq := (sampleChallengeExt5With_eq_of_aligned_some hal scan sample).1
    exact ⟨n,by rw [eq]⟩

private theorem advance_meta (j : Fin 3)
    (hm : ChMeta (u.ch j.castSucc) (2 + j.val.toUInt64) (u.ch j.castSucc).state .empty)
    (live : u.Read D j) :
    ChMeta (u.ch j.succ) (2 + (j.val+1).toUInt64) (u.block j 0) .empty := by
  obtain ⟨_,_,_,msg,key,_,sample,_⟩ := live
  have before : ChMeta (u.before D j) (2 + j.val.toUInt64) (u.ch j.castSucc).state
      (digest64Bytes (u.msg j 0)) := by
    unfold Updates.before observeTaggedWith
    rw [whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) msg]
    exact observeDigest64_meta_empty hm _
  have plus : ∀ i : Fin 3, (2 : UInt64) + (i.val+1).toUInt64 = 2 + i.val.toUInt64 + 1 := by
    decide +kernel
  rw [plus] at key ⊢
  unfold absorb1Key at key
  exact sampleChallengeExt5With_meta (chFlushWith_meta_for (R := 5) before
    (by rw [digest64Bytes_size];decide) (absorbMsg_digest64_size_le _ _ _) key).1 sample

private theorem after_project (u : Updates) (base : Start) (j : Fin 2) :
    after (u.alpha j.castSucc) (u.c₀ j.succ) (u.c₂ j.succ)
      (u.project base.weight base.claim j.castSucc) = some (u.project base.weight base.claim j.succ) := by
  fin_cases j <;> rfl

private theorem next_rebuilt (j : Fin 2) (clean : ¬ Trouble (joint scope) D)
    (h : Rebuilt scope D u base j.castSucc)
    (hm : ChMeta (u.ch j.castSucc.castSucc) (2+j.val.toUInt64) (u.ch j.castSucc.castSucc).state .empty)
    (run : u.Replay D c t base.claim) :
    Rebuilt scope D u base j.succ ∧
    ChMeta (u.ch j.succ.castSucc) (2 + j.succ.val.toUInt64) (u.ch j.succ.castSucc).state .empty := by
  have prev := run.2.2.2.2.1 j.castSucc
  have state := advance_meta j.castSucc hm prev
  have same : (u.ch j.succ.castSucc).state = u.block j.castSucc 0 := state.2.2.2.1
  refine ⟨?_,by rw [same]; exact state⟩
  obtain ⟨_,_,_,msg,_⟩ := run.2.2.2.2.1 j.succ
  obtain ⟨_,scan⟩ := next_scan clean h prev
  obtain ⟨_,_,_,_,key,_⟩ := prev
  have plus : ∀ k : Fin 2, (2 : UInt64) + (k.castSucc.val+1).toUInt64 =
      (3 + k.castSucc.val).toUInt64 := by decide +kernel
  rw [plus] at key
  unfold Rebuilt
  rw [same]
  exact successor_read (no_collision clean) key h scan (message_eq (no_collision clean) msg)
    (after_project u base j)

theorem rebuild (clean : ¬ Trouble (joint scope) D)
    (start : readStart scope D t.state = some base) (hm : ChMeta t 2 t.state .empty)
    (run : u.Replay D c t base.claim) : ∀ j, Rebuilt scope D u base j := by
  have init : Rebuilt scope D u base 0 := by
    obtain ⟨_,_,_,msg,_⟩ := run.2.2.2.2.1 0
    unfold Rebuilt
    rw [Fin.castSucc_zero,run.2.1,Fin.val_zero,readAux,start,some_do,
      message_eq (no_collision clean) msg,some_do]
    rfl
  obtain ⟨one,meta₁⟩ := next_rebuilt 0 clean init
    (by rw [Fin.castSucc_zero,Fin.castSucc_zero,run.2.1]; exact hm) run
  have two := (next_rebuilt 1 clean one meta₁ run).1
  intro j
  fin_cases j
  · exact init
  · exact one
  · exact two

theorem no_update_hit (clean : ¬ Trouble (joint scope) D)
    (start : readStart scope D t.state = some base) (hm : ChMeta t 2 t.state .empty)
    (run : u.Replay D c t base.claim) :
    ¬ u.Hit base.weight base.claim base.active base.rho.toModel base.gamma.toModel D := by
  rintro ⟨j,msg,y,hmsg,hy,bad⟩
  obtain ⟨_,_,_,msg',y',_⟩ := run.2.2.2.2.1 j
  have eq := Option.some.inj (hmsg.symm.trans msg')
  subst msg
  have eq := Option.some.inj (hy.symm.trans y')
  subst y
  exact clean_block clean (rebuild clean start hm run j) (run.2.2.2.2.1 j) bad

end Cryptix.CertiAkita.BlindedHop.Weighted.Steps
