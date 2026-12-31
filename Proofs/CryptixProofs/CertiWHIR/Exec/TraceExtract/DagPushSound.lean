/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/DagPushSound.lean
  ------------------------------------------------------------------
  Complete Machine-Checked Soundness Theorem for the 1-Pass PCC `OP_CH_DAG_PUSH` Safety Verifier:
  `checkDagPushSafe pt memSize cert = true` unconditionally proves that EVERY concrete execution
  of `pt` starting from `FsmSnap.init`:
  1. Executes every `opChDagPush` strictly inside `[16, 349)` (`16 ≤ (p0 + j).toNat < 349`), and
  2. Never pushes the same DAG register index twice (`t1 = t2`).

  Combined with `DagPushCerts.lean` (`decide +kernel` certificates for all 9 production configs),
  this eliminates the `¬ WhirVerDagPushOk W dag` disjunct completely across all Hop 4 / 4a / 4b
  soundness theorems!
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushSoundBase

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.WhirVerTables
open Cryptix.CertiWHIR.Hop4Air

/-! ## 1. Goldilocks & Bitmask Helpers -/

private theorem gl_ofNat_toNat_eq {n : ℕ} (hn : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat = n :=
  gl_toNat_ofNat_of_lt hn

private theorem gl_add_one_toNat {x : Goldilocks} (hx : x.toNat ≤ maxBound) :
    (x.add Goldilocks.one).toNat = x.toNat + 1 := by
  rw [gl_toNat_add_of_lt (by rw [gl_toNat_one]; unfold glP maxBound at *; rw [Goldilocks.order]; omega),
    gl_toNat_one]

private theorem gl_add_pSubK_toNat {x c : Goldilocks} {k : ℕ}
    (hk : k ≤ x.toNat) (hx : x.toNat ≤ maxBound) (hc : c.toNat = glP - k) :
    (x.add c).toNat = x.toNat - k := by
  rw [gl_add_eq, Goldilocks.toNat_add, hc]
  unfold glP maxBound at *
  have hOrd : 100000 < Goldilocks.order := by decide
  have hEq : x.toNat + (Goldilocks.order - k) = (x.toNat - k) + Goldilocks.order := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem gl_sub_one_toNat {x : Goldilocks} (hne : x ≠ Goldilocks.zero) :
    (x.sub Goldilocks.one).toNat = x.toNat - 1 := by
  have hxPos : Goldilocks.one.toNat ≤ x.toNat := by
    rw [gl_toNat_one]
    by_contra h
    exact hne (Goldilocks.toNat_injective (by rw [gl_toNat_zero]; omega))
  rw [gl_toNat_sub_of_ge hxPos, gl_toNat_one]

private theorem gl_add_pSub1_mul_eq_zero_iff (x y c : Goldilocks) (hc : c.toNat = glP - 1) :
    x.add (c.mul y) = Goldilocks.zero ↔ x = y := by
  constructor
  · intro h
    exact (gl_toNat_add_pSub1_mul_eq_zero_iff x y hc).mp (by rw [h, gl_toNat_zero])
  · intro h
    exact Goldilocks.toNat_injective (by rw [gl_toNat_zero]; exact (gl_toNat_add_pSub1_mul_eq_zero_iff x y hc).mpr h)

private theorem gl_mul_two_eq_add (x : Goldilocks) :
    (Goldilocks.ofNat 2).mul x = x.add x := by
  apply Goldilocks.toNat_injective
  rw [gl_mul_eq, gl_add_eq, Goldilocks.toNat_mul, Goldilocks.toNat_add,
    gl_ofNat_toNat_eq (by decide)]
  congr 1; omega

private theorem addVal_iv_le_bound {p0 lo hi : ℕ} {v : ValDom}
    (h : leVal (addVal (.iv p0 p0) v) (.iv lo hi) = true) : p0 ≤ maxBound := by
  cases v <;> unfold addVal at h
  · split_ifs at h with hb
    · omega
    · simp [leVal] at h
  · split_ifs at h <;> simp [leVal] at h
  · simp [leVal] at h

private theorem addVal_iv_safe_bound {p0 : ℕ} {v : ValDom}
    (h : safeAddrVal (addVal (.iv p0 p0) v) = true) : p0 ≤ maxBound := by
  cases v <;> unfold addVal at h
  · split_ifs at h with hb
    · omega
    · simp [safeAddrVal] at h
  · split_ifs at h with hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; omega
    · simp [safeAddrVal] at h
  · simp [safeAddrVal] at h

private theorem slotBitOfNat?_none_props {a : ℕ} (h : slotBitOfNat? a = none) :
    SlotId.ofNat? a = none ∧
    (∀ mask, hasSlotBit mask a = true) ∧
    (∀ lvl, 1 ≤ lvl → lvl ≤ 5 → a ≠ retSlotOfLvl lvl ∧ a ≠ entSlotOfLvl lvl) ∧
    a ≠ 570 := by
  have hne : a ∉ [370, 371, 372, 373, 374, 375, 377, 383, 560, 561, 567, 568, 569, 570, 571, 574, 575, 576, 579, 589, 595] := by
    intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd h (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
  refine ⟨?_, fun mask => by unfold hasSlotBit; rw [h], fun lvl h1 h2 => ?_, by tauto⟩
  · unfold SlotId.ofNat?; split <;> first | rfl | tauto
  · interval_cases lvl <;> dsimp only [retSlotOfLvl, entSlotOfLvl] <;> exact ⟨by tauto, by tauto⟩

/-! ## 2. Execution Invariant `ExecInv`, Progress Ordering & Shared `emit1` Transition Lemma -/

/-- Global execution invariant linking concrete `FsmSnap` to `CheckSafeSpec` and optional
progress triple (`none` in unreachable reject states, `some (progressOf cert s stk)` otherwise). -/
inductive ExecInv {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert} {inv : BinMap AbsState}
    (spec : CheckSafeSpec pt memSize cert inv) (s : FsmSnap) : Option (ℕ × ℕ × ℕ) → Prop where
  | inReject : (s.st = cert.rejectSt ∨ s.st = cert.rejectSt + 1) → ExecInv spec s none
  | normal (stk : List Frame) (a : AbsState) :
      s.st < pt.size → s.st ≠ cert.rejectSt → s.st ≠ cert.rejectSt + 1 →
      inv.get s.st = some a →
      SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s →
      StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s →
      ExecInv spec s (some (progressOf cert s stk))

/-- Monotonicity ordering on `Option (ℕ × ℕ × ℕ)` with `none` (reject) as top absorbing element. -/
def optLex3Le : Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ) → Prop
  | _, none => True
  | none, some _ => False
  | some p1, some p2 => lex3Le p1 p2

/-- Strict increase ordering on `Option (ℕ × ℕ × ℕ)`. -/
def optLex3Lt : Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ) → Prop
  | some _, none => True
  | none, _ => False
  | some p1, some p2 => lex3Lt p1 p2

private theorem optLex3Le_refl (o : Option (ℕ × ℕ × ℕ)) : optLex3Le o o := by
  cases o with
  | none => trivial
  | some p => exact lex3Le_refl p

private theorem optLex3Le_of_lt {o1 o2 : Option (ℕ × ℕ × ℕ)} (h : optLex3Lt o1 o2) : optLex3Le o1 o2 := by
  cases o1 <;> cases o2 <;> simp only [optLex3Lt, optLex3Le] at h ⊢
  exact lex3Le_of_lt h

private theorem optLex3Le_trans {o1 o2 o3 : Option (ℕ × ℕ × ℕ)}
    (h1 : optLex3Le o1 o2) (h2 : optLex3Le o2 o3) : optLex3Le o1 o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp only [optLex3Le] at h1 h2 ⊢
  · exact lex3Le_trans h1 h2

private theorem optLex3Lt_of_lt_of_le {o1 o2 o3 : Option (ℕ × ℕ × ℕ)}
    (h1 : optLex3Lt o1 o2) (h2 : optLex3Le o2 o3) : optLex3Lt o1 o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp only [optLex3Lt, optLex3Le] at h1 h2 ⊢
  · exact lex3Lt_of_lt_of_le h1 h2

/-- Shared `okEdge` / `emit1` transition lemma for all single-edge instructions! -/
private theorem okEdge_step_sound {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {s s' : FsmSnap} {sout : AbsState} {incIter : Bool}
    (hSt'Lt : s'.st < pt.size)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hSatOut : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) sout s')
    (hOkEdge :
      (if decide (s'.st ≥ pt.size) || s'.st == cert.rejectSt then true
       else
         let (dlvl, dptag, dmmask) := cert.subInfo s'.st
         if dlvl != (cert.subInfo s.st).1 then false
         else if (cert.subInfo s.st).1 > 0 then
           subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
         else
           let (epD, phD, _) := cert.epochInfo s'.st
           let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
           if epD < epU then false
           else if epD == epU then
             match pkU? with
             | some pk =>
               match pk.kind with
               | .single => true
               | .jLoop | .m570Loop => incIter || phU ≤ phD
             | none => true
           else true) = true)
    (hOutMem : s'.st ≠ cert.rejectSt → ∃ sd, inv.get s'.st = some sd ∧ AbsImplies sout sd)
    (hSubMem : cert.levelOf s.st > 0 → ∀ a, (slotBitOfNat? a).isSome = true →
      hasSlotBit (cert.modMaskOf s.st) a = false → s'.mem0 a = s.mem0 a)
    (hMainIter : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
      (pk.kind = .jLoop → (incIter = true → s.j.toNat < s'.j.toNat) ∧ (incIter = false → s.j.toNat ≤ s'.j.toNat)) ∧
      (pk.kind = .m570Loop → (incIter = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                             (incIter = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat))) :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  by_cases hRej : s'.st = cert.rejectSt ∨ s'.st = cert.rejectSt + 1
  · exact ⟨none, ExecInv.inReject hRej, trivial⟩
  · push Not at hRej
    have hNotGe : (decide (s'.st ≥ pt.size) || s'.st == cert.rejectSt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    simp only [hNotGe, Bool.false_eq_true, ↓reduceIte] at hOkEdge
    have hLvlEq : cert.levelOf s'.st = cert.levelOf s.st := by
      unfold DagPushCert.levelOf
      by_contra hne
      have hB : ((cert.subInfo s'.st).1 != (cert.subInfo s.st).1) = true := bne_iff_ne.mpr hne
      rw [hB] at hOkEdge; cases hOkEdge
    have hLvlB : ((cert.subInfo s'.st).1 != (cert.subInfo s.st).1) = false := bne_eq_false_iff_eq.mpr hLvlEq
    simp only [hLvlB, Bool.false_eq_true, ↓reduceIte] at hOkEdge
    obtain ⟨sd, hsd, hImp⟩ := hOutMem hRej.1
    refine ⟨some (progressOf cert s' stk), ExecInv.normal stk sd hSt'Lt hRej.1 hRej.2 hsd
      (by rw [hLvlEq]; exact hImp _ _ _ hSatOut) ?_, ?_⟩
    · by_cases hSub : cert.levelOf s.st > 0
      · have hSub' : (cert.subInfo s.st).1 > 0 := hSub
        simp only [hSub', ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOkEdge
        rw [hLvlEq]
        exact stackOk_step_sub hStk hSub hOkEdge.1 hOkEdge.2 (hSubMem hSub)
      · have hLvl0 : cert.levelOf s.st = 0 := by omega
        cases stk with
        | nil => unfold StackOk; omega
        | cons f rest => unfold StackOk at hStk; omega
    · by_cases hSub : cert.levelOf s.st > 0
      · cases stk with
        | nil => unfold StackOk at hStk; omega
        | cons f rest =>
          have hEqP : progressOf cert s' (f :: rest) = progressOf cert s (f :: rest) := by
            clear hStk hSatOut; induction rest generalizing f with
            | nil => rfl
            | cons f2 rest2 ih =>
              rw [progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _),
                  progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _)]
              exact ih f2
          rw [hEqP]; exact lex3Le_refl _
      · have hLvl0 : cert.levelOf s.st = 0 := by omega
        have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
        cases stk with
        | cons f rest => unfold StackOk at hStk; omega
        | nil =>
          simp only [hNotSub, ↓reduceIte] at hOkEdge
          dsimp only [optLex3Le, progressOf, mainProgress]
          cases hEU : cert.epochInfo s.st with
          | mk epU rU =>
            rcases rU with ⟨phU, pkU?⟩
            cases hED : cert.epochInfo s'.st with
            | mk epD rD =>
              rcases rD with ⟨phD, pkD?⟩
              rw [hEU, hED] at hOkEdge; dsimp only at hOkEdge
              by_cases hLt : epD < epU
              · simp only [hLt, ↓reduceIte] at hOkEdge; cases hOkEdge
              · simp only [hLt, ↓reduceIte] at hOkEdge
                by_cases hEq : epD = epU
                · simp only [beq_iff_eq.mpr hEq, ↓reduceIte] at hOkEdge
                  cases pkU? with
                  | none =>
                    have hEvU := (epochInfo_none_spec hEU).1
                    have hPhU0 := (epochInfo_none_spec hEU).2
                    have hPkDNone : pkD? = none := by
                      cases hpd : pkD? with
                      | none => rfl
                      | some pkD =>
                        have hOdd := (epochInfo_some_spec (hpd ▸ hED)).choose_spec.choose_spec.1
                        omega
                    subst hPkDNone
                    have hPhD0 := (epochInfo_none_spec hED).2
                    rw [hEq, hPhU0, hPhD0]; exact lex3Le_refl _
                  | some pk =>
                    have hPkDEq : pkD? = some pk := by
                      cases hpd : pkD? with
                      | none =>
                        have hOdd := (epochInfo_some_spec hEU).choose_spec.choose_spec.1
                        have hEv := (epochInfo_none_spec (hpd ▸ hED)).1
                        omega
                      | some pkD =>
                        congr 1; exact (epochInfo_eq_epoch_eq_pk hEU (hEq ▸ hpd ▸ hED)).symm
                    subst hPkDEq
                    have hIt := hMainIter hLvl0 pk (by rw [hEU])
                    cases hKind : pk.kind with
                    | single =>
                      have hPhEq : phU = 0 ∧ phD = 0 := by

                        -- For `.single`, `epochInfo.go` ALWAYS returns `ph = 0`!
                        have hGo0 : ∀ (u k : ℕ) (ps : List PushSpec) (ep ph : ℕ),
                            DagPushCert.epochInfo.go u k ps = (ep, ph, some pk) → ph = 0 := by
                          intro u k ps; induction ps generalizing k with
                          | nil => intro _ _ h; simp [DagPushCert.epochInfo.go] at h
                          | cons q rs ih =>
                            intro ep ph h; unfold DagPushCert.epochInfo.go at h
                            by_cases h1 : u < q.hdr
                            · simp [h1] at h
                            · simp only [h1, ↓reduceIte] at h
                              by_cases h2 : u ≤ q.endSt
                              · simp only [h2, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
                                rcases h with ⟨_, hph, rfl⟩; rw [hKind] at hph; exact hph.symm
                              · simp only [h2, ↓reduceIte] at h; exact ih (k + 1) ep ph h
                        exact ⟨hGo0 s.st 0 cert.pushes epU phU hEU, hGo0 s'.st 0 cert.pushes epD phD hED⟩
                      simp only [hEq, hPhEq.1, hPhEq.2, hKind]; exact lex3Le_refl _
                    | jLoop =>
                      simp only [hKind] at hOkEdge ⊢
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hOkEdge
                      cases incIter
                      · simp only [Bool.false_eq_true, false_or] at hOkEdge
                        have hJLe := (hIt.1 hKind).2 rfl
                        rcases Nat.lt_or_eq_of_le hJLe with hjl | hje
                        · exact Or.inr ⟨hEq.symm, Or.inl hjl⟩
                        · exact Or.inr ⟨hEq.symm, Or.inr ⟨hje, hOkEdge⟩⟩
                      · exact Or.inr ⟨hEq.symm, Or.inl ((hIt.1 hKind).1 rfl)⟩
                    | m570Loop =>
                      simp only [hKind] at hOkEdge ⊢
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hOkEdge
                      cases incIter
                      · simp only [Bool.false_eq_true, false_or] at hOkEdge
                        have h570Le := (hIt.2 hKind).2 rfl
                        rcases Nat.lt_or_eq_of_le h570Le with hml | hme
                        · exact Or.inr ⟨hEq.symm, Or.inl hml⟩
                        · exact Or.inr ⟨hEq.symm, Or.inr ⟨hme, hOkEdge⟩⟩
                      · exact Or.inr ⟨hEq.symm, Or.inl ((hIt.2 hKind).1 rfl)⟩
                · exact Or.inl (by omega)

/-- Convenience wrapper for `emit1` outputs from `stepOne` (`hEmit : (if okEdge then some ... else none) = some outs`). -/
private theorem emit1_step_sound {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {s s' : FsmSnap} {sout : AbsState} {incIter : Bool}
    {outs : List (ℕ × AbsState × Bool)}
    (hSt'Lt : s'.st < pt.size)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hSatOut : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) sout s')
    (hEmit :
      (if (if decide (s'.st ≥ pt.size) || s'.st == cert.rejectSt then true
           else
             let (dlvl, dptag, dmmask) := cert.subInfo s'.st
             if dlvl != (cert.subInfo s.st).1 then false
             else if (cert.subInfo s.st).1 > 0 then
               subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
             else
               let (epD, phD, _) := cert.epochInfo s'.st
               let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
               if epD < epU then false
               else if epD == epU then
                 match pkU? with
                 | some pk =>
                   match pk.kind with
                   | .single => true
                   | .jLoop | .m570Loop => incIter || phU ≤ phD
                 | none => true
               else true) = true
       then some (if decide (s'.st ≥ pt.size) || s'.st == cert.rejectSt then [] else [(s'.st, sout, incIter)])
       else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hSubMem : cert.levelOf s.st > 0 → ∀ a, (slotBitOfNat? a).isSome = true →
      hasSlotBit (cert.modMaskOf s.st) a = false → s'.mem0 a = s.mem0 a)
    (hMainIter : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
      (pk.kind = .jLoop → (incIter = true → s.j.toNat < s'.j.toNat) ∧ (incIter = false → s.j.toNat ≤ s'.j.toNat)) ∧
      (pk.kind = .m570Loop → (incIter = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                             (incIter = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat))) :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  have hPair : ∀ (b : Bool) (x : List (ℕ × AbsState × Bool)),
      (if b = true then some x else none) = some outs → b = true ∧ x = outs := by
    intro b x hr; cases b; cases hr; exact ⟨rfl, Option.some.inj hr⟩
  obtain ⟨hOkE, hOutEq⟩ := hPair _ _ hEmit
  subst hOutEq
  refine okEdge_step_sound hSt'Lt hStk hSatOut hOkE (fun hNeRej => ?_) hSubMem hMainIter
  have hF : (decide (s'.st ≥ pt.size) || s'.st == cert.rejectSt) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
  exact hOuts (s'.st, sout, incIter) (by rw [hF]; simp)

/-- Trivial `hMainIter` helper when `incIter = false`, `s'.j = s.j`, and `s'.mem0 570 = s.mem0 570`. -/
private theorem mainIter_const {cert : DagPushCert} {s s' : FsmSnap}
    (hJ : s'.j = s.j) (h570 : s'.mem0 570 = s.mem0 570) :
    cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
      (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
      (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                             (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) :=
  fun _ _ _ => ⟨fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hJ]⟩,
                fun _ => ⟨fun h => (nomatch h), fun _ => by rw [h570]⟩⟩

/-! ## 3. Per-Category Step Preservation Lemmas -/

/-- `opFsmRetA0` (18): subroutine return pops the top call frame and restores caller invariant. -/
private theorem step_ret {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opFsmRetA0)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hSO : stepOne pt.size memSize cert s.st pt[s.st]! a = some outs)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  unfold stepOne at hSO; rw [hOp] at hSO
  simp only [opFsmHaltAccept, opFsmRetA0, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hSO
  split_ifs at hSO with hOk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    obtain ⟨⟨hSub, hA0Ret⟩, hOkPost⟩ := hOk
    cases stk with
    | nil => unfold StackOk at hStk; unfold DagPushCert.levelOf at hStk; omega
    | cons f rest =>
      rcases hStk with ⟨h1, h2, h3, hMask, hFP, hR1, hR2, hR3, hRL, hRI, hImp, hCSat, hCpos, hC0, hPres, hRest⟩
      have hSt'Eq : s'.st = f.retSt := by
        rw [hSt']; exact hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hA0Ret f.retSt rfl
      have hPost : PostTagHolds memSize f.calleePost s' := by
        rcases hFP with hN | hEq
        · rw [hN]; trivial
        · have hEq' : (cert.subInfo s.st).2.1 = f.calleePost := hEq
          rw [hEq'] at hOkPost
          cases hTag : f.calleePost with
          | none => trivial
          | m383Zero =>
            rw [hTag] at hOkPost; simp only [Bool.and_eq_true] at hOkPost
            unfold PostTagHolds; rw [hMem']
            exact ⟨satV_of_le hOkPost.1 (hSat.2.2.2.2.1 .s383), hSat.2.2.2.2.2.2.2.2.1 hOkPost.2⟩
          | m383Le32 =>
            rw [hTag] at hOkPost; unfold PostTagHolds; rw [hMem']
            exact satV_of_le hOkPost (hSat.2.2.2.2.1 .s383)
          | m374LtMem =>
            rw [hTag] at hOkPost; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOkPost
            unfold PostTagHolds; rw [hMem']
            exact ⟨hOkPost.1, satV_of_le hOkPost.2 (hSat.2.2.2.2.1 .s374)⟩
          | m560Le =>
            rw [hTag] at hOkPost; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOkPost
            unfold PostTagHolds; rw [hMem']
            exact ⟨hOkPost.1, satV_of_le hOkPost.2 (hSat.2.2.2.2.1 .s560)⟩
      have hPostSat : SatA f.callerLvl (rest.head?.map Frame.retSt)
          (postCallState memSize f.calleePost f.calleeMask f.callerState) s' :=
        satA_postCall hCSat ⟨h1, h2⟩ (fun hl => ⟨(hCpos hl).1, (hCpos hl).2.2.2.1⟩)
          (fun addr hSome hne hfb => by rw [hMem']; exact hPres addr hSome hne hfb) hPost
      have hRetSat : SatA (cert.levelOf s'.st) (rest.head?.map Frame.retSt) f.retInvState s' := by
        rw [hSt'Eq, hRL]; exact hImp _ _ _ hPostSat
      have hRetStk : StackOk spec rest (cert.levelOf s'.st) (cert.modMaskOf s'.st) (cert.postTagOf s'.st) s' := by
        rw [hSt'Eq, hRL]
        by_cases hC0' : f.callerLvl = 0
        · rw [(hC0 hC0').1]; exact hC0'
        · have hlPos : f.callerLvl > 0 := by omega
          obtain ⟨_, hEntBit, hSubM, _, hRetSub, hRetPost⟩ := hCpos hlPos
          exact stackOk_step_sub hRest hlPos hRetSub hRetPost fun addr hSome hFa => by
            have hneEnt : addr ≠ entSlotOfLvl f.calleeLvl := by
              intro hEq; subst hEq; rw [hEntBit] at hFa; cases hFa
            have hCalF : hasSlotBit f.calleeMask addr = false := by
              cases hb : hasSlotBit f.calleeMask addr with
              | false => rfl
              | true => exact absurd (subMask_hasSlotBit hSubM hb) (by rw [hFa]; decide)
            rw [hMem']; exact hPres addr hSome hneEnt hCalF
      refine ⟨some (progressOf cert s' rest),
        ExecInv.normal rest f.retInvState (hSt'Eq ▸ hR1) (hSt'Eq ▸ hR2) (hSt'Eq ▸ hR3) (hSt'Eq ▸ hRI) hRetSat hRetStk, ?_⟩
      cases rest with
      | nil =>
        exact mainProgress_ret_le ⟨h1, h2, h3, hMask, hFP, hR1, hR2, hR3, hRL, hRI, hImp, hCSat, hCpos, hC0, hPres, hRest⟩ hSt'Eq hMem'
      | cons f2 rest2 =>
        rw [progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _)]
        have hEqP : ∀ (l : List Frame) (x : Frame), progressOf cert s (x :: l) = progressOf cert s' (x :: l) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons y tl ih =>
            intro x
            rw [progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _),
                progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _)]
            exact ih y
        rw [hEqP rest2 f2]; exact lex3Le_refl _

/-- `opChDagPush` (30): proves BOTH in-range `[16, 349)`, next `ExecInv`, AND strict `optLex3Lt`! -/
private theorem step_dagPush {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opChDagPush)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hSO : stepOne pt.size memSize cert s.st pt[s.st]! a = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Lt (some (progressOf cert s stk)) p' ∧
      16 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < 349 ∧
      ∃ epU pk, cert.epochInfo s.st = (epU, 0, some pk) ∧
        stk = [] ∧ pk.st = s.st ∧
        pk.p0 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < pk.p0 + pk.bound ∧
        (pt[s.st]!.p0.add s.j).toNat = pt[s.st]!.p0.toNat + s.j.toNat ∧
        (pk.kind = .m570Loop → s.j = s.mem0 570) := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  unfold stepOne at hSO; rw [hOp] at hSO
  simp only [opFsmHaltAccept, opFsmRetA0, opChDagPush, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hSO
  cases hSub : decide ((cert.subInfo s.st).1 > 0)
  case true =>
    have hSubP : (cert.subInfo s.st).1 > 0 := of_decide_eq_true hSub
    simp only [hSubP, ↓reduceIte] at hSO; cases hSO
  have hLvl0 : cert.levelOf s.st = 0 := by
    unfold DagPushCert.levelOf; simp only [decide_eq_false_iff_not] at hSub; omega
  have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
  cases stk with
  | cons f rest => unfold StackOk at hStk; omega
  | nil =>
    cases hEU : cert.epochInfo s.st with
    | mk epU rU =>
      rcases rU with ⟨phU, pkU?⟩
      rw [hSub] at hSO; simp only [hNotSub, ↓reduceIte, hEU] at hSO
      cases pkU? with
      | none => cases hSO
      | some pk =>
        dsimp only at hSO
        have hPair : ∀ (b : Bool) (x : List (ℕ × AbsState × Bool)),
            (if b = true then some x else none) = some outs → b = true ∧ x = outs := by
          intro b x hr; cases b; cases hr; exact ⟨rfl, Option.some.inj hr⟩
        obtain ⟨hOk, hOutEq⟩ := hPair _ _ hSO
        subst hOutEq
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          beq_iff_eq, bne_iff_ne] at hOk
        obtain ⟨⟨⟨⟨⟨_, _⟩, hPkSt⟩, hLeReg⟩, hM570J⟩, hProg⟩ := hOk
        have hP0Le : pt[s.st]!.p0.toNat ≤ maxBound := addVal_iv_le_bound hLeReg
        have hSatReg : SatV (.iv pk.p0 (pk.p0 + pk.bound - 1)) (pt[s.st]!.p0.add s.j) :=
          satV_of_le hLeReg (satV_add ⟨le_refl _, le_refl _, hP0Le⟩ hSat.2.1)
        have hNoWrap : (pt[s.st]!.p0.add s.j).toNat = pt[s.st]!.p0.toNat + s.j.toNat := by
          cases hj : a.j with
          | top => rw [hj] at hLeReg; simp [addVal, leVal] at hLeReg
          | mh _ _ _ _ => rw [hj] at hLeReg; unfold addVal at hLeReg; split_ifs at hLeReg <;> simp [leVal] at hLeReg
          | iv lj hj' =>
            have hsj := hSat.2.1; rw [hj] at hsj; dsimp only [SatV] at hsj
            exact gl_toNat_add_of_lt (by unfold glP maxBound at *; rw [Goldilocks.order]; omega)
        obtain ⟨idx, hidx, _, hGetPk, _, _, hPh0⟩ := epochInfo_some_spec hEU
        have hPkMem : pk ∈ cert.pushes := hGetPk ▸ List.getElem_mem hidx
        have hBnd := checkPushSpecs_bounds spec.hPushes pk hPkMem
        have hPhU0 : phU = 0 := hPh0 hPkSt.symm
        have hNxtOk : pt[s.st]!.nxt < pt.size ∧ pt[s.st]!.nxt ≠ cert.rejectSt := by
          by_contra hBad
          have hT : pt[s.st]!.nxt ≥ pt.size ∨ pt[s.st]!.nxt = cert.rejectSt := by omega

          rw [ite_eq_left hT] at hProg; cases hProg
        have hNxtF : ¬(pt[s.st]!.nxt ≥ pt.size ∨ pt[s.st]!.nxt = cert.rejectSt) := by omega

        rw [ite_eq_right hNxtF] at hProg
        simp only [Bool.and_eq_true, beq_iff_eq] at hProg
        obtain ⟨hNxtLvl0, hProgKind⟩ := hProg
        have hM570Eq : pk.kind = .m570Loop → s.j = s.mem0 570 := fun hk => by
          rcases hM570J with hne | hje
          · exact absurd hk hne
          · exact hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hje
        have hRange : 16 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < 349 := by
          dsimp only [SatV] at hSatReg; omega
        have hPkRange : pk.p0 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < pk.p0 + pk.bound := by
          dsimp only [SatV] at hSatReg; omega
        by_cases hRej1 : s'.st = cert.rejectSt + 1
        · exact ⟨none, ExecInv.inReject (Or.inr hRej1), trivial, hRange.1, hRange.2,
            epU, pk, by rw [hPhU0], rfl, hPkSt, hPkRange.1, hPkRange.2, hNoWrap, hM570Eq⟩
        · obtain ⟨sd, hsd, hImp⟩ := hOuts (pt[s.st]!.nxt, { a with e568 := false, diff568 := false }, false)
            (List.mem_singleton.mpr rfl)
          have hSatOut : SatA 0 none { a with e568 := false, diff568 := false } s' := by
            rcases hSat with ⟨s1, s2, s3, s4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
              b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, _⟩
            unfold SatA; simp only [hIdx', hJ', hA0', hA1', hE0', hMem']
            exact ⟨s1, s2, s3, s4, ssl, fun h => (nomatch h), fun h => (nomatch h), b3, b4, b5, b6,
              b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
              u1, u2, u3, u4, p1, p2, p3, fun hl => (nomatch hl)⟩
          have hLtProg : lex3Lt (progressOf cert s []) (progressOf cert s' []) := by
            dsimp only [progressOf, mainProgress]
            rw [hEU, hSt', hJ', hMem']
            cases hEN : cert.epochInfo pt[s.st]!.nxt with
            | mk epN rN =>
              rcases rN with ⟨phN, pkN?⟩
              rw [hEN] at hProgKind; dsimp only at hProgKind
              cases hKind : pk.kind with
              | single =>
                rw [hKind] at hProgKind; simp only [decide_eq_true_eq] at hProgKind
                exact Or.inl hProgKind
              | jLoop =>
                rw [hKind] at hProgKind; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hProgKind
                have hPkNEq : pkN? = some pk := by
                  cases hpn : pkN? with
                  | none =>
                    have hOdd := (epochInfo_some_spec hEU).choose_spec.choose_spec.1
                    have hEv := (epochInfo_none_spec (hpn ▸ hEN)).1
                    omega
                  | some pkN =>
                    rw [hpn, hProgKind.1] at hEN
                    exact congrArg some (epochInfo_eq_epoch_eq_pk hEN hEU)
                subst hPkNEq; simp only [hKind]
                exact Or.inr ⟨hProgKind.1.symm, Or.inr ⟨rfl, hProgKind.2⟩⟩
              | m570Loop =>
                rw [hKind] at hProgKind; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hProgKind
                have hPkNEq : pkN? = some pk := by
                  cases hpn : pkN? with
                  | none =>
                    have hOdd := (epochInfo_some_spec hEU).choose_spec.choose_spec.1
                    have hEv := (epochInfo_none_spec (hpn ▸ hEN)).1
                    omega
                  | some pkN =>
                    rw [hpn, hProgKind.1] at hEN
                    exact congrArg some (epochInfo_eq_epoch_eq_pk hEN hEU)
                subst hPkNEq; simp only [hKind]
                exact Or.inr ⟨hProgKind.1.symm, Or.inr ⟨rfl, hProgKind.2⟩⟩
          exact ⟨some (progressOf cert s' []),
            ExecInv.normal [] sd (hSt' ▸ hNxtOk.1) (hSt' ▸ hNxtOk.2) hRej1 (hSt' ▸ hsd)
              (by rw [hSt', hNxtLvl0]; exact hImp 0 none s' hSatOut) (by rw [hSt']; exact hNxtLvl0),
            hLtProg, hRange.1, hRange.2,
            epU, pk, by rw [hPhU0], rfl, hPkSt, hPkRange.1, hPkRange.2, hNoWrap, hM570Eq⟩

/-- `opMStoreImm` call (`p0 ∈ {370, 371, 372}`): pushes a fresh call frame onto `stk` with equal progress. -/
private theorem step_call {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMStoreImm)
    (hP0Call : (pt[s.st]!.p0.toNat == 370 || pt[s.st]!.p0.toNat == 371 || pt[s.st]!.p0.toNat == 372) = true)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hSO : stepOne pt.size memSize cert s.st pt[s.st]! a = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  unfold stepOne at hSO; rw [hOp] at hSO
  simp only [opFsmHaltAccept, opFsmRetA0, opChDagPush, opMStoreImm, Nat.reduceBEq, Bool.false_eq_true,
    Bool.true_and, hP0Call, ↓reduceIte] at hSO
  cases hPre : cert.subPreOf? pt[s.st]!.nxt with
  | none => rw [hPre] at hSO; cases hSO
  | some pre =>
    rw [hPre] at hSO; dsimp only at hSO
    have hIfSome : ∀ (b : Bool) (r : StepResult), (if b = true then r else none) = some outs → b = true ∧ r = some outs := by
      intro b r hr; cases b; cases hr; exact ⟨rfl, hr⟩
    have hPair : ∀ (b : Bool) (x : List (ℕ × AbsState × Bool)),
        (if b = true then some x else none) = some outs → b = true ∧ x = outs := by
      intro b x hr; cases b; cases hr; exact ⟨rfl, Option.some.inj hr⟩
    obtain ⟨hOk, hSO1⟩ := hIfSome _ _ hSO
    obtain ⟨hOkE, hOutEq⟩ := hPair _ _ hSO1
    subst hOutEq
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at hOk
    rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP1, hCalLt⟩, hCalRej1⟩, hCalRej2⟩, hRetLt⟩, hRetRej1⟩, hRetRej2⟩,
      hLvlLt⟩, hClvlLe⟩, hEntEq⟩, hSubOk⟩, hMainOk⟩, hSlotsOk⟩, hPreSp⟩, hPreSp2⟩, hPreClean⟩
    rcases hPreClean with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
      h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩
    have hAddrEq : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = entSlotOfLvl (cert.levelOf pt[s.st]!.nxt) := by
      have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hP1
      rw [hp10, gl_zero_mul, gl_add_zero_right]; exact hEntEq
    have hRetF : (decide (pt[s.st]!.p2.toNat ≥ pt.size) || pt[s.st]!.p2.toNat == cert.rejectSt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    simp only [hRetF, Bool.false_eq_true, ↓reduceIte] at hOkE
    obtain ⟨sdRet, hsdRet, hImpRet⟩ := hOuts (pt[s.st]!.p2.toNat,
      postCallState memSize (cert.subInfo pt[s.st]!.nxt).2.1 (cert.subInfo pt[s.st]!.nxt).2.2 a, false)
      (by rw [hRetF]; simp)
    obtain ⟨sdCal, hsdCal, hImpCal⟩ := spec.hSubPres pt[s.st]!.nxt pre hPre (lt_trans hCalLt spec.hPtLt)
    have hRetLvl : cert.levelOf pt[s.st]!.p2.toNat = cert.levelOf s.st := by
      unfold DagPushCert.levelOf
      by_contra hne
      have hb : ((cert.subInfo pt[s.st]!.p2.toNat).1 != (cert.subInfo s.st).1) = true := bne_iff_ne.mpr hne
      rw [hb] at hOkE; cases hOkE
    have hRetLvlF : ((cert.subInfo pt[s.st]!.p2.toNat).1 != (cert.subInfo s.st).1) = false :=
      bne_eq_false_iff_eq.mpr hRetLvl
    simp only [hRetLvlF, Bool.false_eq_true, ↓reduceIte] at hOkE
    have hSatPre : SatA (cert.levelOf pt[s.st]!.nxt) (some pt[s.st]!.p2.toNat) pre s' := by
      unfold SatA
      refine ⟨by rw [h1]; trivial, by rw [h2]; trivial, by rw [h3]; trivial, by rw [h4]; trivial,
        fun sl => ?_,
        by rw [h5]; exact fun h => (nomatch h), by rw [h6]; exact fun h => (nomatch h),
        by rw [h7]; exact fun h => (nomatch h), by rw [h8]; exact fun h => (nomatch h),
        by rw [h9]; exact fun h => (nomatch h), by rw [h10]; exact fun h => (nomatch h),
        by rw [h11]; exact fun h => (nomatch h), by rw [h12]; exact fun h => (nomatch h),
        by rw [h13]; exact fun h => (nomatch h), by rw [h14]; exact fun h => (nomatch h),
        by rw [h15]; exact fun h => (nomatch h), by rw [h16]; exact fun h => (nomatch h),
        by rw [h17]; exact fun h => (nomatch h), by rw [h18]; exact fun h => (nomatch h),
        by rw [h19]; exact fun h => (nomatch h), by rw [h20]; exact fun h => (nomatch h),
        by rw [h21]; exact fun h => (nomatch h), by rw [h22]; exact fun _ h => (nomatch h),
        by rw [h23]; exact fun h => (nomatch h), by rw [h23]; exact fun h => (nomatch h),
        by rw [h24]; exact fun h => (nomatch h), by rw [h24]; exact fun h => (nomatch h),
        by rw [h24]; exact fun h => (nomatch h), by rw [h24]; exact fun h => (nomatch h),
        by rw [h24]; exact fun h => (nomatch h), by rw [h24]; exact fun h => (nomatch h),
        by rw [h25]; exact fun h => (nomatch h), by rw [h25]; exact fun h => (nomatch h),
        by rw [h25]; exact fun h => (nomatch h), by rw [h25]; exact fun h => (nomatch h),
        by rw [h26]; exact fun h => (nomatch h), by rw [h26]; exact fun h => (nomatch h),
        by rw [h27]; exact fun _ h => (nomatch h), fun _ r hr => ?_⟩
      · have hSlAll := List.all_eq_true.mp hSlotsOk sl (by cases sl <;> simp [SlotId.all])
        have hne : sl.toNat ≠ entSlotOfLvl (cert.levelOf pt[s.st]!.nxt) :=
          entSlot_not_slotId (by omega) hClvlLe sl
        rw [hMem']; simp only [hAddrEq, hne, ↓reduceIte]
        exact satV_of_le hSlAll (hSat.2.2.2.2.1 sl)
      · have hrEq : r = pt[s.st]!.p2.toNat := (Option.some.inj hr).symm
        subst hrEq
        refine ⟨fun _ => ?_, fun h1' => ?_, fun h2' => ?_⟩
        · rw [hMem']; simp only [hAddrEq, ↓reduceIte]
        · rcases hPreSp with h0 | h0 <;> rw [h1'] at h0 <;> cases h0
        · rcases hPreSp2 with hne | hEqS
          · exact absurd h2' hne
          · have he : retSlotOfLvl (cert.levelOf pt[s.st]!.nxt) = entSlotOfLvl (cert.levelOf pt[s.st]!.nxt) := hEqS.symm
            rw [he, hMem']; simp only [hAddrEq, ↓reduceIte]
    let fNew : Frame :=
      { callerLvl := cert.levelOf s.st
        calleeLvl := cert.levelOf pt[s.st]!.nxt
        callerMask := cert.modMaskOf s.st
        callerPost := cert.postTagOf s.st
        calleeMask := cert.modMaskOf pt[s.st]!.nxt
        calleePost := cert.postTagOf pt[s.st]!.nxt
        retSt := pt[s.st]!.p2.toNat
        callerState := a
        retInvState := sdRet
        callerSnap := s
        callerEp := cert.epochOf s.st
        callerPh := cert.phaseOf s.st
        callerInM570 := (cert.epochInfo s.st).2.2.isSome }
    have hStkNew : StackOk spec (fNew :: stk) (cert.levelOf s'.st) (cert.modMaskOf s'.st) (cert.postTagOf s'.st) s' := by
      rw [hSt']
      refine ⟨hLvlLt, hClvlLe, rfl, by simp [subMask, fNew], Or.inr rfl, hRetLt, hRetRej1, hRetRej2,
        hRetLvl, hsdRet, hImpRet, hSat, fun hPos => ?_, fun hZero => ?_, fun addr _ hne _ => ?_, hStk⟩
      · have hPos' : (cert.subInfo s.st).1 > 0 := hPos
        rcases hSubOk with hF | ⟨⟨⟨hSp2, hEntM⟩, hSubM⟩, hNoRet⟩
        · exact absurd (decide_eq_true hPos') (by rw [hF]; decide)
        · simp only [hPos', ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOkE
          exact ⟨hSp2, hEntEq ▸ hEntM, hSubM, hNoRet, hOkE.1, hOkE.2⟩
      · change cert.levelOf s.st = 0 at hZero
        have hNotPos : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hZero; omega
        have hStkNil : stk = [] := by cases stk with | nil => rfl | cons _ _ => unfold StackOk at hStk; omega
        simp only [hNotPos, ↓reduceIte] at hOkE
        have hEpLe : cert.epochOf s.st ≤ cert.epochOf pt[s.st]!.p2.toNat := by
          unfold DagPushCert.epochOf
          by_contra hlt; push Not at hlt
          simp only [hlt, ↓reduceIte] at hOkE; cases hOkE
        refine ⟨hStkNil, rfl, rfl, hEpLe, fun hIn => ?_, fun hOut => ?_⟩
        · rcases hMainOk with hT | hM
          · omega
          · simp only [hNotPos, ↓reduceIte] at hM
            cases hPk : (cert.epochInfo s.st).2.2 with
            | none => dsimp only [fNew] at hIn; rw [hPk] at hIn; cases hIn
            | some pk =>
              rw [hPk] at hM; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hM
              exact ⟨hM.1.1.2, hM.1.2, hM.2, pk, rfl, hM.1.1.1⟩
        · dsimp only [fNew] at hOut ⊢; simpa using hOut
      · dsimp only [fNew] at hne ⊢; rw [hMem', hAddrEq]; simp [hne]
    refine ⟨some (progressOf cert s' (fNew :: stk)),
      ExecInv.normal (fNew :: stk) sdCal (hSt' ▸ hCalLt) (hSt' ▸ hCalRej1) (hSt' ▸ hCalRej2)
        (hSt' ▸ hsdCal) (by rw [hSt']; exact hImpCal _ _ _ hSatPre) hStkNew, ?_⟩
    cases stk with
    | nil => exact lex3Le_refl _
    | cons f2 rest2 =>
      rw [progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _)]
      have hEqP : ∀ (l : List Frame) (x : Frame), progressOf cert s (x :: l) = progressOf cert s' (x :: l) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons y tl ih =>
          intro x
          rw [progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _),
              progressOf_cons_nonempty _ _ _ _ (List.cons_ne_nil _ _)]
          exact ih y
      rw [hEqP rest2 f2]; exact lex3Le_refl _

/-- `opMLoadE` (0) in normal mode (`¬ (isSub ∧ sp = .s0)` and `¬ (isSub ∧ sp = .s1)`). -/
private theorem step_op0_loadE {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMLoadE) (hNotSp1 : cert.levelOf s.st > 0 → a.sp ≠ .s1)
    (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hEmit :
      let s1 := { a with e568 := (pt[s.st]!.p0.toNat == 568 && pt[s.st]!.p1.toNat == 0), diff568 := false }
      let s2 := if pt[s.st]!.p1.toNat == 1 && pt[s.st]!.p0.toNat < memSize then
        match s1.a0 with
        | .iv l h => let maxa := memSize - 1 - pt[s.st]!.p0.toNat
                     if l ≤ maxa then { s1 with a0 := .iv l (min h maxa) } else s1
        | _ => s1 else s1
      (if (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then true
           else
             let (dlvl, dptag, dmmask) := cert.subInfo pt[s.st]!.nxt
             if dlvl != (cert.subInfo s.st).1 then false
             else if (cert.subInfo s.st).1 > 0 then
               subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
             else
               let (epD, phD, _) := cert.epochInfo pt[s.st]!.nxt
               let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
               if epD < epU then false
               else if epD == epU then
                 match pkU? with
                 | some pk => match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD
                 | none => true
               else true) = true
       then some (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then [] else [(pt[s.st]!.nxt, s2, false)])
       else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨hAddrLt, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  have hSat1 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
      { a with e568 := (pt[s.st]!.p0.toNat == 568 && pt[s.st]!.p1.toNat == 0), diff568 := false } s' := by
    rcases hSat with ⟨s1, s2, s3, s4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
    unfold SatA; simp only [hIdx', hJ', hA0', hA1', hMem']
    refine ⟨s1, s2, s3, s4, ssl, fun h568 => ?_, fun h => (nomatch h), b3, b4, b5, b6, b7, b8, b9, b10,
      b11, b12, b13, b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3,
      fun hl r hr => ⟨(hsp hl r hr).1, fun h1 => absurd h1 (hNotSp1 hl), (hsp hl r hr).2.2⟩⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h568
    have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective h568.2
    rw [hE0', hp10, gl_zero_mul, gl_add_zero_right, h568.1]
  have hSat2 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
      (let s1 := { a with e568 := (pt[s.st]!.p0.toNat == 568 && pt[s.st]!.p1.toNat == 0), diff568 := false }
       if pt[s.st]!.p1.toNat == 1 && pt[s.st]!.p0.toNat < memSize then
         match s1.a0 with
         | .iv l h => let maxa := memSize - 1 - pt[s.st]!.p0.toNat
                      if l ≤ maxa then { s1 with a0 := .iv l (min h maxa) } else s1
         | _ => s1 else s1) s' := by
    dsimp only
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases ha0 : a.a0 with
      | top => rw [ha0] at hSat1; exact hSat1
      | mh _ _ _ _ => rw [ha0] at hSat1; exact hSat1
      | iv l h =>
        dsimp only; split_ifs with hl
        · have hs3 := hSat1.2.2.1; rw [ha0] at hs3; dsimp only [SatV] at hs3
          have hp1 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective hc.1
          rw [hp1, gl_one_mul, ← hA0'] at hAddrLt
          have hNoW : (pt[s.st]!.p0.add s'.a0).toNat = pt[s.st]!.p0.toNat + s'.a0.toNat :=
            gl_toNat_add_of_lt (by have := spec.hMemLe; have := hs3.2.1; have := hs3.2.2; unfold glP maxBound at *; rw [Goldilocks.order]; omega)
          rw [hNoW] at hAddrLt
          rcases hSat1 with ⟨s1, s2, _, rest⟩
          exact ⟨s1, s2, ⟨hs3.1, by have := hs3.2.1; omega, by have := hs3.2.2; omega⟩, rest⟩
        · rw [ha0] at hSat1; exact hSat1
    · exact hSat1
  rw [← hSt'] at hEmit
  exact emit1_step_sound hSt'Lt hStk hSat2 hEmit hOuts (fun _ _ _ _ => by rw [hMem'])
    (mainIter_const hJ' (by rw [hMem']))

/-- `opMLoadA0` (3): loads `mem[addr]` into `a0`, tracking `a0EqRet`, `a0Slot`, `rel561`, `rel569`, `rel374`. -/
private theorem step_op3_loadA0 {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMLoadA0) (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hOut :
      let s1 := clearA0Rels a
      let sout :=
        if pt[s.st]!.p1.toNat == 0 && decide ((cert.subInfo s.st).1 > 0) &&
           pt[s.st]!.p0.toNat == retSlotOfLvl (cert.subInfo s.st).1 && a.sp == .s2 then
          { s1 with a0 := .top, a0EqRet := true }
        else if pt[s.st]!.p1.toNat == 0 then
          match SlotId.ofNat? pt[s.st]!.p0.toNat with
          | none => { s1 with a0 := .top }
          | some sl =>
            let baseV := a.getSlot sl
            let (a0V, le569) :=
              match sl with
              | .s561 =>
                match a.rel561, a.m589, a.m570 with
                | .r_i0, .iv _ h89, .iv _ h70 =>
                  if 3 * h89 + h70 ≤ maxBound then (.iv 0 (3 * h89 + h70), none) else (baseV, none)
                | .f_i0, _, .iv _ h70 =>
                  if 18 + h70 ≤ maxBound then (.iv 0 (18 + h70), none) else (baseV, none)
                | _, _, _ => (baseV, none)
              | .s569 =>
                match a.rel569, a.m571 with
                | .l0, .iv _ h71 =>
                  if 16 * h71 ≤ maxBound then (.iv 0 (16 * h71), some 0) else (baseV, some 0)
                | .l0, _ => (baseV, some 0)
                | _, _ => (baseV, none)
              | .s374 =>
                match a.rel374, a.m574, a.m575 with
                | .s_i1, .iv _ h74, .iv _ h75 =>
                  let lo := match a.m374 with | .iv l _ => max l 488 | _ => 488
                  let hi := 536 + 4 * h74 + h75
                  if hi ≤ maxBound then (.iv lo hi, none) else (baseV, none)
                | _, _, _ => (baseV, none)
              | _ => (baseV, none)
            { s1 with a0 := a0V, a0Slot := some sl, a0Le569 := le569 }
        else { s1 with a0 := .top }
      (if (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then true
           else
             let (dlvl, dptag, dmmask) := cert.subInfo pt[s.st]!.nxt
             if dlvl != (cert.subInfo s.st).1 then false
             else if (cert.subInfo s.st).1 > 0 then
               subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
             else
               let (epD, phD, _) := cert.epochInfo pt[s.st]!.nxt
               let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
               if epD < epU then false
               else if epD == epU then
                 match pkU? with
                 | some pk => match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD
                 | none => true
               else true) = true
       then some (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then [] else [(pt[s.st]!.nxt, sout, false)])
       else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  have hBaseTop := satA_setA0 (vNew := .top) hSat hIdx' hJ' hA1' hE0' hMem' trivial
  rw [← hSt'] at hOut
  refine emit1_step_sound hSt'Lt hStk ?_ hOut hOuts (fun _ _ _ _ => by rw [hMem'])
    (mainIter_const hJ' (by rw [hMem']))
  dsimp only
  split_ifs with hRet hP10
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRet
    obtain ⟨⟨⟨hp10, hSub⟩, hP0Ret⟩, hSp2⟩ := hRet
    have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = retSlotOfLvl (cert.levelOf s.st) := by
      have h0 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hp10
      rw [h0, gl_zero_mul, gl_add_zero_right]; exact hP0Ret
    rcases hBaseTop with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      b14, b15, b16, _, rest⟩
    exact ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
      fun _ r hr => by rw [hA0', hAddr]; exact (hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSub r hr).2.2 hSp2,
      rest⟩
  · simp only [beq_iff_eq] at hP10
    have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = pt[s.st]!.p0.toNat := by
      have h0 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hP10
      rw [h0, gl_zero_mul, gl_add_zero_right]
    cases hSl : SlotId.ofNat? pt[s.st]!.p0.toNat with
    | none => exact hBaseTop
    | some sl =>
      have hSlNat : pt[s.st]!.p0.toNat = sl.toNat := (SlotId.ofNat?_eq_some hSl).symm
      have hA0Sl : s'.a0 = s'.mem0 sl.toNat := by rw [hA0', hAddr, hSlNat, hMem']
      have hSatSlot : ∀ (a0V : ValDom) (le569 : Option ℕ),
          SatV a0V s'.a0 →
          (∀ k, le569 = some k → s'.a0.toNat ≤ 16 * (s'.mem0 571).toNat + k ∧ k ≤ 16) →
          SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
            { clearA0Rels a with a0 := a0V, a0Slot := some sl, a0Le569 := le569 } s' := by
        intro a0V le569 hv hle
        rcases satA_setA0 (vNew := a0V) hSat hIdx' hJ' hA1' hE0' hMem' hv with
          ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
           b16, b17, _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
        exact ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
          b16, b17, fun sl2 h => by cases Option.some.inj h; exact hA0Sl,
          o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, hle, hsp⟩
      have hBaseV : SatV (a.getSlot sl) s'.a0 := by rw [hA0Sl, hMem']; exact hSat.2.2.2.2.1 sl
      cases sl
      all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
      · -- `.s374`
        cases hr : a.rel374
        all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
        cases h74 : a.m574 <;> cases h75 : a.m575
        all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
        dsimp only; split_ifs with hb
        · have hle := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr
          have hv74 := hSat.2.2.2.2.1 .s574; dsimp only [AbsState.getSlot, SlotId.toNat] at hv74; rw [h74] at hv74; dsimp only [SatV] at hv74
          have hv75 := hSat.2.2.2.2.1 .s575; dsimp only [AbsState.getSlot, SlotId.toNat] at hv75; rw [h75] at hv75; dsimp only [SatV] at hv75
          have hLo : (match a.m374 with | .iv l _ => max l 488 | _ => 488) ≤ s'.a0.toNat := by
            rw [hA0Sl, hMem']; dsimp only [SlotId.toNat]
            cases h374 : a.m374 with
            | iv l h =>
              have hv374 := hSat.2.2.2.2.1 .s374; dsimp only [AbsState.getSlot, SlotId.toNat] at hv374; rw [h374] at hv374; dsimp only [SatV] at hv374; dsimp only; omega
            | _ => dsimp only; omega
          exact hSatSlot _ none ⟨hLo, by rw [hA0Sl, hMem']; dsimp only [SlotId.toNat]; omega, hb⟩ (fun _ h => (nomatch h))
        · exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
      · -- `.s561`
        cases hr : a.rel561
        all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
        · cases h89 : a.m589 <;> cases h70 : a.m570
          all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
          dsimp only; split_ifs with hb
          · have hle := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr
            have hv89 := hSat.2.2.2.2.1 .s589; dsimp only [AbsState.getSlot, SlotId.toNat] at hv89; rw [h89] at hv89; dsimp only [SatV] at hv89
            have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
            exact hSatSlot _ none ⟨Nat.zero_le _, by rw [hA0Sl, hMem']; dsimp only [SlotId.toNat]; omega, hb⟩ (fun _ h => (nomatch h))
          · exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
        · cases h70 : a.m570
          all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
          dsimp only; split_ifs with hb
          · have hle := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr
            have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
            exact hSatSlot _ none ⟨Nat.zero_le _, by rw [hA0Sl, hMem']; dsimp only [SlotId.toNat]; omega, hb⟩ (fun _ h => (nomatch h))
          · exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
      · -- `.s569`
        cases hr : a.rel569
        all_goals try exact hSatSlot _ none hBaseV (fun _ h => (nomatch h))
        have hle := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hr
        have hLe0 : ∀ k, some 0 = some k → s'.a0.toNat ≤ 16 * (s'.mem0 571).toNat + k ∧ k ≤ 16 := by
          intro k hk; cases Option.some.inj hk; rw [hA0Sl, hMem']; dsimp only [SlotId.toNat]; omega
        cases h71 : a.m571
        · dsimp only; split_ifs with hb
          · have hv71 := hSat.2.2.2.2.1 .s571; dsimp only [AbsState.getSlot, SlotId.toNat] at hv71; rw [h71] at hv71; dsimp only [SatV] at hv71
            exact hSatSlot _ (some 0) ⟨Nat.zero_le _, by rw [hA0Sl, hMem']; dsimp only [SlotId.toNat]; omega, hb⟩ hLe0
          · exact hSatSlot _ (some 0) hBaseV hLe0
        · exact hSatSlot _ (some 0) hBaseV hLe0
        · exact hSatSlot _ (some 0) hBaseV hLe0
  · exact hBaseTop

/-- Move the common edge operation outside the source branch to use its transfer lemma. -/
private theorem step_op3_enter {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMLoadA0) (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hOut :
      let s1 := clearA0Rels a
      let emit := fun (sout : AbsState) =>
        (if (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then true
             else
               let (dlvl, dptag, dmmask) := cert.subInfo pt[s.st]!.nxt
               if dlvl != (cert.subInfo s.st).1 then false
               else if (cert.subInfo s.st).1 > 0 then
                 subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
               else
                 let (epD, phD, _) := cert.epochInfo pt[s.st]!.nxt
                 let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                 if epD < epU then false
                 else if epD == epU then
                   match pkU? with
                   | some pk => match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD
                   | none => true
                 else true) = true
         then some (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then [] else [(pt[s.st]!.nxt, sout, false)])
         else none)
      (if pt[s.st]!.p1.toNat == 0 && decide ((cert.subInfo s.st).1 > 0) &&
         pt[s.st]!.p0.toNat == retSlotOfLvl (cert.subInfo s.st).1 && a.sp == .s2 then
        emit { s1 with a0 := .top, a0EqRet := true }
      else if pt[s.st]!.p1.toNat == 0 then
        match SlotId.ofNat? pt[s.st]!.p0.toNat with
        | none => emit { s1 with a0 := .top }
        | some sl =>
          let baseV := a.getSlot sl
          let (a0V, le569) :=
            match sl with
            | .s561 =>
              match a.rel561, a.m589, a.m570 with
              | .r_i0, .iv _ h89, .iv _ h70 =>
                if 3 * h89 + h70 ≤ maxBound then (.iv 0 (3 * h89 + h70), none) else (baseV, none)
              | .f_i0, _, .iv _ h70 =>
                if 18 + h70 ≤ maxBound then (.iv 0 (18 + h70), none) else (baseV, none)
              | _, _, _ => (baseV, none)
            | .s569 =>
              match a.rel569, a.m571 with
              | .l0, .iv _ h71 =>
                if 16 * h71 ≤ maxBound then (.iv 0 (16 * h71), some 0) else (baseV, some 0)
              | .l0, _ => (baseV, some 0)
              | _, _ => (baseV, none)
            | .s374 =>
              match a.rel374, a.m574, a.m575 with
              | .s_i1, .iv _ h74, .iv _ h75 =>
                let lo := match a.m374 with | .iv l _ => max l 488 | _ => 488
                let hi := 536 + 4 * h74 + h75
                if hi ≤ maxBound then (.iv lo hi, none) else (baseV, none)
              | _, _, _ => (baseV, none)
            | _ => (baseV, none)
          emit { s1 with a0 := a0V, a0Slot := some sl, a0Le569 := le569 }
      else emit { s1 with a0 := .top }) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  refine step_op3_loadA0 hOp hSt'Lt hSat hStk ?_ hOuts hStep
  dsimp only at hOut ⊢
  by_cases hRet : (pt[s.st]!.p1.toNat == 0 && decide ((cert.subInfo s.st).1 > 0) &&
      pt[s.st]!.p0.toNat == retSlotOfLvl (cert.subInfo s.st).1 && a.sp == .s2) = true
  · rw [ite_eq_left hRet] at hOut ⊢; exact hOut
  · rw [ite_eq_right hRet] at hOut ⊢
    by_cases hP10 : (pt[s.st]!.p1.toNat == 0) = true
    · rw [ite_eq_left hP10] at hOut ⊢
      cases hSl : SlotId.ofNat? pt[s.st]!.p0.toNat <;> rw [hSl] at hOut <;> exact hOut
    · rw [ite_eq_right hP10] at hOut ⊢; exact hOut

/-- `opMStoreImm` (5, non-call): writes immediate `e.p2` to `mem[p0]`, updating slot relations. -/
private theorem step_op5_storeImm {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMStoreImm) (hSt'Lt : s'.st < pt.size)
    (hNotSp0 : cert.levelOf s.st > 0 → a.sp ≠ .s0)
    (hSubWr : cert.levelOf s.st > 0 → pt[s.st]!.p1.toNat = 0 →
      pt[s.st]!.p0.toNat ≠ retSlotOfLvl (cert.levelOf s.st) ∧ hasSlotBit (cert.modMaskOf s.st) pt[s.st]!.p0.toNat = true)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hBranch :
      (if pt[s.st]!.p1.toNat != 0 then none
       else match SlotId.ofNat? pt[s.st]!.p0.toNat with
         | none =>
           if (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then true
               else let (dlvl, dptag, dmmask) := cert.subInfo pt[s.st]!.nxt
                    if dlvl != (cert.subInfo s.st).1 then false
                    else if (cert.subInfo s.st).1 > 0 then
                      subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                    else let (epD, phD, _) := cert.epochInfo pt[s.st]!.nxt
                         let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                         if epD < epU then false else if epD == epU then
                           match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                         else true) = true
           then some (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then [] else [(pt[s.st]!.nxt, a, false)])
           else none
         | some sl =>
           let ok570 := decide ((cert.subInfo s.st).1 > 0) || sl != .s570 ||
             match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
             | some pk => pk.kind != .m570Loop | none => true
           if !ok570 then none
           else
             let vNew := if pt[s.st]!.p2.toNat ≤ maxBound then .iv pt[s.st]!.p2.toNat pt[s.st]!.p2.toNat else .top
             let s1 := clearSlotRels (a.setSlot sl vNew) sl
             let s2 := match sl with
               | .s383 => { s1 with ev383 := (pt[s.st]!.p2.toNat % 2 == 0) }
               | .s567 => match a.m568 with | .iv l68 _ => { s1 with ord567 := if pt[s.st]!.p2.toNat ≤ l68 then .le else .none } | _ => s1
               | .s589 => match a.m561 with | .iv _ h61 => { s1 with rel561 := if pt[s.st]!.p2.toNat == 0 && h61 == 0 then .r0 else .none } | _ => s1
               | .s570 =>
                 let r' := if pt[s.st]!.p2.toNat == 0 && a.rel561 == .r0 then .r_i0
                           else if a.rel561 == .r_p3 then .r_p3
                           else if pt[s.st]!.p2.toNat == 0 then match a.m561 with | .iv _ h61 => if h61 ≤ 18 then .f_i0 else .none | _ => .none
                           else .none
                 { s1 with rel561 := r' }
               | .s569 => match a.m571 with | .iv _ h71 => { s1 with rel569 := if pt[s.st]!.p2.toNat == 0 && h71 == 0 then .l0 else .none } | _ => s1
               | .s574 => match a.m374 with | .iv l374 h374 => { s1 with rel374 := if pt[s.st]!.p2.toNat == 0 && 488 ≤ l374 && h374 ≤ 536 then .s0 else .none } | _ => s1
               | .s575 =>
                 let r' := if pt[s.st]!.p2.toNat == 0 && a.rel374 == .s0 then .s_i1
                           else if a.rel374 == .s_p4 then .s_p4 else .none
                 { s1 with rel374 := r' }
               | _ => s1
             if (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then true
                 else let (dlvl, dptag, dmmask) := cert.subInfo pt[s.st]!.nxt
                      if dlvl != (cert.subInfo s.st).1 then false
                      else if (cert.subInfo s.st).1 > 0 then
                        subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                      else let (epD, phD, _) := cert.epochInfo pt[s.st]!.nxt
                           let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                           if epD < epU then false else if epD == epU then
                             match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                           else true) = true
             then some (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then [] else [(pt[s.st]!.nxt, s2, false)])
             else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  cases hP1 : (pt[s.st]!.p1.toNat != 0)
  case true => rw [hP1] at hBranch; cases hBranch
  rw [hP1] at hBranch; dsimp only at hBranch
  have hP10 : pt[s.st]!.p1.toNat = 0 := bne_eq_false_iff_eq.mp hP1
  have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = pt[s.st]!.p0.toNat := by
    have h0 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hP10
    rw [h0, gl_zero_mul, gl_add_zero_right]
  have hMemNe : ∀ addr, addr ≠ pt[s.st]!.p0.toNat → s'.mem0 addr = s.mem0 addr := fun addr hne => by
    rw [hMem', hAddr]; simp [hne]
  have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
      hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
    fun hl addr _ hfa => hMemNe addr fun hEq => by
      subst hEq; rw [(hSubWr hl hP10).2] at hfa; cases hfa
  have hLvlLe5 : cert.levelOf s.st ≤ 5 := by
    cases stk with
    | nil => unfold StackOk at hStk; omega
    | cons f rest => have := hStk.2.1; have := hStk.2.2.1; omega
  cases hSl : SlotId.ofNat? pt[s.st]!.p0.toNat with
  | none =>
    rw [hSl] at hBranch; dsimp only at hBranch
    have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s' :=
      satA_writeNonSlot hSat hIdx' hJ' hA0' hA1' hE0' hMemNe hSl
        (fun hl _ => (hSubWr hl hP10).1) (fun hl hsp0 => absurd hsp0 (hNotSp0 hl))
    have h570 : s'.mem0 570 = s.mem0 570 := hMemNe 570 (SlotId.ofNat?_eq_none hSl .s570)
    rw [← hSt'] at hBranch
    exact emit1_step_sound hSt'Lt hStk hSat' hBranch hOuts hSubM (mainIter_const hJ' h570)
  | some sl =>
    rw [hSl] at hBranch; dsimp only at hBranch
    have hSlNat : pt[s.st]!.p0.toNat = sl.toNat := (SlotId.ofNat?_eq_some hSl).symm
    cases hOk570 : !(decide ((cert.subInfo s.st).1 > 0) || sl != .s570 ||
        match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
        | some pk => pk.kind != .m570Loop | none => true)
    case true => rw [hOk570] at hBranch; cases hBranch
    rw [hOk570] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
    have hVal : SatV (if pt[s.st]!.p2.toNat ≤ maxBound then .iv pt[s.st]!.p2.toNat pt[s.st]!.p2.toNat else .top)
        (s'.mem0 sl.toNat) := by
      rw [hMem', hAddr, hSlNat]; simp only [↓reduceIte]
      split_ifs with hb
      · exact ⟨le_refl _, le_refl _, hb⟩
      · trivial
    have hSat1 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (clearSlotRels (a.setSlot sl (if pt[s.st]!.p2.toNat ≤ maxBound then .iv pt[s.st]!.p2.toNat pt[s.st]!.p2.toNat else .top)) sl) s' :=
      satA_writeSlot hSat hIdx' hJ' hA0' hA1' hE0' (fun addr hne => hMemNe addr (hSlNat ▸ hne)) hVal
        (fun hl => hSlNat ▸ (hSubWr hl hP10).1)
        (fun hl => entSlot_not_slotId hl hLvlLe5 sl)
    have hMemAt : s'.mem0 sl.toNat = pt[s.st]!.p2 := by rw [hMem', hAddr, hSlNat]; simp
    have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
        (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
        (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                               (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
      intro hLvl0 pk hPk
      refine ⟨fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hJ']⟩, fun hKind => ⟨fun h => (nomatch h), fun _ => ?_⟩⟩
      have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
      have hNe570 : sl ≠ .s570 := by
        intro hEq; subst hEq
        simp only [hNotSub, decide_false, bne_self_eq_false, Bool.or_false, ↓reduceIte,
          hPk, hKind, Bool.not_false] at hOk570
        cases hOk570
      have h570 : s'.mem0 570 = s.mem0 570 := hMemNe 570 (by rw [hSlNat]; exact fun heq => hNe570 (SlotId.toNat_inj heq.symm))
      rw [h570]
    rw [← hSt'] at hBranch
    refine emit1_step_sound hSt'Lt hStk ?_ hBranch hOuts hSubM hMainIt

    cases sl
    all_goals try exact hSat1
    all_goals dsimp only [SlotId.toNat] at hMemAt
    all_goals dsimp only
    · -- `.s383`
      rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, _, rest⟩
      exact ⟨s1, s2, s3, s4, ssl, b1, b2, b3, fun h => by rw [hMemAt]; exact beq_iff_eq.mp h, rest⟩
    · -- `.s567`
      cases h68 : a.m568 with
      | top | mh _ _ _ _ => exact hSat1
      | iv l68 h68' =>
        rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, _, _, rest⟩
        refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, fun h => ?_, fun h => (by dsimp only at h; split_ifs at h), rest⟩
        dsimp only at h; split_ifs at h with hle
        · have hv68 := hSat.2.2.2.2.1 .s568; dsimp only [AbsState.getSlot, SlotId.toNat] at hv68; rw [h68] at hv68; dsimp only [SatV] at hv68
          rw [hMemAt, hMemNe 568 (by rw [hSlNat]; decide)]; omega

    · -- `.s569`
      cases h71 : a.m571 with
      | top | mh _ _ _ _ => exact hSat1
      | iv l71 h71' =>
        rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, _, _, p3, hsp⟩
        refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
          fun h => ?_, fun h => (by dsimp only at h; split_ifs at h), p3, hsp⟩
        dsimp only at h; split_ifs at h with hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rw [hMemAt, hc.1]; exact Nat.zero_le _

    · -- `.s570`
      rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
      have hM561 : s'.mem0 561 = s.mem0 561 := hMemNe 561 (by rw [hSlNat]; decide)
      have hM589 : s'.mem0 589 = s.mem0 589 := hMemNe 589 (by rw [hSlNat]; decide)
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b,
        fun h => (by dsimp only at h; split_ifs at h; cases h61 : a.m561 <;> simp [h61] at h; split_ifs at h),

        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h; cases h61 : a.m561 <;> simp [h61] at h; split_ifs at h),

        fun h => ?_, fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h; cases h61 : a.m561 <;> simp [h61] at h; split_ifs at h),

        rest⟩
      · dsimp only at h; split_ifs at h with c1 c2 c3
        · simp only [Bool.and_eq_true, beq_iff_eq] at c1
          have hr0 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2
          rw [hM561, hM589]; omega

        · cases h61 : a.m561 <;> simp [h61] at h; split_ifs at h

      · dsimp only at h; split_ifs at h with c1 c2 c3

        · have hr3 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (beq_iff_eq.mp c2)
          rw [hM561, hM589]; exact hr3
        · cases h61 : a.m561 <;> simp [h61] at h; split_ifs at h

      · dsimp only at h; split_ifs at h with c1 c2 c3

        · cases h61 : a.m561 with
          | top | mh _ _ _ _ => rw [h61] at h; cases h
          | iv l61 h61' =>
            rw [h61] at h; dsimp only at h; split_ifs at h with hle
            · have hv61 := hSat.2.2.2.2.1 .s561; dsimp only [AbsState.getSlot, SlotId.toNat] at hv61; rw [h61] at hv61; dsimp only [SatV] at hv61
              rw [hM561]; omega

    · -- `.s574`
      cases h374 : a.m374 with
      | top | mh _ _ _ _ => exact hSat1
      | iv l374 h374' =>
        rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, _, _, _, _, rest⟩
        refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
          fun h => ?_,
          fun h => (by dsimp only at h; split_ifs at h),
          fun h => (by dsimp only at h; split_ifs at h),
          fun h => (by dsimp only at h; split_ifs at h), rest⟩
        dsimp only at h; split_ifs at h with hc
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          have hv374 := hSat.2.2.2.2.1 .s374; dsimp only [AbsState.getSlot, SlotId.toNat] at hv374; rw [h374] at hv374; dsimp only [SatV] at hv374
          rw [hMemNe 374 (by rw [hSlNat]; decide), hMemAt, hc.1.1]; omega

    · -- `.s575`
      rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, _, _, _, _, rest⟩
      have hM374 : s'.mem0 374 = s.mem0 374 := hMemNe 374 (by rw [hSlNat]; decide)
      have hM574 : s'.mem0 574 = s.mem0 574 := hMemNe 574 (by rw [hSlNat]; decide)
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_, rest⟩
      · dsimp only at h; split_ifs at h with c1 c2
        · simp only [Bool.and_eq_true, beq_iff_eq] at c1
          have hu0 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2
          rw [hM374, hM574]; omega

      · dsimp only at h; split_ifs at h with c1 c2

        · have hu4 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (beq_iff_eq.mp c2)
          rw [hM374, hM574]; exact hu4

    · -- `.s589`
      cases h61 : a.m561 with
      | top | mh _ _ _ _ => exact hSat1
      | iv l61 h61' =>
        rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
        refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b,
          fun h => ?_,
          fun h => (by dsimp only at h; split_ifs at h),
          fun h => (by dsimp only at h; split_ifs at h),
          fun h => (by dsimp only at h; split_ifs at h),
          fun h => (by dsimp only at h; split_ifs at h),
          fun h => (by dsimp only at h; split_ifs at h), rest⟩
        dsimp only at h; split_ifs at h with hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hv61 := hSat.2.2.2.2.1 .s561; dsimp only [AbsState.getSlot, SlotId.toNat] at hv61; rw [h61] at hv61; dsimp only [SatV] at hv61
          rw [hMemNe 561 (by rw [hSlNat]; decide)]; omega

/-- `opMRegLin` (6): linear combination updating `a0` + tracking 5 relational flags. -/
private theorem step_op6_regLin {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMRegLin) (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hEmit :
      let p0 := pt[s.st]!.p0.toNat; let p1 := pt[s.st]!.p1.toNat; let p2 := pt[s.st]!.p2.toNat
      let rVal := match p0 with | 0 => a.idx | 1 => a.j | 2 => a.a0 | _ => a.a1
      let a0New :=
        if p0 == 2 && p1 == glP - 1 then if p2 ≤ maxBound then .iv p2 p2 else .top
        else if p0 == 2 && p1 == 0 && p2 == glP - 4 then
          match a.a0 with | .iv l h => if 4 ≤ l && h ≤ maxBound then .iv (l - 4) (h - 4) else .top | _ => .top
        else if p0 == 2 && p1 == 1 && p2 == 0 then mulVal a.a0 2
        else if p1 ≤ 8 && p2 ≤ maxBound then addVal (addVal a.a0 (.iv p2 p2)) (mulVal rVal p1)
        else .top
      let s1 := clearA0Rels { a with a0 := a0New }
      let a0Zero := match a.a0 with | .iv 0 0 => true | _ => false
      let s2 := { s1 with
        a0Div595 := (p0 == 3 && p1 == 1 && p2 == 0 && a0Zero && a.a1Div595),
        a0Diff575 := (p0 == 0 && p1 == glP - 1 && p2 == 0 && a.a0Slot == some .s575),
        a0Sum373 := (p0 == 3 && p1 == 1 && p2 == 0 && a.a0Slot == some .s575 && a.a1Eq373),
        a0Sum973 := (p0 == 0 && p1 == 1 && p2 == 0 && a.a0Sum373),
        a0EqJP1 := (p0 == 2 && p1 == 0 && p2 == 1 && a.a0EqJ) }
      (if (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then true
           else let (dlvl, dptag, dmmask) := cert.subInfo pt[s.st]!.nxt
                if dlvl != (cert.subInfo s.st).1 then false
                else if (cert.subInfo s.st).1 > 0 then
                  subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                else let (epD, phD, _) := cert.epochInfo pt[s.st]!.nxt
                     let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                     if epD < epU then false else if epD == epU then
                       match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                     else true) = true
       then some (if decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt then [] else [(pt[s.st]!.nxt, s2, false)])
       else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨hRSel, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  have hSatR : SatV (match pt[s.st]!.p0.toNat with | 0 => a.idx | 1 => a.j | 2 => a.a0 | _ => a.a1)
      (match pt[s.st]!.p0.toNat with | 0 => s.idx | 1 => s.j | 2 => s.a0 | _ => s.a1) := by
    interval_cases pt[s.st]!.p0.toNat
    · exact hSat.1
    · exact hSat.2.1
    · exact hSat.2.2.1
    · exact hSat.2.2.2.1
  let p0 := pt[s.st]!.p0.toNat; let p1 := pt[s.st]!.p1.toNat; let p2 := pt[s.st]!.p2.toNat
  let rVal := match p0 with | 0 => a.idx | 1 => a.j | 2 => a.a0 | _ => a.a1
  let a0New :=
    if p0 == 2 && p1 == glP - 1 then if p2 ≤ maxBound then .iv p2 p2 else .top
    else if p0 == 2 && p1 == 0 && p2 == glP - 4 then
      match a.a0 with | .iv l h => if 4 ≤ l && h ≤ maxBound then .iv (l - 4) (h - 4) else .top | _ => .top
    else if p0 == 2 && p1 == 1 && p2 == 0 then mulVal a.a0 2
    else if p1 ≤ 8 && p2 ≤ maxBound then addVal (addVal a.a0 (.iv p2 p2)) (mulVal rVal p1)
    else .top
  have hA0V : SatV a0New s'.a0 := by
    dsimp only [a0New, rVal, p0, p1, p2]
    split_ifs with c1 hp2 c2 c3 c4
    · simp only [Bool.and_eq_true, beq_iff_eq] at c1

      rw [hA0', c1.1]
      erw [gl_add_add_pSub1_mul_self s.a0 pt[s.st]!.p2 pt[s.st]!.p1 c1.2]
      exact ⟨le_refl _, le_refl _, hp2⟩
    · trivial
    · simp only [Bool.and_eq_true, beq_iff_eq] at c2
      cases ha0 : a.a0 with
      | top | mh _ _ _ _ => trivial
      | iv l h =>
        dsimp only; split_ifs with hb
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have hv0 := hSat.2.2.1; rw [ha0] at hv0; dsimp only [SatV] at hv0
          have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective c2.1.2
          rw [hA0', c2.1.1, hp10]; rw [gl_zero_mul, gl_add_zero_right]
          dsimp only [SatV]
          rw [gl_add_pSubK_toNat (by omega) (by omega) c2.2]; omega
        · trivial
    · simp only [Bool.and_eq_true, beq_iff_eq] at c3
      have hp11 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective c3.1.2
      have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective c3.2
      rw [hA0', c3.1.1, hp11, hp20, gl_add_zero_right, gl_one_mul]
      change SatV (mulVal a.a0 2) (s.a0.add s.a0)
      rw [← gl_mul_two_eq_add]
      have h2Eq : (Goldilocks.ofNat 2).toNat = 2 := gl_ofNat_toNat_eq (by decide)
      rw [← h2Eq]; exact satV_mul hSat.2.2.1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
      rw [hA0']
      exact satV_add (satV_add hSat.2.2.1 ⟨le_refl _, le_refl _, c4.2⟩) (satV_mul hSatR)
    · trivial
  have hSat1 := satA_setA0 hSat hIdx' hJ' hA1' hE0' hMem' hA0V
  rw [← hSt'] at hEmit
  refine emit1_step_sound hSt'Lt hStk ?_ hEmit hOuts (fun _ _ _ _ => by rw [hMem'])
    (mainIter_const hJ' (by rw [hMem']))
  rcases hSat1 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, _, b9, _, b11, _, _, b14, _, b16, b17, rest⟩
  refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, fun h => ?_, b9, fun h => ?_, b11,
    fun h => ?_, fun h => ?_, b14, fun h => ?_, b16, b17, rest⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, haz⟩, hdiv⟩ := h
    have ha0Eq : s.a0 = Goldilocks.zero := by
      cases ha0 : a.a0 with
      | iv l h' =>
        cases l with
        | zero =>
          cases h' with
          | zero =>
            have hv0 := hSat.2.2.1; rw [ha0] at hv0; dsimp only [SatV] at hv0
            exact Goldilocks.toNat_injective (by rw [gl_toNat_zero]; omega)
          | succ _ => rw [ha0] at haz; cases haz
        | succ _ => rw [ha0] at haz; cases haz
      | _ => rw [ha0] at haz; cases haz
    have hp11 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective hp1
    have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective hp2
    rw [hA0', hp0, hp11, hp20, ha0Eq]
    rw [gl_add_zero_right, gl_one_mul, gl_zero_add, hMem']
    exact hSat.2.2.2.2.2.2.2.2.2.2.2.1 hdiv
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hsl⟩ := h
    have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective hp2
    have ha575 : s.a0 = s.mem0 575 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s575 hsl
    rw [hA0', hp0, hp20, ha575, hMem', hIdx']; rw [gl_add_zero_right]
    exact gl_add_pSub1_mul_eq_zero_iff (s.mem0 575) s.idx pt[s.st]!.p1 hp1
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hsl⟩, ha1⟩ := h
    have hp11 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective hp1
    have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective hp2
    have ha575 : s.a0 = s.mem0 575 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s575 hsl
    have ha373 : s.a1 = s.mem0 373 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha1
    rw [hA0', hp0, hp11, hp20, ha575, ha373, hMem']; rw [gl_add_zero_right, gl_one_mul]; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hsum⟩ := h
    have hp11 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective hp1
    have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective hp2
    have ha3 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsum
    rw [hA0', hp0, hp11, hp20, ha3, hMem', hIdx']; rw [gl_add_zero_right, gl_one_mul]; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, heqj⟩ := h
    have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hp1
    have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
    have haj := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 heqj
    rw [hA0', hp0, hp10, hp21, haj, hJ']; rw [gl_zero_mul, gl_add_zero_right]

/-- `opChStoreA0` (21): updates `a0` & `mem[p0]` to `a0 + p2`, preserving all 11 slot relations & `inc570`. -/
private theorem step_op21_storeA0 {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opChStoreA0) (hSt'Lt : s'.st < pt.size)
    (hNotSp0 : cert.levelOf s.st > 0 → a.sp ≠ .s0)
    (hSubWr : cert.levelOf s.st > 0 →
      pt[s.st]!.p0.toNat ≠ retSlotOfLvl (cert.levelOf s.st) ∧ hasSlotBit (cert.modMaskOf s.st) pt[s.st]!.p0.toNat = true)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hBranch :
      let p0 := pt[s.st]!.p0.toNat; let p2 := pt[s.st]!.p2.toNat; let nxt := pt[s.st]!.nxt
      let vNew :=
        if p2 == glP - 1 then
          match a.a0 with | .iv l h => if 1 ≤ l && h ≤ maxBound then .iv (l - 1) (h - 1) else .top | _ => .top
        else if p2 ≤ maxBound then addVal a.a0 (.iv p2 p2) else .top
      let s1 := clearA0Rels { a with a0 := vNew }
      (match SlotId.ofNat? p0 with
       | none =>
         if (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then true
             else let (dlvl, dptag, dmmask) := cert.subInfo nxt
                  if dlvl != (cert.subInfo s.st).1 then false
                  else if (cert.subInfo s.st).1 > 0 then
                    subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                  else let (epD, phD, _) := cert.epochInfo nxt
                       let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                       if epD < epU then false else if epD == epU then
                         match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                       else true) = true
         then some (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then [] else [(nxt, s1, false)])
         else none
       | some sl =>
         let s2 := clearSlotRels (s1.setSlot sl vNew) sl
         let s2 := { s2 with a0Slot := some sl }
         let ok560 := sl != .s560 || (decide (2572 ≤ memSize) && leVal vNew (.iv 0 (memSize - 2572)))
         let inc570 := sl == .s570 && a.a0Slot == some .s570 && p2 == 1 &&
           match a.m570 with | .iv _ h70 => decide (h70 < maxBound) | _ => false
         let inc570Iter := !decide ((cert.subInfo s.st).1 > 0) && inc570 &&
           match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
           | some pk => pk.kind == .m570Loop | none => false
         let ok570 := decide ((cert.subInfo s.st).1 > 0) || sl != .s570 ||
           match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
           | some pk => pk.kind != .m570Loop || inc570 | none => true
         if !ok560 || !ok570 then none
         else
           let s3 := match sl with
             | .s383 => { s2 with ev383 := (a.a0Slot == some .s383 && a.ev383 && p2 ≤ maxBound && p2 % 2 == 0 &&
                 match a.m383 with | .iv _ h => decide (h + p2 ≤ maxBound) | _ => false) }
             | .s567 => { s2 with ord567 := if a.a0Slot == some .s567 && p2 == 1 && a.ord567 == .lt &&
                 (match a.m568 with | .iv _ h => decide (h ≤ maxBound) | _ => false) then .le else .none }
             | .s561 =>
               let r' :=
                 if a.a0Slot == some .s561 && p2 == 1 && a.rel561 == .r_i0 &&
                    (match a.m589, a.m570 with | .iv _ h89, .iv _ h70 => decide (3 * h89 + h70 + 1 ≤ maxBound) | _, _ => false) then .r_i0p1
                 else if a.a0Slot == some .s561 && p2 == 1 && a.rel561 == .f_i0 &&
                    (match a.m570 with | .iv _ h70 => decide (18 + h70 + 1 ≤ maxBound) | _ => false) then .f_i0p1
                 else .none
               { s2 with rel561 := r' }
             | .s570 =>
               let r' :=
                 if a.a0Slot == some .s570 && p2 == 1 && a.rel561 == .r_i0p1 &&
                    (match a.m570 with | .iv _ h => decide (h < maxBound) | _ => false) then .r_i0
                 else if a.a0Slot == some .s570 && p2 == 1 && a.rel561 == .f_i0p1 &&
                    (match a.m570 with | .iv _ h => decide (h < maxBound) | _ => false) then .f_i0
                 else if a.rel561 == .r_p3 then .r_p3
                 else .none
               { s2 with rel561 := r' }
             | .s589 =>
               let r' :=
                 if a.a0Slot == some .s589 && p2 == 1 && a.rel561 == .r_p3 &&
                    (match a.m589 with | .iv _ h => decide (h < maxBound) | _ => false) then .r0
                 else .none
               { s2 with rel561 := r' }
             | .s569 =>
               let r' := match a.rel569, a.a0Le569 with
                 | .l0, some k => if p2 == 0 && k ≤ 16 then .lp16 else .none
                 | _, _ => .none
               { s2 with rel569 := r' }
             | .s571 =>
               let r' :=
                 if a.a0Slot == some .s571 && p2 == 1 && (a.rel569 == .lp16 || a.rel569 == .l0) &&
                    (match a.m571 with | .iv _ h => decide (h < maxBound) | _ => false) then .l0
                 else .none
               { s2 with rel569 := r' }
             | .s374 =>
               if a.a0Slot == some .s374 && p2 == 1 && a.rel374 == .s_i1 &&
                  (match a.m574, a.m575 with | .iv _ h74, .iv _ h75 => decide (536 + 4 * h74 + h75 + 1 ≤ 559) | _, _ => false) then
                 { s2 with rel374 := .s_i1p1, m374 := .iv 488 559 }
               else s2
             | .s575 =>
               let r' :=
                 if a.a0Slot == some .s575 && p2 == 1 && a.rel374 == .s_i1p1 &&
                    (match a.m575 with | .iv _ h => decide (h < maxBound) | _ => false) then .s_i1
                 else if a.rel374 == .s_p4 then .s_p4 else .none
               { s2 with rel374 := r' }
             | .s574 =>
               let r' :=
                 if a.a0Slot == some .s574 && p2 == 1 && a.rel374 == .s_p4 &&
                    (match a.m574 with | .iv _ h => decide (h < maxBound) | _ => false) then .s0
                 else .none
               { s2 with rel374 := r' }
             | .s595 => { s2 with nz595 := (a.a0Nz && p2 == 0) }
             | _ => s2
           if (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then true
               else let (dlvl, dptag, dmmask) := cert.subInfo nxt
                    if dlvl != (cert.subInfo s.st).1 then false
                    else if (cert.subInfo s.st).1 > 0 then
                      subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                    else let (epD, phD, _) := cert.epochInfo nxt
                         let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                         if epD < epU then false else if epD == epU then
                           match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => inc570Iter || phU ≤ phD) | none => true
                         else true) = true
           then some (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then [] else [(nxt, s3, inc570Iter)])
           else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  let vNew :=
    if pt[s.st]!.p2.toNat == glP - 1 then
      match a.a0 with | .iv l h => if 1 ≤ l && h ≤ maxBound then .iv (l - 1) (h - 1) else .top | _ => .top
    else if pt[s.st]!.p2.toNat ≤ maxBound then addVal a.a0 (.iv pt[s.st]!.p2.toNat pt[s.st]!.p2.toNat) else .top
  have hvNew : SatV vNew (s.a0.add pt[s.st]!.p2) := by
    dsimp only [vNew]
    split_ifs with hSub1 hp2
    · cases ha0 : a.a0 with
      | top | mh _ _ _ _ => trivial
      | iv l h =>
        dsimp only; split_ifs with hb
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have hv0 := hSat.2.2.1; rw [ha0] at hv0; dsimp only [SatV] at hv0
          dsimp only [SatV]
          rw [gl_add_pSubK_toNat (by omega) (by omega) (beq_iff_eq.mp hSub1)]; omega
        · trivial
    · exact satV_add hSat.2.2.1 ⟨le_refl _, le_refl _, hp2⟩
    · trivial
  let sMid : FsmSnap := { s with a0 := s'.a0 }
  have hMid : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) (clearA0Rels { a with a0 := vNew }) sMid :=
    satA_setA0 (s' := sMid) (s := s) (vNew := vNew) hSat rfl rfl rfl rfl rfl (by
      dsimp only [sMid]; rw [hA0']
      exact hvNew)
  have hMemNe : ∀ addr, addr ≠ pt[s.st]!.p0.toNat → s'.mem0 addr = sMid.mem0 addr := fun addr hne => by
    rw [hMem']; simp [hne, sMid]
  have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
      hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
    fun hl addr _ hfa => hMemNe addr fun hEq => by subst hEq; rw [(hSubWr hl).2] at hfa; cases hfa
  have hLvlLe5 : cert.levelOf s.st ≤ 5 := by
    cases stk with
    | nil => unfold StackOk at hStk; omega
    | cons f rest => have := hStk.2.1; have := hStk.2.2.1; omega
  dsimp only at hBranch
  cases hSl : SlotId.ofNat? pt[s.st]!.p0.toNat with
  | none =>
    rw [hSl] at hBranch; dsimp only at hBranch
    have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) (clearA0Rels { a with a0 := vNew }) s' :=
      satA_writeNonSlot hMid hIdx' hJ' rfl hA1' hE0' hMemNe hSl
        (fun hl _ => (hSubWr hl).1) (fun hl hsp0 => absurd hsp0 (hNotSp0 hl))
    have h570 : s'.mem0 570 = s.mem0 570 := hMemNe 570 (SlotId.ofNat?_eq_none hSl .s570)
    rw [← hSt'] at hBranch
    exact emit1_step_sound hSt'Lt hStk hSat' hBranch hOuts hSubM (mainIter_const hJ' h570)
  | some sl =>
    rw [hSl] at hBranch; dsimp only at hBranch
    have hSlNat : pt[s.st]!.p0.toNat = sl.toNat := (SlotId.ofNat?_eq_some hSl).symm
    cases hBad :
        (!(sl != .s560 || (decide (2572 ≤ memSize) && leVal vNew (.iv 0 (memSize - 2572)))) ||
         !(decide ((cert.subInfo s.st).1 > 0) || sl != .s570 ||
            match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
            | some pk => pk.kind != .m570Loop ||
                (sl == .s570 && a.a0Slot == some .s570 && pt[s.st]!.p2.toNat == 1 &&
                  match a.m570 with | .iv _ h70 => decide (h70 < maxBound) | _ => false)
            | none => true))
    case true => erw [hBad] at hBranch; cases hBranch
    erw [hBad] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
    have hMemAt : s'.mem0 sl.toNat = s.a0.add pt[s.st]!.p2 := by rw [hMem', hSlNat]; simp
    have hSat2Base : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (clearSlotRels ((clearA0Rels { a with a0 := vNew }).setSlot sl vNew) sl) s' :=
      satA_writeSlot hMid hIdx' hJ' rfl hA1' hE0' (fun addr hne => hMemNe addr (hSlNat ▸ hne))
        (hMemAt ▸ hvNew) (fun hl => hSlNat ▸ (hSubWr hl).1) (fun hl => entSlot_not_slotId hl hLvlLe5 sl)
    have hSat2 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        { clearSlotRels ((clearA0Rels { a with a0 := vNew }).setSlot sl vNew) sl with a0Slot := some sl } s' := by
      rcases hSat2Base with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, _, rest⟩
      exact ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
        fun sl2 h => by cases Option.some.inj h; rw [hA0', hMemAt], rest⟩
    let inc570B := sl == .s570 && a.a0Slot == some .s570 && pt[s.st]!.p2.toNat == 1 &&
      match a.m570 with | .iv _ h70 => decide (h70 < maxBound) | _ => false
    let inc570IterB := !decide ((cert.subInfo s.st).1 > 0) && inc570B &&
      match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
      | some pk => pk.kind == .m570Loop | none => false
    have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
        (pk.kind = .jLoop → (inc570IterB = true → s.j.toNat < s'.j.toNat) ∧ (inc570IterB = false → s.j.toNat ≤ s'.j.toNat)) ∧
        (pk.kind = .m570Loop → (inc570IterB = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                               (inc570IterB = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
      intro hLvl0 pk hPk
      have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', hNotSub, decide_false, ↓reduceIte, hPk] at hBad
      have hInc570 : inc570B = true → (s.mem0 570).toNat < (s'.mem0 570).toNat := by
        intro hi; dsimp only [inc570B] at hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi
        obtain ⟨⟨⟨rfl, hsl⟩, hp2⟩, h70c⟩ := hi
        cases h70 : a.m570 <;> rw [h70] at h70c <;> try cases h70c
        simp only [decide_eq_true_eq] at h70c
        have ha70 : s.a0 = s.mem0 570 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s570 hsl
        have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
        have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
        dsimp only [SlotId.toNat] at hMemAt; rw [hMemAt, ha70, hp21, gl_add_one_toNat (by omega)]; omega
      refine ⟨fun hKind => ⟨fun hi => ?_, fun _ => by rw [hJ']⟩,
              fun hKind => ⟨fun hi => ?_, fun hNo => ?_⟩⟩
      · dsimp only [inc570IterB] at hi
        simp [hNotSub, hPk, hKind] at hi

      · dsimp only [inc570IterB] at hi
        simp only [Bool.and_eq_true] at hi
        exact hInc570 hi.1.2
      · have hNoB : inc570B = false := by
          dsimp only [inc570IterB] at hNo
          simp only [hNotSub, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte, hPk, hKind,
            beq_self_eq_true, Bool.and_true] at hNo
          exact hNo
        have hNe570 : sl ≠ .s570 := by
          intro hEq; subst hEq
          have h2 := hBad.2
          change (false || SlotId.s570 != SlotId.s570 || (pk.kind != .m570Loop || inc570B)) = true at h2
          simp [hKind, hNoB] at h2
        rw [hMemNe 570 (by rw [hSlNat]; exact fun heq => hNe570 (SlotId.toNat_inj heq.symm))]
    rw [← hSt'] at hBranch
    refine emit1_step_sound hSt'Lt hStk ?_ hBranch hOuts hSubM hMainIt

    dsimp only [sMid] at hMemNe
    cases sl
    all_goals try exact hSat2
    all_goals dsimp only [SlotId.toNat] at hMemAt
    all_goals dsimp only
    · -- `.s374`
      by_cases hc : (a.a0Slot == some .s374 && pt[s.st]!.p2.toNat == 1 && a.rel374 == .s_i1 &&
          (match a.m574, a.m575 with | .iv _ h74, .iv _ h75 => decide (536 + 4 * h74 + h75 + 1 ≤ 559) | _, _ => false)) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h745⟩ := hc
        cases h74 : a.m574 <;> cases h75 : a.m575 <;> rw [h74, h75] at h745 <;> try cases h745
        simp only [decide_eq_true_eq] at h745
        have ha374 : s.a0 = s.mem0 374 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s374 hsl
        have hu := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
        have hv74 := hSat.2.2.2.2.1 .s574; dsimp only [AbsState.getSlot, SlotId.toNat] at hv74; rw [h74] at hv74; dsimp only [SatV] at hv74
        have hv75 := hSat.2.2.2.2.1 .s575; dsimp only [AbsState.getSlot, SlotId.toNat] at hv75; rw [h75] at hv75; dsimp only [SatV] at hv75
        have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
        have hNew374 : (s'.mem0 374).toNat = (s.mem0 374).toNat + 1 := by
          rw [hMemAt, ha374, hp21]; exact gl_add_one_toNat (by unfold maxBound; omega)
        rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, _, _, _, _, rest⟩
        refine ⟨s1, s2, s3, s4, fun sl2 => ?_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
          fun h => (nomatch h), fun h => (nomatch h), fun _ => ?_, fun h => (nomatch h), rest⟩
        · have hs := ssl sl2
          cases sl2 <;> try exact hs
          dsimp only [AbsState.getSlot, SlotId.toNat, SatV]
          unfold maxBound; omega
          · rw [← h74]; exact hs
          · rw [← h75]; exact hs
        · rw [hNew374, hMemNe 574 (by rw [hSlNat]; decide), hMemNe 575 (by rw [hSlNat]; decide)]; omega
      · rw [ite_eq_right hc]; exact hSat2
    · -- `.s383`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, _, rest⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, fun h => ?_, rest⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hsl, hev⟩, hp2le⟩, hp2ev⟩, hh⟩ := h
      cases h83 : a.m383 <;> rw [h83] at hh <;> try cases hh
      simp only [decide_eq_true_eq] at hh
      have ha383 : s.a0 = s.mem0 383 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s383 hsl
      have hv83 := hSat.2.2.2.2.1 .s383; dsimp only [AbsState.getSlot, SlotId.toNat] at hv83; rw [h83] at hv83; dsimp only [SatV] at hv83
      have hev' := hSat.2.2.2.2.2.2.2.2.1 hev
      rw [hMemAt, ha383, gl_toNat_add_of_lt (by unfold glP maxBound at *; rw [Goldilocks.order]; omega)]
      omega
    · -- `.s561`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
      have hM589 : s'.mem0 589 = s.mem0 589 := hMemNe 589 (by rw [hSlNat]; decide)
      have hM570 : s'.mem0 570 = s.mem0 570 := hMemNe 570 (by rw [hSlNat]; decide)
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_, rest⟩
      · dsimp only at h; split_ifs at h with c1 c2
        · simp only [Bool.and_eq_true, beq_iff_eq] at c1
          obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h8970⟩ := c1
          cases h89 : a.m589 <;> cases h70 : a.m570 <;> rw [h89, h70] at h8970 <;> try cases h8970
          simp only [decide_eq_true_eq] at h8970
          have ha61 : s.a0 = s.mem0 561 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s561 hsl
          have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
          have hv89 := hSat.2.2.2.2.1 .s589; dsimp only [AbsState.getSlot, SlotId.toNat] at hv89; rw [h89] at hv89; dsimp only [SatV] at hv89
          have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
          have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
          rw [hMemAt, ha61, hp21, gl_add_one_toNat (by omega), hM589, hM570]; omega

      · dsimp only at h; split_ifs at h with c1 c2

        · simp only [Bool.and_eq_true, beq_iff_eq] at c2
          obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h70c⟩ := c2
          cases h70 : a.m570 <;> rw [h70] at h70c <;> try cases h70c
          simp only [decide_eq_true_eq] at h70c
          have ha61 : s.a0 = s.mem0 561 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s561 hsl
          have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
          have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
          have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
          rw [hMemAt, ha61, hp21, gl_add_one_toNat (by omega), hM570]; omega

    · -- `.s567`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, _, _, rest⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, fun h => ?_, fun h => (by split_ifs at h), rest⟩
      dsimp only at h; split_ifs at h with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hsl, hp2⟩, hlt⟩, h68c⟩ := hc
        cases h68 : a.m568 <;> rw [h68] at h68c <;> try cases h68c
        simp only [decide_eq_true_eq] at h68c
        have ha67 : s.a0 = s.mem0 567 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s567 hsl
        have ho := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlt
        have hv68 := hSat.2.2.2.2.1 .s568; dsimp only [AbsState.getSlot, SlotId.toNat] at hv68; rw [h68] at hv68; dsimp only [SatV] at hv68
        have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
        rw [hMemAt, ha67, hp21, gl_add_one_toNat (by omega), hMemNe 568 (by rw [hSlNat]; decide)]; omega

    · -- `.s569`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, _, _, p3, hsp⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
        fun h => (by dsimp only at h; split at h <;> simp at h; split_ifs at h),
        fun h => ?_, p3, hsp⟩
      dsimp only at h
      split at h
      · rename_i k h1 h2; split_ifs at h with hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective hc.1
        have hle := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h2
        rw [hMemAt, hp20, gl_add_zero_right, hMemNe 571 (by rw [hSlNat]; decide)]; omega
      · cases h
    · -- `.s570`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
      have hM561 : s'.mem0 561 = s.mem0 561 := hMemNe 561 (by rw [hSlNat]; decide)
      have hM589 : s'.mem0 589 = s.mem0 589 := hMemNe 589 (by rw [hSlNat]; decide)
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_, fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h), rest⟩
      · dsimp only at h; split_ifs at h with c1 c2 c3
        · simp only [Bool.and_eq_true, beq_iff_eq] at c1
          obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h70c⟩ := c1
          cases h70 : a.m570 <;> rw [h70] at h70c <;> try cases h70c
          simp only [decide_eq_true_eq] at h70c
          have ha70 : s.a0 = s.mem0 570 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s570 hsl
          have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
          have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
          have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
          rw [hMemAt, ha70, hp21, gl_add_one_toNat (by omega), hM561, hM589]; omega

      · dsimp only at h; split_ifs at h with c1 c2 c3

        · have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (beq_iff_eq.mp c3)
          rw [hM561, hM589]; exact hr

      · dsimp only at h; split_ifs at h with c1 c2 c3

        · simp only [Bool.and_eq_true, beq_iff_eq] at c2
          obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h70c⟩ := c2
          cases h70 : a.m570 <;> rw [h70] at h70c <;> try cases h70c
          simp only [decide_eq_true_eq] at h70c
          have ha70 : s.a0 = s.mem0 570 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s570 hsl
          have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
          have hv70 := hSat.2.2.2.2.1 .s570; dsimp only [AbsState.getSlot, SlotId.toNat] at hv70; rw [h70] at hv70; dsimp only [SatV] at hv70
          have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
          rw [hMemAt, ha70, hp21, gl_add_one_toNat (by omega), hM561]; omega

    · -- `.s571`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, _, _, p3, hsp⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
        fun h => ?_, fun h => (by dsimp only at h; split_ifs at h), p3, hsp⟩
      dsimp only at h; split_ifs at h with hc
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h71c⟩ := hc
        cases h71 : a.m571 <;> rw [h71] at h71c <;> try cases h71c
        simp only [decide_eq_true_eq] at h71c
        have ha71 : s.a0 = s.mem0 571 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s571 hsl
        have hv71 := hSat.2.2.2.2.1 .s571; dsimp only [AbsState.getSlot, SlotId.toNat] at hv71; rw [h71] at hv71; dsimp only [SatV] at hv71
        have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
        rw [hMemAt, ha71, hp21, gl_add_one_toNat (by omega), hMemNe 569 (by rw [hSlNat]; decide)]
        rcases hrel with h16 | h0
        · exact hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h16
        · have := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0; omega

    · -- `.s574`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, _, _, _, _, rest⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h), rest⟩
      dsimp only at h; split_ifs at h with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h74c⟩ := hc
        cases h74 : a.m574 <;> rw [h74] at h74c <;> try cases h74c
        simp only [decide_eq_true_eq] at h74c
        have ha74 : s.a0 = s.mem0 574 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s574 hsl
        have hu := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
        have hv74 := hSat.2.2.2.2.1 .s574; dsimp only [AbsState.getSlot, SlotId.toNat] at hv74; rw [h74] at hv74; dsimp only [SatV] at hv74
        have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
        rw [hMemAt, ha74, hp21, gl_add_one_toNat (by omega), hMemNe 374 (by rw [hSlNat]; decide)]; omega

    · -- `.s575`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, _, _, _, _, rest⟩
      have hM374 : s'.mem0 374 = s.mem0 374 := hMemNe 374 (by rw [hSlNat]; decide)
      have hM574 : s'.mem0 574 = s.mem0 574 := hMemNe 574 (by rw [hSlNat]; decide)
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => ?_, rest⟩
      · dsimp only at h; split_ifs at h with c1 c2
        · simp only [Bool.and_eq_true, beq_iff_eq] at c1
          obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h75c⟩ := c1
          cases h75 : a.m575 <;> rw [h75] at h75c <;> try cases h75c
          simp only [decide_eq_true_eq] at h75c
          have ha75 : s.a0 = s.mem0 575 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s575 hsl
          have hu := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
          have hv75 := hSat.2.2.2.2.1 .s575; dsimp only [AbsState.getSlot, SlotId.toNat] at hv75; rw [h75] at hv75; dsimp only [SatV] at hv75
          have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
          rw [hMemAt, ha75, hp21, gl_add_one_toNat (by omega), hM374, hM574]; omega

      · dsimp only at h; split_ifs at h with c1 c2

        · have hu := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (beq_iff_eq.mp c2)
          rw [hM374, hM574]; exact hu

    · -- `.s589`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b,
        fun h => ?_,
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h),
        fun h => (by dsimp only at h; split_ifs at h), rest⟩
      dsimp only at h; split_ifs at h with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hsl, hp2⟩, hrel⟩, h89c⟩ := hc
        cases h89 : a.m589 <;> rw [h89] at h89c <;> try cases h89c
        simp only [decide_eq_true_eq] at h89c
        have ha89 : s.a0 = s.mem0 589 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s589 hsl
        have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel
        have hv89 := hSat.2.2.2.2.1 .s589; dsimp only [AbsState.getSlot, SlotId.toNat] at hv89; rw [h89] at hv89; dsimp only [SatV] at hv89
        have hp21 : pt[s.st]!.p2 = Goldilocks.one := Goldilocks.toNat_injective hp2
        rw [hMemAt, ha89, hp21, gl_add_one_toNat (by omega), hMemNe 561 (by rw [hSlNat]; decide)]; omega

    · -- `.s595`
      rcases hSat2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, _, rest⟩
      refine ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, fun h => ?_, rest⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hp20 : pt[s.st]!.p2 = Goldilocks.zero := Goldilocks.toNat_injective h.2
      rw [hMemAt, hp20, gl_add_zero_right]; exact hSat.2.2.2.2.2.2.2.2.2.1 h.1

private def tightenStore (memSize : ℕ) (p0 : Goldilocks) (s1 : AbsState) : AbsState :=
  if p0.toNat < memSize then
     let maxa := memSize - 1 - p0.toNat
     let sa := match s1.a0 with
       | .iv l h => if l ≤ maxa && maxa ≤ maxBound then { s1 with a0 := .iv l (min h maxa) } else s1
       | _ => s1
     let sb :=
       if s1.a0Sum973 then
         match sa.m373, sa.m575, sa.idx with
         | .iv l373 _, .iv l575 h575, .iv lidx hidx =>
           if l373 < memSize then
             let max575 := memSize - 1 - l373
             let s' := if l575 ≤ max575 && max575 ≤ maxBound then { sa with m575 := .iv l575 (min h575 max575) } else sa
             if lidx ≤ max575 && max575 ≤ maxBound then { s' with idx := .iv lidx (min hidx max575) } else s'
           else sa
         | _, _, _ => sa
       else sa
     let sc := match s1.a0Slot with
       | some sl =>
         match sb.getSlot sl with
         | .iv ls hs => if ls ≤ maxa && maxa ≤ maxBound then sb.setSlot sl (.iv ls (min hs maxa)) else sb
         | _ => sb
       | none => sb
     if s1.a0IdxM1 then
       match sc.idx with
       | .iv li hi => if li ≤ maxa + 1 && maxa + 1 ≤ maxBound then { sc with idx := .iv li (min hi (maxa + 1)) } else sc
       | _ => sc
     else sc
  else s1

/-- Tightening the tracked index and slot intervals for an indexed RAM store preserves satisfaction. -/
private theorem step_tighten {memSize lvl : ℕ} {ret : Option ℕ} {p0 x : Goldilocks} {s' : FsmSnap}
    (hMemLe : memSize ≤ 65536) (hAddrLt : (p0.add x).toNat < memSize) (hA0' : s'.a0 = x) :
    ∀ (s1 : AbsState), SatA lvl ret s1 s' →
    SatA lvl ret (tightenStore memSize p0 s1) s' := by

  intro s1 hS1
  unfold tightenStore
  by_cases hp0Lt : p0.toNat < memSize
  · simp only [hp0Lt, ↓reduceIte]
    have hA0LeMax : s'.a0.toNat ≤ maxBound → s'.a0.toNat ≤ memSize - 1 - p0.toNat := by
      intro hle
      have hNoW : (p0.add x).toNat = p0.toNat + x.toNat :=
        gl_toNat_add_of_lt (by rw [← hA0']; unfold glP maxBound at *; rw [Goldilocks.order]; omega)
      rw [hNoW, ← hA0'] at hAddrLt; omega
    have hSa : SatA lvl ret
        (match s1.a0 with
         | .iv l h => if l ≤ memSize - 1 - p0.toNat && memSize - 1 - p0.toNat ≤ maxBound
                      then { s1 with a0 := .iv l (min h (memSize - 1 - p0.toNat)) } else s1
         | _ => s1) s' := by
      cases ha0 : s1.a0 with
      | top | mh _ _ _ _ => exact hS1
      | iv l h =>
        dsimp only; split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hv := hS1.2.2.1; rw [ha0] at hv; dsimp only [SatV] at hv
          have hle := hA0LeMax (by omega)
          rcases hS1 with ⟨a1, a2, _, rest⟩
          exact ⟨a1, a2, ⟨hv.1, by omega, by omega⟩, rest⟩
        · exact hS1
    let sa := match s1.a0 with
      | .iv l h => if l ≤ memSize - 1 - p0.toNat && memSize - 1 - p0.toNat ≤ maxBound
                   then { s1 with a0 := .iv l (min h (memSize - 1 - p0.toNat)) } else s1
      | _ => s1
    have hSb : SatA lvl ret
        (if s1.a0Sum973 then
           match sa.m373, sa.m575, sa.idx with
           | .iv l373 _, .iv l575 h575, .iv lidx hidx =>
             if l373 < memSize then
               let max575 := memSize - 1 - l373
               let s' := if l575 ≤ max575 && max575 ≤ maxBound then { sa with m575 := .iv l575 (min h575 max575) } else sa
               if lidx ≤ max575 && max575 ≤ maxBound then { s' with idx := .iv lidx (min hidx max575) } else s'
             else sa
           | _, _, _ => sa
         else sa) s' := by
      by_cases h973 : s1.a0Sum973 = true
      · simp only [h973, ↓reduceIte]
        split
        all_goals try exact hSa
        rename_i l373 hh373 l575 hh575 lidx hhidx h373 h575 hidx
        by_cases hl373 : l373 < memSize
        · rw [ite_eq_left hl373]
          have hv373 := hSa.2.2.2.2.1 .s373; dsimp only [AbsState.getSlot, SlotId.toNat] at hv373; rw [h373] at hv373; dsimp only [SatV] at hv373
          have hv575 := hSa.2.2.2.2.1 .s575; dsimp only [AbsState.getSlot, SlotId.toNat] at hv575; rw [h575] at hv575; dsimp only [SatV] at hv575
          have hvIdx := hSa.1; rw [hidx] at hvIdx; dsimp only [SatV] at hvIdx
          have hA0Eq : s'.a0 = ((s'.mem0 575).add (s'.mem0 373)).add s'.idx :=
            hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h973
          have hSumNoW1 : ((s'.mem0 575).add (s'.mem0 373)).toNat = (s'.mem0 575).toNat + (s'.mem0 373).toNat :=
            gl_toNat_add_of_lt (by unfold glP maxBound at *; rw [Goldilocks.order]; omega)
          have hSumNoW2 : s'.a0.toNat = (s'.mem0 575).toNat + (s'.mem0 373).toNat + s'.idx.toNat := by
            rw [hA0Eq, gl_toNat_add_of_lt (by rw [hSumNoW1]; unfold glP maxBound at *; rw [Goldilocks.order]; omega), hSumNoW1]
          have hAddrNoW : (p0.add x).toNat = p0.toNat + s'.a0.toNat := by
            rw [← hA0']; exact gl_toNat_add_of_lt (by unfold glP maxBound at *; rw [Goldilocks.order]; omega)
          rw [hAddrNoW, hSumNoW2] at hAddrLt
          have h575Le : (s'.mem0 575).toNat ≤ memSize - 1 - l373 := by omega
          have hIdxLe : s'.idx.toNat ≤ memSize - 1 - l373 := by omega
          have hSa1 : SatA lvl ret
              (if l575 ≤ memSize - 1 - l373 && memSize - 1 - l373 ≤ maxBound then { sa with m575 := .iv l575 (min hh575 (memSize - 1 - l373)) } else sa) s' := by
            split_ifs with c1
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
              rcases hSa with ⟨a1, a2, a3, a4, ssl, rest⟩
              refine ⟨a1, a2, a3, a4, fun sl => ?_, rest⟩
              have hs := ssl sl
              cases sl <;> try exact hs
              dsimp only [AbsState.getSlot, SlotId.toNat, SatV]; omega
            · exact hSa
          by_cases c2 : (decide (lidx ≤ memSize - 1 - l373) && decide (memSize - 1 - l373 ≤ maxBound)) = true
          · rw [ite_eq_left c2]; simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
            rcases hSa1 with ⟨_, rest⟩
            exact ⟨⟨hvIdx.1, by omega, by omega⟩, rest⟩
          · rw [ite_eq_right c2]; exact hSa1
        · rw [ite_eq_right hl373]; exact hSa
      · rw [ite_eq_right h973]; exact hSa
    let sb := if s1.a0Sum973 then
      match sa.m373, sa.m575, sa.idx with
      | .iv l373 _, .iv l575 h575, .iv lidx hidx =>
        if l373 < memSize then
          let max575 := memSize - 1 - l373
          let s' := if l575 ≤ max575 && max575 ≤ maxBound then { sa with m575 := .iv l575 (min h575 max575) } else sa
          if lidx ≤ max575 && max575 ≤ maxBound then { s' with idx := .iv lidx (min hidx max575) } else s'
        else sa
      | _, _, _ => sa else sa
    have hSc : SatA lvl ret
        (match s1.a0Slot with
         | some sl => match sb.getSlot sl with
           | .iv ls hs => if ls ≤ memSize - 1 - p0.toNat && memSize - 1 - p0.toNat ≤ maxBound
                          then sb.setSlot sl (.iv ls (min hs (memSize - 1 - p0.toNat))) else sb
           | _ => sb
         | none => sb) s' := by
      cases hsl : s1.a0Slot with
      | none => exact hSb
      | some sl =>
        dsimp only
        cases hg : sb.getSlot sl with
        | top | mh _ _ _ _ => exact hSb
        | iv ls hs =>
          dsimp only; split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            have hvSl := hSb.2.2.2.2.1 sl; rw [hg] at hvSl; dsimp only [SatV] at hvSl
            have ha0Eq : s'.a0 = s'.mem0 sl.toNat := hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl hsl
            have hle := hA0LeMax (by rw [ha0Eq]; omega)
            rw [ha0Eq] at hle
            rcases hSb with ⟨a1, a2, a3, a4, ssl, rest⟩
            refine ⟨by cases sl <;> exact a1, by cases sl <;> exact a2, by cases sl <;> exact a3,
              by cases sl <;> exact a4, fun sl2 => ?_, ?_⟩
            · rw [AbsState.getSlot_setSlot]; split_ifs with hEq
              · subst hEq; exact ⟨hvSl.1, by omega, by omega⟩
              · exact ssl sl2
            · cases sl <;> exact rest
          · exact hSb
    let sc := match s1.a0Slot with
      | some sl => match sb.getSlot sl with
        | .iv ls hs => if ls ≤ memSize - 1 - p0.toNat && memSize - 1 - p0.toNat ≤ maxBound
                       then sb.setSlot sl (.iv ls (min hs (memSize - 1 - p0.toNat))) else sb
        | _ => sb
      | none => sb
    change SatA _ _ sc s' at hSc
    change SatA _ _ (if s1.a0IdxM1 then
      match sc.idx with
      | .iv li hi => if li ≤ (memSize - 1 - p0.toNat) + 1 && (memSize - 1 - p0.toNat) + 1 ≤ maxBound
          then { sc with idx := .iv li (min hi ((memSize - 1 - p0.toNat) + 1)) } else sc
      | _ => sc
    else sc) s'
    by_cases hM1 : s1.a0IdxM1 = true
    · rw [ite_eq_left hM1]
      cases hidx : sc.idx with
      | top | mh _ _ _ _ => exact hSc
      | iv li hi =>
        dsimp only; split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hvIdx := hSc.1; rw [hidx] at hvIdx; dsimp only [SatV] at hvIdx
          have hm1 := hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM1
          have hle := hA0LeMax (by omega)
          rcases hSc with ⟨_, rest⟩
          exact ⟨⟨hvIdx.1, by omega, by omega⟩, rest⟩
        · exact hSc
    · rw [ite_eq_right hM1]; exact hSc
  · simp only [hp0Lt, ↓reduceIte]; exact hS1

/-- `opMStoreE` (2, normal mode): stores `e0` to RAM (`p1 = 0` static slot or `p1 = 1` indexed write + tightening). -/
private theorem step_op2_storeE {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMStoreE) (hSt'Lt : s'.st < pt.size)
    (hNotSp0 : cert.levelOf s.st > 0 → a.sp ≠ .s0)
    (hSubWr : cert.levelOf s.st > 0 → pt[s.st]!.p1.toNat = 0 →
      pt[s.st]!.p0.toNat ≠ retSlotOfLvl (cert.levelOf s.st) ∧ hasSlotBit (cert.modMaskOf s.st) pt[s.st]!.p0.toNat = true)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hBranch :
      let p0 := pt[s.st]!.p0.toNat; let p1 := pt[s.st]!.p1.toNat; let nxt := pt[s.st]!.nxt
      let emit1 := fun (sout : AbsState) =>
        if (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then true
            else let (dlvl, dptag, dmmask) := cert.subInfo nxt
                 if dlvl != (cert.subInfo s.st).1 then false
                 else if (cert.subInfo s.st).1 > 0 then
                   subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                 else let (epD, phD, _) := cert.epochInfo nxt
                      let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                      if epD < epU then false else if epD == epU then
                        match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                      else true) = true
        then some (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then [] else [(nxt, sout, false)])
        else none
      (if p1 == 0 then
         match SlotId.ofNat? p0 with
         | none => emit1 a
         | some sl =>
           let ok570 := decide ((cert.subInfo s.st).1 > 0) || sl != .s570 ||
             match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
             | some pk => pk.kind != .m570Loop | none => true
           if !ok570 then none else emit1 (clearSlotRels (a.setSlot sl .top) sl)
       else if p1 != 1 then none
       else
         let addrV := addVal (.iv p0 p0) a.a0
         let (okWr, s1) :=
           if safeAddrVal addrV then (true, a)
           else if (cert.subInfo s.st).1 > 0 then (false, a)
           else if (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2.isSome then (false, a)
           else (true, havocAllSlots a)
         if !okWr then none
         else
           emit1 (tightenStore memSize pt[s.st]!.p0 s1)) = some outs)

    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨hAddrLt, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
  have hLvlLe5 : cert.levelOf s.st ≤ 5 := by
    cases stk with
    | nil => unfold StackOk at hStk; omega
    | cons f rest => have := hStk.2.1; have := hStk.2.2.1; omega
  dsimp only at hBranch
  cases hP10 : (pt[s.st]!.p1.toNat == 0)
  case true =>
    rw [hP10] at hBranch; simp only [↓reduceIte] at hBranch
    have hp10 : pt[s.st]!.p1.toNat = 0 := beq_iff_eq.mp hP10
    have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = pt[s.st]!.p0.toNat := by
      have h0 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hp10
      rw [h0, gl_zero_mul, gl_add_zero_right]
    have hMemNe : ∀ addr, addr ≠ pt[s.st]!.p0.toNat → s'.mem0 addr = s.mem0 addr := fun addr hne => by
      rw [hMem', hAddr]; simp [hne]
    have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
        hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
      fun hl addr _ hfa => hMemNe addr fun hEq => by subst hEq; rw [(hSubWr hl hp10).2] at hfa; cases hfa
    cases hSl : SlotId.ofNat? pt[s.st]!.p0.toNat with
    | none =>
      rw [hSl] at hBranch; dsimp only at hBranch
      have hSat' := satA_writeNonSlot hSat hIdx' hJ' hA0' hA1' hE0' hMemNe hSl
        (fun hl _ => (hSubWr hl hp10).1) (fun hl hsp0 => absurd hsp0 (hNotSp0 hl))
      have h570 : s'.mem0 570 = s.mem0 570 := hMemNe 570 (SlotId.ofNat?_eq_none hSl .s570)
      rw [← hSt'] at hBranch
      exact emit1_step_sound hSt'Lt hStk hSat' hBranch hOuts hSubM (mainIter_const hJ' h570)
    | some sl =>
      rw [hSl] at hBranch; dsimp only at hBranch
      have hSlNat : pt[s.st]!.p0.toNat = sl.toNat := (SlotId.ofNat?_eq_some hSl).symm
      cases hOk570 : !(decide ((cert.subInfo s.st).1 > 0) || sl != .s570 ||
          match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
          | some pk => pk.kind != .m570Loop | none => true)
      case true => rw [hOk570] at hBranch; cases hBranch
      rw [hOk570] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
      have hSat' := satA_writeSlot (vNew := .top) hSat hIdx' hJ' hA0' hA1' hE0'
        (fun addr hne => hMemNe addr (hSlNat ▸ hne)) trivial
        (fun hl => hSlNat ▸ (hSubWr hl hp10).1) (fun hl => entSlot_not_slotId hl hLvlLe5 sl)
      have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
          (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
          (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                                 (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
        intro hLvl0 pk hPk
        refine ⟨fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hJ']⟩, fun hKind => ⟨fun h => (nomatch h), fun _ => ?_⟩⟩
        have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
        have hNe570 : sl ≠ .s570 := by
          intro hEq; subst hEq
          simp only [hNotSub, decide_false, bne_self_eq_false, Bool.or_false, ↓reduceIte,
            hPk, hKind, Bool.not_false] at hOk570
          cases hOk570
        rw [hMemNe 570 (by rw [hSlNat]; exact fun heq => hNe570 (SlotId.toNat_inj heq.symm))]
      rw [← hSt'] at hBranch
      exact emit1_step_sound hSt'Lt hStk hSat' hBranch hOuts hSubM hMainIt
  case false =>
    rw [hP10] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
    cases hP11 : (pt[s.st]!.p1.toNat != 1)
    case true => rw [hP11] at hBranch; cases hBranch
    rw [hP11] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
    have hp11 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective (bne_eq_false_iff_eq.mp hP11)
    rw [hp11, gl_one_mul] at hAddrLt hMem'
    have hMemNe : ∀ addr, addr ≠ (pt[s.st]!.p0.add s.a0).toNat → s'.mem0 addr = s.mem0 addr := fun addr hne => by
      rw [hMem']; simp [hne]
    have hTighten := step_tighten (lvl := cert.levelOf s.st) (ret := stk.head?.map Frame.retSt) spec.hMemLe hAddrLt hA0'

    cases hSafe : safeAddrVal (addVal (.iv pt[s.st]!.p0.toNat pt[s.st]!.p0.toNat) a.a0)
    case true =>
      rw [hSafe] at hBranch; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBranch
      have hp0B : pt[s.st]!.p0.toNat ≤ maxBound := addVal_iv_safe_bound hSafe
      have hDisj : slotBitOfNat? (pt[s.st]!.p0.add s.a0).toNat = none :=
        safeAddrVal_disjoint_satV hSafe (satV_add ⟨le_refl _, le_refl _, hp0B⟩ hSat.2.2.1)
      obtain ⟨hNonSl, hHasF, hNotSlot, hNe570⟩ := slotBitOfNat?_none_props hDisj
      have hSat1 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s' :=
        satA_writeNonSlot hSat hIdx' hJ' hA0' hA1' hE0' hMemNe hNonSl
          (fun hl _ => (hNotSlot (cert.levelOf s.st) hl hLvlLe5).1)
          (fun hl _ => (hNotSlot (cert.levelOf s.st) hl hLvlLe5).2)
      have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
          hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
        fun _ addr hSome _ => hMemNe addr fun hEq => by rw [hEq, hDisj] at hSome; cases hSome
      rw [← hSt'] at hBranch
      exact emit1_step_sound hSt'Lt hStk (hTighten a hSat1) hBranch hOuts hSubM
        (mainIter_const hJ' (hMemNe 570 hNe570.symm))
    case false =>
      rw [hSafe] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
      by_cases hSub : (cert.subInfo s.st).1 > 0
      · simp only [hSub, ↓reduceIte, Bool.not_false] at hBranch; cases hBranch
      have hLvl0 : cert.levelOf s.st = 0 := by
        unfold DagPushCert.levelOf; omega
      have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
      cases stk with
      | cons f rest => unfold StackOk at hStk; omega
      | nil =>
        cases hPk : (cert.epochInfo s.st).2.2 with
        | some pk =>
          simp only [hNotSub, ↓reduceIte, hPk, Option.isSome_some] at hBranch; simp at hBranch
        | none =>
          have hchoice :
              (if (cert.subInfo s.st).1 > 0 then (false, a)
               else if (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2.isSome
                    then (false, a) else (true, havocAllSlots a)) = (true, havocAllSlots a) := by
            simp [hNotSub, hPk]
          rw [hchoice] at hBranch
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBranch
          have hSat1 : SatA (cert.levelOf s.st) none (havocAllSlots a) s' := by
            rw [hLvl0]; exact satA_havocAllSlots (hLvl0 ▸ hSat) hIdx' hJ' hA0' hA1'
          have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
              (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
              (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                                     (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) :=
            fun _ _ hpk' => by rw [hPk] at hpk'; cases hpk'
          rw [← hSt'] at hBranch
          exact emit1_step_sound hSt'Lt hStk (hTighten (havocAllSlots a) hSat1) hBranch hOuts
            (fun hl => absurd hLvl0 (by omega)) hMainIt

/-- `opMHorner` (7): two-edge step (`j = 0 → nxt`, `j ≠ 0 → u` with `j - 1`), forbidden inside `.jLoop`. -/
private theorem step_op7_horner {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMHorner) (hNotSp1 : cert.levelOf s.st > 0 → a.sp ≠ .s1)
    (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hBranch :
      let nxt := pt[s.st]!.nxt
      let okEdge := fun (dst : ℕ) =>
        if decide (dst ≥ pt.size) || dst == cert.rejectSt then true
        else let (dlvl, dptag, dmmask) := cert.subInfo dst
             if dlvl != (cert.subInfo s.st).1 then false
             else if (cert.subInfo s.st).1 > 0 then
               subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
             else let (epD, phD, _) := cert.epochInfo dst
                  let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                  if epD < epU then false else if epD == epU then
                    match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                  else true
      let okH := decide ((cert.subInfo s.st).1 > 0) ||
        match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
        | some pk => pk.kind != .jLoop | none => true
      (if !okH then none
       else
         let sLoop := { a with
           e568 := false, diff568 := false,
           j := match a.j with | .iv _ hj => if hj ≤ maxBound then .iv 0 hj else .top | _ => .top,
           a0EqJ := false, a0EqJP1 := false, jEq570 := false }
         let sNxt := { a with
           e568 := false, diff568 := false, j := .iv 0 0,
           a0EqJ := false, a0EqJP1 := false, jEq570 := false }
         if okEdge s.st && okEdge nxt then
           let l1 := if decide (s.st ≥ pt.size) || s.st == cert.rejectSt then [] else [(s.st, sLoop, false)]
           let l2 := if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then [] else [(nxt, sNxt, false)]
           some (l1 ++ l2)
         else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨_, hIdx', hA0', hA1', hMem', hJCase⟩ := hStep
  dsimp only at hBranch
  cases hOkH : !(decide ((cert.subInfo s.st).1 > 0) ||
      match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
      | some pk => pk.kind != .jLoop | none => true)
  case true => rw [hOkH] at hBranch; cases hBranch
  rw [hOkH] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
  have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
      (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
      (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                             (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
    intro hLvl0 pk hPk
    have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
    refine ⟨fun hKind => ?_, fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hMem']⟩⟩
    exfalso; simp only [hNotSub, decide_false, ↓reduceIte, hPk, hKind, bne_self_eq_false] at hOkH
    cases hOkH
  have hSatBase : ∀ (jV : ValDom), SatV jV s'.j →
      SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        { a with e568 := false, diff568 := false, j := jV, a0EqJ := false, a0EqJP1 := false, jEq570 := false } s' := by
    intro jV hjV
    rcases hSat with ⟨s1, _, s3, s4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      _, _, _, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
    unfold SatA; simp only [hIdx', hA0', hA1', hMem']
    exact ⟨s1, hjV, s3, s4, ssl, fun h => (nomatch h), fun h => (nomatch h), b3, b4, b5, b6, b7, b8,
      b9, b10, b11, b12, b13, fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b17,
      o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3,
      fun hl r hr => ⟨(hsp hl r hr).1, fun h1 => absurd h1 (hNotSp1 hl), (hsp hl r hr).2.2⟩⟩
  have hPair : ∀ (b : Bool) (x : List (ℕ × AbsState × Bool)),
      (if b = true then some x else none) = some outs → b = true ∧ x = outs := by
    intro b x hr; cases b; cases hr; exact ⟨rfl, Option.some.inj hr⟩
  obtain ⟨hOkE, hOutEq⟩ := hPair _ _ hBranch
  subst hOutEq
  simp only [Bool.and_eq_true] at hOkE
  rcases hJCase with ⟨_, hSt', hJ'⟩ | ⟨hJNe, hSt', hJ'⟩
  · refine okEdge_step_sound hSt'Lt hStk (hSatBase (.iv 0 0) (by rw [hJ']; exact ⟨le_refl _, le_refl _, by decide⟩))
      (hSt' ▸ hOkE.2) (fun hNeRej => ?_) (fun _ _ _ _ => by rw [hMem']) hMainIt
    have hF : (decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    rw [hSt']; exact hOuts _ (List.mem_append_right _ (by rw [hF]; exact List.mem_singleton.mpr rfl))
  · have hjLoop : SatV (match a.j with | .iv _ hj => if hj ≤ maxBound then .iv 0 hj else .top | _ => .top) s'.j := by
      cases hj : a.j with
      | top | mh _ _ _ _ => trivial
      | iv lj hj' =>
        dsimp only; split_ifs with hb
        · have hv := hSat.2.1; rw [hj] at hv; dsimp only [SatV] at hv
          rw [hJ']; dsimp only [SatV]; rw [gl_sub_one_toNat hJNe]; exact ⟨Nat.zero_le _, by omega, hb⟩
        · trivial
    refine okEdge_step_sound hSt'Lt hStk (hSatBase _ hjLoop)
      (hSt' ▸ hOkE.1) (fun hNeRej => ?_) (fun _ _ _ _ => by rw [hMem']) hMainIt
    have hF : (decide (s.st ≥ pt.size) || s.st == cert.rejectSt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    rw [hSt']; exact hOuts _ (List.mem_append_left _ (by rw [hF]; exact List.mem_singleton.mpr rfl))

/-- `opMBrEq` (11): conditional branch refining `sT` (taken) and `sF` (not-taken). -/
private theorem step_op11_brEq {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMBrEq) (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hBranch :
      let p1 := pt[s.st]!.p1.toNat; let p2 := pt[s.st]!.p2.toNat; let nxt := pt[s.st]!.nxt
      let okEdge := fun (dst : ℕ) =>
        if decide (dst ≥ pt.size) || dst == cert.rejectSt then true
        else let (dlvl, dptag, dmmask) := cert.subInfo dst
             if dlvl != (cert.subInfo s.st).1 then false
             else if (cert.subInfo s.st).1 > 0 then
               subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
             else let (epD, phD, _) := cert.epochInfo dst
                  let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                  if epD < epU then false else if epD == epU then
                    match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                  else true
      let sT0 := if p1 ≤ maxBound then { a with a0 := .iv p1 p1 } else a
      let (deadT, sT1) :=
        if a.a0Diff575 && p1 == 0 then
          match sT0.m575, sT0.idx with
          | .iv l1 h1, .iv l2 h2 =>
            let lo := max l1 l2; let hi := min h1 h2
            if lo > hi then (true, sT0)
            else if hi ≤ maxBound then (false, { sT0 with m575 := .iv lo hi, idx := .iv lo hi })
            else (false, sT0)
          | _, _ => (false, sT0)
        else (false, sT0)
      let sT2 := if a.a0Div595 && p1 == 0 && a.nz595 then { sT1 with m595 := .iv 1 255 } else sT1
      let sT3 :=
        if a.a0Slot == some .s570 && p1 == 3 && a.rel561 == .r_i0 then { sT2 with rel561 := .r_p3 }
        else if a.a0Slot == some .s589 && p1 ≤ 6 && a.rel561 == .r0 then { sT2 with m561 := .iv 0 (3 * p1), rel561 := .none }
        else sT2
      let sT4 := if a.a0Slot == some .s575 && p1 == 4 && a.rel374 == .s_i1 then { sT3 with rel374 := .s_p4 } else sT3
      let sT := if a.a0Slot == some .s571 && p1 ≤ maxBound then { sT4 with m571 := .iv p1 p1 } else sT4
      let sF0 := if p1 == 0 then { a with a0Nz := true } else a
      let sF1 :=
        if a.a0diff568 && p1 == 0 && (a.ord567 == .le || a.ord567 == .lt) then
          match sF0.m568, sF0.m567 with
          | .iv _ h68, .iv l67 h67 =>
            if 1 ≤ h68 && l67 ≤ h68 - 1 && h68 ≤ maxBound then { sF0 with ord567 := .lt, m567 := .iv l67 (min h67 (h68 - 1)) }
            else { sF0 with ord567 := .lt }
          | _, _ => { sF0 with ord567 := .lt }
        else sF0
      let sF :=
        match sF1.a0 with
        | .iv la ha =>
          if 1 ≤ p1 && p1 ≤ maxBound && ha == p1 then
            let dec := if a.a0Slot == some .s383 && a.ev383 && 2 ≤ p1 && p1 % 2 == 0 then 2 else 1
            let sFa := if la ≤ p1 - dec then { sF1 with a0 := .iv la (p1 - dec) } else sF1
            let sFb :=
              if a.a0EqJ then
                match sFa.j with
                | .iv lj hj => if hj == p1 && lj ≤ p1 - dec then { sFa with j := .iv lj (p1 - dec) } else sFa
                | _ => sFa
              else sFa
            match a.a0Slot with
            | some sl =>
              match sFb.getSlot sl with
              | .iv ls hs => if hs == p1 && ls ≤ p1 - dec then sFb.setSlot sl (.iv ls (p1 - dec)) else sFb
              | _ => sFb
            | none => sFb
          else sF1
        | _ => sF1
      let okT := deadT || okEdge p2
      let okF := okEdge nxt
      (if okT && okF then
         let lT := if deadT || decide (p2 ≥ pt.size) || p2 == cert.rejectSt then [] else [(p2, sT, false)]
         let lF := if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then [] else [(nxt, sF, false)]
         some (lT ++ lF)
       else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  unfold FsmScalarStep at hStep; rw [hOp] at hStep; dsimp only at hStep
  obtain ⟨hIdx', hJ', hA0', hA1', hE0', hMem', hBr⟩ := hStep
  have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s' := by
    rcases hSat with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
    unfold SatA; simp only [hIdx', hJ', hA0', hA1', hE0', hMem']
    exact ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
      b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  have hPair : ∀ (b : Bool) (x : List (ℕ × AbsState × Bool)),
      (if b = true then some x else none) = some outs → b = true ∧ x = outs := by
    intro b x hr; cases b; cases hr; exact ⟨rfl, Option.some.inj hr⟩
  obtain ⟨hOkTF, hOutEq⟩ := hPair _ _ hBranch
  subst hOutEq
  have hOkTF := Bool.and_eq_true _ _ |>.mp hOkTF
  rcases hBr with ⟨hEqA0, hSt'⟩ | ⟨hNeA0, hSt'⟩
  · -- Taken branch (`s.a0 = e.p1`, `s'.st = e.p2.toNat`)
    let p1 := pt[s.st]!.p1.toNat
    have hSatT0 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if p1 ≤ maxBound then { a with a0 := .iv p1 p1 } else a) s' := by
      split_ifs with hb
      · rcases hSat' with ⟨a1, a2, _, rest⟩
        exact ⟨a1, a2, ⟨by rw [hA0', hEqA0], by rw [hA0', hEqA0], hb⟩, rest⟩
      · exact hSat'
    let sT0 := if p1 ≤ maxBound then { a with a0 := .iv p1 p1 } else a
    have hDeadAndT1 :
        (if a.a0Diff575 && p1 == 0 then
           match sT0.m575, sT0.idx with
           | .iv l1 h1, .iv l2 h2 =>
             let lo := max l1 l2; let hi := min h1 h2
             if lo > hi then (true, sT0)
             else if hi ≤ maxBound then (false, { sT0 with m575 := .iv lo hi, idx := .iv lo hi })
             else (false, sT0)
           | _, _ => (false, sT0)
         else (false, sT0)).1 = false ∧
        SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          (if a.a0Diff575 && p1 == 0 then
             match sT0.m575, sT0.idx with
             | .iv l1 h1, .iv l2 h2 =>
               let lo := max l1 l2; let hi := min h1 h2
               if lo > hi then (true, sT0)
               else if hi ≤ maxBound then (false, { sT0 with m575 := .iv lo hi, idx := .iv lo hi })
               else (false, sT0)
             | _, _ => (false, sT0)
           else (false, sT0)).2 s' := by
      by_cases hd5 : (a.a0Diff575 && p1 == 0) = true
      · simp only [hd5, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hd5
        have hA0Zero : s.a0 = Goldilocks.zero := hEqA0.trans (Goldilocks.toNat_injective hd5.2)
        have h575Idx : s'.mem0 575 = s'.idx := by
          rw [hMem', hIdx']; exact (hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd5.1).mp hA0Zero
        split
        all_goals try exact ⟨rfl, hSatT0⟩
        rename_i l1 h1 l2 h2 hh1 hh2
        have hv1 := hSatT0.2.2.2.2.1 .s575; dsimp only [AbsState.getSlot, SlotId.toNat] at hv1; erw [hh1] at hv1; dsimp only [SatV] at hv1
        have hv2 := hSatT0.1; erw [hh2] at hv2; dsimp only [SatV] at hv2
        have hNotGt : ¬ max l1 l2 > min h1 h2 := by rw [h575Idx] at hv1; omega
        simp only [hNotGt, ↓reduceIte]
        split_ifs with hb
        · refine ⟨rfl, ?_⟩
          rcases hSatT0 with ⟨_, a2, a3, a4, ssl, rest⟩
          refine ⟨⟨by rw [h575Idx] at hv1; omega, by rw [h575Idx] at hv1; omega, hb⟩, a2, a3, a4,
            fun sl => ?_, rest⟩
          have h := ssl sl; cases sl <;> first | exact h | (dsimp only [AbsState.getSlot, SlotId.toNat, SatV]; exact ⟨by rw [h575Idx] at hv1 ⊢; omega, by rw [h575Idx] at hv1 ⊢; omega, hb⟩)
        · exact ⟨rfl, hSatT0⟩
      · rw [ite_eq_right hd5]; exact ⟨rfl, hSatT0⟩
    let pair1 := if a.a0Diff575 && p1 == 0 then
      match sT0.m575, sT0.idx with
      | .iv l1 h1, .iv l2 h2 =>
        let lo := max l1 l2; let hi := min h1 h2
        if lo > hi then (true, sT0)
        else if hi ≤ maxBound then (false, { sT0 with m575 := .iv lo hi, idx := .iv lo hi })
        else (false, sT0)
      | _, _ => (false, sT0) else (false, sT0)
    have hDeadF : pair1.1 = false := hDeadAndT1.1
    have hSatT1 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) pair1.2 s' := hDeadAndT1.2
    have hSatT2 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if a.a0Div595 && p1 == 0 && a.nz595 then { pair1.2 with m595 := .iv 1 255 } else pair1.2) s' := by
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hdiv := hSat.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.1.1
        have hnz := hSat.2.2.2.2.2.2.2.2.2.2.1 hc.2
        have h0 : s.a0.toNat = 0 := by rw [hEqA0]; exact hc.1.2
        have hPos : 1 ≤ (s.mem0 595).toNat := by
          by_contra hlt; exact hnz (Goldilocks.toNat_injective (by rw [gl_toNat_zero]; omega))
        rcases hSatT1 with ⟨a1, a2, a3, a4, ssl, rest⟩
        exact ⟨a1, a2, a3, a4, fun sl => by have h := ssl sl; cases sl <;>
          first | exact h | (dsimp only [AbsState.getSlot, SlotId.toNat, SatV]; exact ⟨by rw [hMem']; omega, by rw [hMem']; omega, by decide⟩), rest⟩
      · exact hSatT1
    let sT2 := if a.a0Div595 && p1 == 0 && a.nz595 then { pair1.2 with m595 := .iv 1 255 } else pair1.2
    have hSatT3 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if a.a0Slot == some .s570 && p1 == 3 && a.rel561 == .r_i0 then { sT2 with rel561 := .r_p3 }
         else if a.a0Slot == some .s589 && p1 ≤ 6 && a.rel561 == .r0 then { sT2 with m561 := .iv 0 (3 * p1), rel561 := .none }
         else sT2) s' := by
      split_ifs with c1 c2
      · simp only [Bool.and_eq_true, beq_iff_eq] at c1
        have ha70 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s570 c1.1.1
        have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2
        have h70Eq : (s.mem0 570).toNat = 3 := by erw [← ha70, hEqA0]; exact c1.1.2
        rcases hSatT2 with ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
        exact ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, fun h => (nomatch h), fun h => (nomatch h),
          fun h => (nomatch h), fun _ => by rw [hMem']; omega, fun h => (nomatch h), fun h => (nomatch h), rest⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c2
        have ha89 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s589 c2.1.1
        have hr := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c2.2
        have h89Eq : (s.mem0 589).toNat = p1 := by erw [← ha89, hEqA0]
        rcases hSatT2 with ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, _, _, _, _, _, _, rest⟩
        exact ⟨a1, a2, a3, a4, fun sl => by have h := ssl sl; cases sl <;>
          first | exact h | (dsimp only [AbsState.getSlot, SlotId.toNat, SatV]; exact ⟨Nat.zero_le _, by rw [hMem']; omega, by unfold maxBound; omega⟩),
          b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, o1, o2a, o2b,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun h => (nomatch h), fun h => (nomatch h), rest⟩
      · exact hSatT2
    let sT3 := if a.a0Slot == some .s570 && p1 == 3 && a.rel561 == .r_i0 then { sT2 with rel561 := .r_p3 }
      else if a.a0Slot == some .s589 && p1 ≤ 6 && a.rel561 == .r0 then { sT2 with m561 := .iv 0 (3 * p1), rel561 := .none }
      else sT2
    have hSatT4 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if a.a0Slot == some .s575 && p1 == 4 && a.rel374 == .s_i1 then { sT3 with rel374 := .s_p4 } else sT3) s' := by
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have ha75 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s575 hc.1.1
        have hu := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2
        have h75Eq : (s.mem0 575).toNat = 4 := by erw [← ha75, hEqA0]; exact hc.1.2
        rcases hSatT3 with ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, _, _, _, _, rest⟩
        exact ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun _ => by rw [hMem']; omega, rest⟩
      · exact hSatT3
    let sT4 := if a.a0Slot == some .s575 && p1 == 4 && a.rel374 == .s_i1 then { sT3 with rel374 := .s_p4 } else sT3
    have hSatT : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if a.a0Slot == some .s571 && p1 ≤ maxBound then { sT4 with m571 := .iv p1 p1 } else sT4) s' := by
      split_ifs with hc
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have ha71 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s571 hc.1
        rcases hSatT4 with ⟨a1, a2, a3, a4, ssl, rest⟩
        exact ⟨a1, a2, a3, a4, fun sl => by have h := ssl sl; cases sl <;>
          first | exact h | (dsimp only [AbsState.getSlot, SlotId.toNat, SatV]; exact ⟨by erw [hMem', ← ha71, hEqA0], by erw [hMem', ← ha71, hEqA0], hc.2⟩), rest⟩
      · exact hSatT4
    have hOkT := (Bool.or_eq_true _ _ |>.mp hOkTF.1).resolve_left (by change pair1.1 ≠ true; rw [hDeadF]; decide)
    refine okEdge_step_sound hSt'Lt hStk hSatT (hSt' ▸ hOkT) (fun hNeRej => ?_)
      (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem']))
    have hF : (pair1.1 || decide (pt[s.st]!.p2.toNat ≥ pt.size) || pt[s.st]!.p2.toNat == cert.rejectSt) = false := by
      rw [hDeadF]; simp only [Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    rw [hSt']; exact hOuts _ (List.mem_append_left _ (by erw [hF]; exact List.mem_singleton.mpr rfl))
  · -- Not-taken branch (`s.a0 ≠ e.p1`, `s'.st = e.nxt`)
    let p1 := pt[s.st]!.p1.toNat
    have hNeNat : s'.a0.toNat ≠ p1 := fun heq => hNeA0 (Goldilocks.toNat_injective (by rw [← hA0']; exact heq))
    have hSatF0 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if p1 == 0 then { a with a0Nz := true } else a) s' := by
      split_ifs with hp10
      · have hp1z : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective (beq_iff_eq.mp hp10)
        rcases hSat' with ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, _, rest⟩
        exact ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, fun _ => by rw [hA0', ← hp1z]; exact hNeA0, rest⟩
      · exact hSat'
    let sF0 := if p1 == 0 then { a with a0Nz := true } else a
    have hSatF1 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (if a.a0diff568 && p1 == 0 && (a.ord567 == .le || a.ord567 == .lt) then
           match sF0.m568, sF0.m567 with
           | .iv _ h68, .iv l67 h67 =>
             if 1 ≤ h68 && l67 ≤ h68 - 1 && h68 ≤ maxBound then { sF0 with ord567 := .lt, m567 := .iv l67 (min h67 (h68 - 1)) }
             else { sF0 with ord567 := .lt }
           | _, _ => { sF0 with ord567 := .lt }
         else sF0) s' := by
      split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        have hp1z : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hc.1.2
        have hne68 : s'.mem0 568 ≠ s'.mem0 567 := by
          rw [hMem']; intro hEq; exact hNeA0 (hp1z ▸ (hSat.2.2.2.2.2.2.2.1 hc.1.1).mpr hEq)
        have hle67 : (s'.mem0 567).toNat ≤ (s'.mem0 568).toNat := by
          rw [hMem']; rcases hc.2 with hle | hlt
          · exact hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hle
          · exact Nat.le_of_lt (hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlt)
        have hlt67 : (s'.mem0 567).toNat < (s'.mem0 568).toNat := by
          have hneN : (s'.mem0 568).toNat ≠ (s'.mem0 567).toNat := fun h => hne68 (Goldilocks.toNat_injective h)
          omega
        have hSetLt : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) { sF0 with ord567 := .lt } s' := by
          rcases hSatF0 with ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
            b14, b15, b16, b17, o1, _, _, rest⟩
          exact ⟨a1, a2, a3, a4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
            b14, b15, b16, b17, o1, fun h => (nomatch h), fun _ => hlt67, rest⟩
        split
        all_goals try exact hSetLt
        rename_i l68 hh68 l67 hh67 h68 h67
        split_ifs with hb
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have hv68 := hSatF0.2.2.2.2.1 .s568; dsimp only [AbsState.getSlot, SlotId.toNat] at hv68; erw [h68] at hv68; dsimp only [SatV] at hv68
          have hv67 := hSatF0.2.2.2.2.1 .s567; dsimp only [AbsState.getSlot, SlotId.toNat] at hv67; erw [h67] at hv67; dsimp only [SatV] at hv67
          rcases hSetLt with ⟨a1, a2, a3, a4, ssl, rest⟩
          exact ⟨a1, a2, a3, a4, fun sl => by have h := ssl sl; cases sl <;>
            first | exact h | (dsimp only [AbsState.getSlot, SlotId.toNat, SatV]; exact ⟨hv67.1, by omega, by omega⟩), rest⟩
        · exact hSetLt
      · exact hSatF0
    let sF1 := if a.a0diff568 && p1 == 0 && (a.ord567 == .le || a.ord567 == .lt) then
      match sF0.m568, sF0.m567 with
      | .iv _ h68, .iv l67 h67 =>
        if 1 ≤ h68 && l67 ≤ h68 - 1 && h68 ≤ maxBound then { sF0 with ord567 := .lt, m567 := .iv l67 (min h67 (h68 - 1)) }
        else { sF0 with ord567 := .lt }
      | _, _ => { sF0 with ord567 := .lt } else sF0
    have hSatF : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
        (match sF1.a0 with
         | .iv la ha =>
           if 1 ≤ p1 && p1 ≤ maxBound && ha == p1 then
             let dec := if a.a0Slot == some .s383 && a.ev383 && 2 ≤ p1 && p1 % 2 == 0 then 2 else 1
             let sFa := if la ≤ p1 - dec then { sF1 with a0 := .iv la (p1 - dec) } else sF1
             let sFb :=
               if a.a0EqJ then
                 match sFa.j with
                 | .iv lj hj => if hj == p1 && lj ≤ p1 - dec then { sFa with j := .iv lj (p1 - dec) } else sFa
                 | _ => sFa
               else sFa
             match a.a0Slot with
             | some sl =>
               match sFb.getSlot sl with
               | .iv ls hs => if hs == p1 && ls ≤ p1 - dec then sFb.setSlot sl (.iv ls (p1 - dec)) else sFb
               | _ => sFb
             | none => sFb
           else sF1
         | _ => sF1) s' := by
      cases ha0 : sF1.a0 with
      | top | mh _ _ _ _ => exact hSatF1
      | iv la ha =>
        dsimp only; split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          have hv0 := hSatF1.2.2.1; rw [ha0] at hv0; dsimp only [SatV] at hv0
          let dec := if a.a0Slot == some .s383 && a.ev383 && 2 ≤ p1 && p1 % 2 == 0 then 2 else 1
          have hA0Le : s'.a0.toNat ≤ p1 - dec := by
            dsimp only [dec]; split_ifs with hev
            · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
              have ha383 := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .s383 hev.1.1.1
              have hev383 := hSat.2.2.2.2.2.2.2.2.1 hev.1.1.2
              dsimp only [SlotId.toNat] at ha383; rw [hA0', ha383] at hNeNat hv0 ⊢; omega
            · omega
          have hSa : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
              (if la ≤ p1 - dec then { sF1 with a0 := .iv la (p1 - dec) } else sF1) s' := by
            split_ifs with hl
            · rcases hSatF1 with ⟨a1, a2, _, rest⟩
              exact ⟨a1, a2, ⟨hv0.1, hA0Le, by omega⟩, rest⟩
            · exact hSatF1
          let sFa := if la ≤ p1 - dec then { sF1 with a0 := .iv la (p1 - dec) } else sF1
          have hSb : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
              (if a.a0EqJ then
                 match sFa.j with
                 | .iv lj hj => if hj == p1 && lj ≤ p1 - dec then { sFa with j := .iv lj (p1 - dec) } else sFa
                 | _ => sFa
               else sFa) s' := by
            by_cases hjEq : a.a0EqJ = true
            · simp only [hjEq, ↓reduceIte]
              have hjeq := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hjEq
              cases hj : sFa.j with
              | top | mh _ _ _ _ => exact hSa
              | iv lj hj' =>
                dsimp only; split_ifs with hjc
                · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hjc
                  have hvj := hSa.2.1; rw [hj] at hvj; dsimp only [SatV] at hvj
                  rcases hSa with ⟨a1, _, rest⟩
                  exact ⟨a1, ⟨hvj.1, by rw [hJ', ← hjeq, ← hA0']; exact hA0Le, by omega⟩, rest⟩
                · exact hSa
            · rw [ite_eq_right hjEq]; exact hSa
          let sFb := if a.a0EqJ then
            match sFa.j with
            | .iv lj hj => if hj == p1 && lj ≤ p1 - dec then { sFa with j := .iv lj (p1 - dec) } else sFa
            | _ => sFa else sFa
          change SatA _ _ (match a.a0Slot with
            | some sl =>
              match sFb.getSlot sl with
              | .iv ls hs => if hs == p1 && ls ≤ p1 - dec then sFb.setSlot sl (.iv ls (p1 - dec)) else sFb
              | _ => sFb
            | none => sFb) s'
          cases hsl : a.a0Slot with
          | none => exact hSb
          | some sl =>
            dsimp only
            have haSl := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl hsl
            cases hg : sFb.getSlot sl with
            | top | mh _ _ _ _ => exact hSb
            | iv ls hs =>
              dsimp only; split_ifs with hsc
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
                have hvsl := hSb.2.2.2.2.1 sl; rw [hg] at hvsl; dsimp only [SatV] at hvsl
                rcases hSb with ⟨a1, a2, a3, a4, ssl, rest⟩
                refine ⟨by cases sl <;> exact a1, by cases sl <;> exact a2, by cases sl <;> exact a3,
                  by cases sl <;> exact a4, fun sl2 => ?_, by cases sl <;> exact rest⟩
                rw [AbsState.getSlot_setSlot]; split_ifs with hEq
                · subst hEq; exact ⟨hvsl.1, by rw [hMem', ← haSl, ← hA0']; exact hA0Le, by omega⟩
                · exact ssl sl2
              · exact hSb
        · exact hSatF1
    refine okEdge_step_sound hSt'Lt hStk hSatF (hSt' ▸ hOkTF.2) (fun hNeRej => ?_)
      (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem']))
    have hF : (decide (pt[s.st]!.nxt ≥ pt.size) || pt[s.st]!.nxt == cert.rejectSt) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    rw [hSt']; exact hOuts _ (List.mem_append_right _ (by erw [hF]; exact List.mem_singleton.mpr rfl))

/-- `opMrkLeafR0Even` (12) / `opMrkLeafR0Odd` (13): safe non-slot Merkle leaf write + `j/a0` increment. -/
private theorem step_op12_13_mrkLeaf {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {a : AbsState} {s s' : FsmSnap} {outs : List (ℕ × AbsState × Bool)}
    (hOp : pt[s.st]!.op = opMrkLeafR0Even ∨ pt[s.st]!.op = opMrkLeafR0Odd)
    (hNotSp1 : cert.levelOf s.st > 0 → a.sp ≠ .s1)
    (hSt'Lt : s'.st < pt.size)
    (hSat : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s)
    (hStk : StackOk spec stk (cert.levelOf s.st) (cert.modMaskOf s.st) (cert.postTagOf s.st) s)
    (hBranch :
      let op := pt[s.st]!.op; let p0 := pt[s.st]!.p0.toNat; let p1 := pt[s.st]!.p1.toNat; let nxt := pt[s.st]!.nxt
      let okL := decide ((cert.subInfo s.st).1 > 0) ||
        match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
        | some pk => pk.kind != .jLoop | none => true
      (if !okL || p1 != 1 || !safeAddrVal (addVal (.iv p0 p0) a.a0) then none
       else
         let s1 := clearA0Rels { a with j := addVal a.j (.iv 1 1), jEq570 := false, a0 := addVal a.a0 (.iv 1 1) }
         let s2 := { s1 with
           a0Le569 := match a.a0Le569 with
             | some k => if k < 16 && (match a.m571 with | .iv _ h71 => decide (16 * h71 + k + 1 ≤ maxBound) | _ => false)
                         then some (k + 1) else none
             | none => none,
           a1 := if op == opMrkLeafR0Even then .top else s1.a1,
           a1Div595 := if op == opMrkLeafR0Even then false else s1.a1Div595,
           a1Eq373 := if op == opMrkLeafR0Even then false else s1.a1Eq373,
           e568 := if op == opMrkLeafR0Odd then false else s1.e568,
           diff568 := if op == opMrkLeafR0Odd then false else s1.diff568 }
         if (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then true
             else let (dlvl, dptag, dmmask) := cert.subInfo nxt
                  if dlvl != (cert.subInfo s.st).1 then false
                  else if (cert.subInfo s.st).1 > 0 then
                    subMask dmmask (cert.subInfo s.st).2.2 && ((cert.subInfo s.st).2.1 == .none || dptag == (cert.subInfo s.st).2.1)
                  else let (epD, phD, _) := cert.epochInfo nxt
                       let (epU, phU, pkU?) := if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st
                       if epD < epU then false else if epD == epU then
                         match pkU? with | some pk => (match pk.kind with | .single => true | .jLoop | .m570Loop => false || phU ≤ phD) | none => true
                       else true) = true
         then some (if decide (nxt ≥ pt.size) || nxt == cert.rejectSt then [] else [(nxt, s2, false)])
         else none) = some outs)
    (hOuts : ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' := by
  have hLvlLe5 : cert.levelOf s.st ≤ 5 := by
    cases stk with | nil => unfold StackOk at hStk; omega | cons f _ => have := hStk.2.1; have := hStk.2.2.1; omega
  dsimp only at hBranch
  cases hBad :
      (!(decide ((cert.subInfo s.st).1 > 0) ||
          match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
          | some pk => pk.kind != .jLoop | none => true) ||
       pt[s.st]!.p1.toNat != 1 || !safeAddrVal (addVal (.iv pt[s.st]!.p0.toNat pt[s.st]!.p0.toNat) a.a0))
  case true => rw [hBad] at hBranch; cases hBranch
  rw [hBad] at hBranch; simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hBad
  obtain ⟨⟨hOkL, hp1⟩, hSafe⟩ := hBad
  have hp11 : pt[s.st]!.p1 = Goldilocks.one := Goldilocks.toNat_injective hp1
  have hp0B : pt[s.st]!.p0.toNat ≤ maxBound := addVal_iv_safe_bound hSafe
  have hDisj : slotBitOfNat? (pt[s.st]!.p0.add s.a0).toNat = none :=
    safeAddrVal_disjoint_satV hSafe (satV_add ⟨le_refl _, le_refl _, hp0B⟩ hSat.2.2.1)
  obtain ⟨hNonSl, _, hNotSlot, hNe570⟩ := slotBitOfNat?_none_props hDisj
  have hUnpack : s'.st = pt[s.st]!.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j.add Goldilocks.one ∧
      s'.a0 = s.a0.add Goldilocks.one ∧
      (pt[s.st]!.op = opMrkLeafR0Even → s'.e0 = s.e0) ∧
      (pt[s.st]!.op = opMrkLeafR0Odd → s'.a1 = s.a1) ∧
      (∀ addr, addr ≠ (pt[s.st]!.p0.add s.a0).toNat → s'.mem0 addr = s.mem0 addr) := by
    rcases hOp with h12 | h13
    · unfold FsmScalarStep at hStep; rw [h12] at hStep; dsimp only at hStep; rw [hp11, gl_one_mul] at hStep
      exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, fun _ => hStep.2.2.2.2.2.1,
        fun h => absurd (h12.symm.trans h) (by decide), hStep.2.2.2.2.2.2⟩
    · unfold FsmScalarStep at hStep; rw [h13] at hStep; dsimp only at hStep; rw [hp11, gl_one_mul] at hStep
      exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
        fun h => absurd (h13.symm.trans h) (by decide), fun _ => hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2⟩
  obtain ⟨hSt', hIdx', hJ', hA0', hEvenE0, hOddA1, hMemNe⟩ := hUnpack
  have hSl : ∀ sl : SlotId, s'.mem0 sl.toNat = s.mem0 sl.toNat := fun sl =>
    hMemNe sl.toNat (SlotId.ofNat?_eq_none hNonSl sl)
  have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
      hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
    fun _ addr hSome _ => hMemNe addr fun hEq => by rw [hEq, hDisj] at hSome; cases hSome
  have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
      (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
      (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                             (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
    intro hLvl0 pk hPk
    have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
    refine ⟨fun hKind => ?_, fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hMemNe 570 hNe570.symm]⟩⟩
    exfalso; simp only [hNotSub, decide_false, ↓reduceIte, hPk, hKind, bne_self_eq_false] at hOkL
    cases hOkL
  rw [← hSt'] at hBranch
  refine emit1_step_sound hSt'Lt hStk ?_ hBranch hOuts hSubM hMainIt
  rcases hSat with ⟨s1, s2, s3, s4, ssl, b1, b2, _, b4, _, b6, b7, _, _, _, b11, _, _, _, _, _, _,
      _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  unfold SatA clearA0Rels; dsimp only
  rw [hIdx', hJ', hA0']
  refine ⟨s1, satV_add s2 ⟨le_refl _, le_refl _, by decide⟩, satV_add s3 ⟨le_refl _, le_refl _, by decide⟩,
    ?_, fun sl => by rw [hSl sl]; exact ssl sl,
    fun h => ?_, fun h => ?_, fun h => (nomatch h),
    fun h => by erw [hSl .s383]; exact b4 h, fun h => (nomatch h),
    fun h => by erw [hSl .s595]; exact b6 h,
    fun h => ?_, fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun h => ?_, fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h),
    fun h => by erw [hSl .s567, hSl .s568]; exact o2a h,
    fun h => by erw [hSl .s567, hSl .s568]; exact o2b h,
    fun h => by erw [hSl .s561, hSl .s589]; exact r1 h,
    fun h => by erw [hSl .s561, hSl .s589, hSl .s570]; exact r2 h,
    fun h => by erw [hSl .s561, hSl .s589, hSl .s570]; exact r3 h,
    fun h => by erw [hSl .s561, hSl .s589]; exact r4 h,
    fun h => by erw [hSl .s561, hSl .s570]; exact r5 h,
    fun h => by erw [hSl .s561, hSl .s570]; exact r6 h,
    fun h => by erw [hSl .s374, hSl .s574]; exact u1 h,
    fun h => by erw [hSl .s374, hSl .s574, hSl .s575]; exact u2 h,
    fun h => by erw [hSl .s374, hSl .s574, hSl .s575]; exact u3 h,
    fun h => by erw [hSl .s374, hSl .s574]; exact u4 h,
    fun h => by erw [hSl .s569, hSl .s571]; exact p1 h,
    fun h => by erw [hSl .s569, hSl .s571]; exact p2 h,
    fun k hk => ?_, fun hl r hr => ?_⟩
  · rcases hOp with h12 | h13
    · rw [h12]; trivial
    · rw [h13]; simp only [opMrkLeafR0Odd, opMrkLeafR0Even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [hOddA1 h13]; exact s4
  · rcases hOp with h12 | h13
    · rw [h12] at h; simp only [opMrkLeafR0Even, opMrkLeafR0Odd, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
      erw [hEvenE0 h12, hSl .s568]; exact b1 h
    · rw [h13] at h; simp at h
  · rcases hOp with h12 | h13
    · rw [h12] at h; simp only [opMrkLeafR0Even, opMrkLeafR0Odd, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
      erw [hEvenE0 h12, hSl .s568, hSl .s567]; exact b2 h
    · rw [h13] at h; simp at h
  · rcases hOp with h12 | h13
    · rw [h12] at h; simp at h
    · rw [h13] at h; simp only [opMrkLeafR0Odd, opMrkLeafR0Even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
      erw [hOddA1 h13, hSl .s595]; exact b7 h
  · rcases hOp with h12 | h13
    · rw [h12] at h; simp at h
    · rw [h13] at h; simp only [opMrkLeafR0Odd, opMrkLeafR0Even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
      erw [hOddA1 h13, hSl .s373]; exact b11 h
  · cases hle : a.a0Le569 with
    | none => rw [hle] at hk; cases hk
    | some k0 =>
      rw [hle] at hk; dsimp only at hk; split_ifs at hk with hc
      · cases Option.some.inj hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        cases h71 : a.m571 <;> rw [h71] at hc <;> try cases hc.2
        simp only [decide_eq_true_eq] at hc
        have hv71 := ssl .s571; dsimp only [AbsState.getSlot, SlotId.toNat] at hv71; rw [h71] at hv71; dsimp only [SatV] at hv71
        have hpk := p3 k0 hle
        erw [gl_add_one_toNat (by omega), hSl .s571]; dsimp only [SlotId.toNat]; omega

  · have hsp' := hsp hl r hr
    refine ⟨fun h => by rw [hMemNe _ (Ne.symm (hNotSlot (cert.levelOf s.st) hl hLvlLe5).2)]; exact hsp'.1 h,
            fun h1 => absurd h1 (hNotSp1 hl),
            fun h => by rw [hMemNe _ (Ne.symm (hNotSlot (cert.levelOf s.st) hl hLvlLe5).1)]; exact hsp'.2.2 h⟩

/-! ## 4. Complete Single-Step Invariant Preservation (`execInv_step`) & Master Theorem (`checkDagPushSafe_sound`) -/
private theorem step_pos {b : Bool} {x y : StepResult} {outs : List (ℕ × AbsState × Bool)}
    (h : (if b then x else y) = some outs) (hb : b = true) : x = some outs := by
  rw [ite_eq_left hb] at h
  exact h

private theorem step_neg {b : Bool} {x y : StepResult} {outs : List (ℕ × AbsState × Bool)}
    (h : (if b then x else y) = some outs) (hb : b = false) : y = some outs := by
  rw [ite_eq_right (Bool.eq_false_iff.mp hb)] at h
  exact h

/-- Complete single-step invariant preservation across ALL 39 opcodes (`InReject` and `Normal`)! -/
private theorem execInv_step {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    {inv : BinMap AbsState} {spec : CheckSafeSpec pt memSize cert inv}
    {s s' : FsmSnap} {p : Option (ℕ × ℕ × ℕ)}
    (hInv : ExecInv spec s p)
    (hSt'Lt : s'.st < pt.size)
    (hStep : FsmScalarStep memSize pt[s.st]! s s') :
    ∃ p', ExecInv spec s' p' ∧ optLex3Le p p' ∧
      (pt[s.st]!.op = opChDagPush →
        optLex3Lt p p' ∧
        16 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < 349 ∧
        ∃ epU pk, cert.epochInfo s.st = (epU, 0, some pk) ∧
          p = some (mainProgress cert s) ∧ pk.st = s.st ∧
          pk.p0 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < pk.p0 + pk.bound ∧
          (pt[s.st]!.p0.add s.j).toNat = pt[s.st]!.p0.toNat + s.j.toNat ∧
          (pk.kind = .m570Loop → s.j = s.mem0 570)) := by
  cases hInv with
  | inReject hRej =>
    rcases hRej with hR1 | hR2
    · rw [hR1] at hStep ⊢
      have hop := spec.hRej1.1; have hnxt := spec.hRej1.2
      unfold FsmScalarStep at hStep; rw [hop] at hStep; dsimp only at hStep
      exact ⟨none, ExecInv.inReject (Or.inr (hStep.2.1.trans hnxt)), trivial,
        fun h => absurd (hop.symm.trans h) (by decide)⟩
    · rw [hR2] at hStep
      unfold FsmScalarStep at hStep; rw [spec.hRej2] at hStep; exact False.elim hStep
  | normal stk a hStLt hNeR1 hNeR2 hGetU hSat hStk =>
    obtain ⟨outs, hSO, hOuts⟩ := spec.hStepAt s.st hStLt hNeR1 hNeR2 a hGetU
    have hWrap : ∀ (_ : pt[s.st]!.op ≠ opChDagPush),
        (∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p') →
        ∃ p', ExecInv spec s' p' ∧ optLex3Le (some (progressOf cert s stk)) p' ∧
          (pt[s.st]!.op = opChDagPush →
            optLex3Lt (some (progressOf cert s stk)) p' ∧
            16 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < 349 ∧
            ∃ epU pk, cert.epochInfo s.st = (epU, 0, some pk) ∧
              some (progressOf cert s stk) = some (mainProgress cert s) ∧
              pk.st = s.st ∧
              pk.p0 ≤ (pt[s.st]!.p0.add s.j).toNat ∧ (pt[s.st]!.p0.add s.j).toNat < pk.p0 + pk.bound ∧
              (pt[s.st]!.p0.add s.j).toNat = pt[s.st]!.p0.toNat + s.j.toNat ∧
              (pk.kind = .m570Loop → s.j = s.mem0 570)) :=
      fun hNePush ⟨p', hI, hLe⟩ => ⟨p', hI, hLe, fun h => absurd h hNePush⟩
    -- 1. `opFsmHaltAccept` (17)
    by_cases h17 : pt[s.st]!.op = opFsmHaltAccept
    · unfold FsmScalarStep at hStep; rw [h17] at hStep; exact False.elim hStep
    -- 2. `opFsmRetA0` (18)
    by_cases h18 : pt[s.st]!.op = opFsmRetA0
    · exact hWrap (by rw [h18]; decide) (step_ret h18 hSat hStk hSO hStep)
    -- 3. `opChDagPush` (30)
    by_cases h30 : pt[s.st]!.op = opChDagPush
    · obtain ⟨p', hI', hLt', hR1, hR2, epU, pk, hEU, rfl, hPkSt, hP1, hP2, hNW, h570⟩ :=
        step_dagPush h30 hSat hStk hSO hOuts hStep
      exact ⟨p', hI', optLex3Le_of_lt hLt', fun _ => ⟨hLt', hR1, hR2, epU, pk, hEU, rfl, hPkSt, hP1, hP2, hNW, h570⟩⟩
    -- 4. `opMStoreImm` call (`p0 ∈ {370, 371, 372}`)
    by_cases hCall : pt[s.st]!.op = opMStoreImm ∧
        (pt[s.st]!.p0.toNat == 370 || pt[s.st]!.p0.toNat == 371 || pt[s.st]!.p0.toNat == 372) = true
    · exact hWrap (by rw [hCall.1]; decide) (step_call hCall.1 hCall.2 hSat hStk hSO hOuts hStep)
    -- Now unfold `stepOne` past the first 4 branches!
    unfold stepOne at hSO; dsimp only at hSO
    have hb17 : (pt[s.st]!.op == opFsmHaltAccept) = false := beq_false_of_ne h17
    have hb18 : (pt[s.st]!.op == opFsmRetA0) = false := beq_false_of_ne h18
    have hb30 : (pt[s.st]!.op == opChDagPush) = false := beq_false_of_ne h30
    have hbCall : (pt[s.st]!.op == opMStoreImm &&
        (pt[s.st]!.p0.toNat == 370 || pt[s.st]!.p0.toNat == 371 || pt[s.st]!.p0.toNat == 372)) = false := by
      cases h1 : (pt[s.st]!.op == opMStoreImm)
      · rfl
      · cases h2 : (pt[s.st]!.p0.toNat == 370 || pt[s.st]!.p0.toNat == 371 || pt[s.st]!.p0.toNat == 372)
        · rfl
        · exact absurd ⟨beq_iff_eq.mp h1, h2⟩ hCall
    rw [hb17, hb18, hb30, hbCall] at hSO
    simp only [Bool.false_eq_true, ↓reduceIte] at hSO
    -- 5. Prologue `isSub && a.sp == .s0`
    cases hSp0 : (decide ((cert.subInfo s.st).1 > 0) && (a.sp == .s0))
    case true =>
      replace hSO := step_pos hSO hSp0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSp0
      cases hOk : (pt[s.st]!.op == opMLoadE && pt[s.st]!.p0.toNat == entSlotOfLvl (cert.subInfo s.st).1 && pt[s.st]!.p1.toNat == 0)
      · rw [hOk] at hSO; cases hSO
      · replace hSO := step_pos hSO hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hOk
        obtain ⟨⟨hOp0, hP0⟩, hP1⟩ := hOk
        unfold FsmScalarStep at hStep; rw [hOp0] at hStep; dsimp only at hStep
        obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
        have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = entSlotOfLvl (cert.levelOf s.st) := by
          have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hP1
          rw [hp10, gl_zero_mul, gl_add_zero_right]; exact hP0
        have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
            { a with sp := .s1, e568 := false, diff568 := false } s' := by
          rcases hSat with ⟨s1, s2, s3, s4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
            b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
          unfold SatA; simp only [hIdx', hJ', hA0', hA1', hMem']
          refine ⟨s1, s2, s3, s4, ssl, fun h => (nomatch h), fun h => (nomatch h), b3, b4, b5, b6, b7, b8,
            b9, b10, b11, b12, b13, b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
            p1, p2, p3, fun hl r hr => ⟨fun h => (nomatch h), fun _ => ?_, fun h => (nomatch h)⟩⟩
          rw [hE0', hAddr]; exact (hsp hl r hr).1 hSp0.2
        rw [← hSt'] at hSO
        exact hWrap (by rw [hOp0]; decide)
          (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem'])
            (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hSp0
    -- 6. Prologue `isSub && a.sp == .s1`
    cases hSp1 : (decide ((cert.subInfo s.st).1 > 0) && (a.sp == .s1))
    case true =>
      replace hSO := step_pos hSO hSp1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSp1
      cases hOk : (pt[s.st]!.op == opMStoreE && pt[s.st]!.p0.toNat == retSlotOfLvl (cert.subInfo s.st).1 &&
          pt[s.st]!.p1.toNat == 0 && hasSlotBit (cert.subInfo s.st).2.2 (retSlotOfLvl (cert.subInfo s.st).1))
      · rw [hOk] at hSO; cases hSO
      · replace hSO := step_pos hSO hOk
        simp only [Bool.and_eq_true, beq_iff_eq] at hOk
        obtain ⟨⟨⟨hOp2, hP0⟩, hP1⟩, hHasRet⟩ := hOk
        unfold FsmScalarStep at hStep; rw [hOp2] at hStep; dsimp only at hStep
        obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
        have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = retSlotOfLvl (cert.levelOf s.st) := by
          have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hP1
          rw [hp10, gl_zero_mul, gl_add_zero_right]; exact hP0
        have hMemNe : ∀ addr, addr ≠ retSlotOfLvl (cert.levelOf s.st) → s'.mem0 addr = s.mem0 addr := fun addr hne => by
          rw [hMem', hAddr]; simp [hne]
        have hLvlLe5 : cert.levelOf s.st ≤ 5 := by
          cases stk with | nil => unfold StackOk at hStk; omega | cons f _ => have := hStk.2.1; have := hStk.2.2.1; omega
        have hSat1 : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
            { (if (cert.subInfo s.st).1 == 1 then clearSlotRels (a.setSlot .s569 .top) .s569 else a) with
              sp := .s2, e568 := false, diff568 := false } s' := by
          by_cases hLvl1 : (cert.subInfo s.st).1 = 1
          · have hRet569 : retSlotOfLvl (cert.levelOf s.st) = SlotId.s569.toNat := by
              unfold DagPushCert.levelOf; rw [hLvl1]; rfl
            simp only [beq_iff_eq.mpr hLvl1, ↓reduceIte]
            have hBase : SatA 0 (stk.head?.map Frame.retSt) (clearSlotRels (a.setSlot .s569 .top) .s569) s' :=
              satA_writeSlot (lvl := 0) (ret? := stk.head?.map Frame.retSt) (a := a) (sl := .s569) (s := s)
                (by rcases hSat with ⟨x1, x2, x3, x4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
                      b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, _⟩
                    exact ⟨x1, x2, x3, x4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
                      b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, fun hl => (nomatch hl)⟩)
                hIdx' hJ' hA0' hA1' hE0' (fun addr hne => hMemNe addr (hRet569 ▸ hne)) trivial
                (fun hl => (nomatch hl)) (fun hl => (nomatch hl))
            rcases hBase with ⟨x1, x2, x3, x4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
              b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, _⟩
            refine ⟨x1, x2, x3, x4, ssl, fun h => (nomatch h), fun h => (nomatch h), b3, b4, b5, b6, b7, b8,
              b9, b10, b11, b12, b13, b14, b15, b16, b17,

              o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3,
              fun hl r hr => ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => ?_⟩⟩
            rw [hMem', hAddr]; simp only [↓reduceIte]; exact (hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hl r hr).2.1 hSp1.2
          · simp only [beq_false_of_ne hLvl1, Bool.false_eq_true, ↓reduceIte]
            have hNonSl : SlotId.ofNat? (retSlotOfLvl (cert.levelOf s.st)) = none := by
              have hGe2 : 2 ≤ cert.levelOf s.st := by unfold DagPushCert.levelOf; omega
              have hNotSl := fun sl => retSlot_not_slotId_of_ge2 hGe2 hLvlLe5 sl
              cases hOpt : SlotId.ofNat? (retSlotOfLvl (cert.levelOf s.st)) with
              | none => rfl
              | some sl => exact absurd (SlotId.ofNat?_eq_some hOpt) (hNotSl sl)
            have hBase := satA_writeNonSlot hSat hIdx' hJ' hA0' hA1' hE0' hMemNe hNonSl
              (fun _ h2 => by rw [hSp1.2] at h2; cases h2) (fun _ h0 => by rw [hSp1.2] at h0; cases h0)
            rcases hBase with ⟨x1, x2, x3, x4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
              b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, _⟩
            refine ⟨x1, x2, x3, x4, ssl, fun h => (nomatch h), fun h => (nomatch h), b3, b4, b5, b6, b7, b8,
              b9, b10, b11, b12, b13, b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
              p1, p2, p3, fun hl r hr => ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ => ?_⟩⟩
            rw [hMem', hAddr]; simp only [↓reduceIte]; exact (hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hl r hr).2.1 hSp1.2
        have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
            hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
          fun _ addr _ hfa => hMemNe addr fun hEq => by subst hEq; exact absurd hHasRet (by exact Bool.eq_false_iff.mp hfa)
        rw [← hSt'] at hSO
        exact hWrap (by rw [hOp2]; decide)
          (emit1_step_sound hSt'Lt hStk hSat1 hSO hOuts hSubM (fun hl => absurd hSp1.1 (by unfold DagPushCert.levelOf at hl; omega)))
    replace hSO := step_neg hSO hSp1
    -- Now `a.sp ≠ .s0` and `a.sp ≠ .s1` whenever `cert.levelOf s.st > 0`!
    have hNotSp0 : cert.levelOf s.st > 0 → a.sp ≠ .s0 := fun hl h0 => by
      have hl' : (cert.subInfo s.st).1 > 0 := hl
      simp only [hl', decide_true, h0, beq_self_eq_true, Bool.and_self] at hSp0; cases hSp0
    have hNotSp1 : cert.levelOf s.st > 0 → a.sp ≠ .s1 := fun hl h1 => by
      have hl' : (cert.subInfo s.st).1 > 0 := hl
      simp only [hl', decide_true, h1, beq_self_eq_true, Bool.and_self] at hSp1; cases hSp1
    -- 7. `okSubWrite` gate
    cases hSubWrB :
        !(if decide ((cert.subInfo s.st).1 > 0) &&
            ((pt[s.st]!.op == opMStoreE && pt[s.st]!.p1.toNat == 0) ||
             (pt[s.st]!.op == opMStoreImm && pt[s.st]!.p1.toNat == 0) ||
             pt[s.st]!.op == opChStoreA0)
          then pt[s.st]!.p0.toNat != retSlotOfLvl (cert.subInfo s.st).1 && hasSlotBit (cert.subInfo s.st).2.2 pt[s.st]!.p0.toNat
          else true)
    case true => rw [hSubWrB] at hSO; cases hSO
    replace hSO := step_neg hSO hSubWrB
    have hSubWrSpec : cert.levelOf s.st > 0 →
        ((pt[s.st]!.op = opMStoreE ∧ pt[s.st]!.p1.toNat = 0) ∨
         (pt[s.st]!.op = opMStoreImm ∧ pt[s.st]!.p1.toNat = 0) ∨
         pt[s.st]!.op = opChStoreA0) →
        pt[s.st]!.p0.toNat ≠ retSlotOfLvl (cert.levelOf s.st) ∧ hasSlotBit (cert.modMaskOf s.st) pt[s.st]!.p0.toNat = true := by
      intro hl hcond
      have hCondB : (decide ((cert.subInfo s.st).1 > 0) &&
          ((pt[s.st]!.op == opMStoreE && pt[s.st]!.p1.toNat == 0) ||
           (pt[s.st]!.op == opMStoreImm && pt[s.st]!.p1.toNat == 0) ||
           pt[s.st]!.op == opChStoreA0)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨hl, or_assoc.mpr hcond⟩
      simp only [hCondB, ↓reduceIte, Bool.not_eq_false', Bool.and_eq_true, bne_iff_ne] at hSubWrB
      exact hSubWrB
    -- Helper for read-only / e0-clobbering simple opcodes
    have hSatClearE : s'.idx = s.idx → s'.j = s.j → s'.a0 = s.a0 → s'.a1 = s.a1 → s'.mem0 = s.mem0 →
        SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) { a with e568 := false, diff568 := false } s' := by
      intro hi hj ha0 ha1 hm
      rcases hSat with ⟨s1, s2, s3, s4, ssl, _, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
      unfold SatA; simp only [hi, hj, ha0, ha1, hm]
      exact ⟨s1, s2, s3, s4, ssl, fun h => (nomatch h), fun h => (nomatch h), b3, b4, b5, b6, b7, b8,
        b9, b10, b11, b12, b13, b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
        p1, p2, p3, fun hl r hr => ⟨(hsp hl r hr).1, fun h1 => absurd h1 (hNotSp1 hl), (hsp hl r hr).2.2⟩⟩
    have hSatSame : s'.idx = s.idx → s'.j = s.j → s'.a0 = s.a0 → s'.a1 = s.a1 → s'.e0 = s.e0 → s'.mem0 = s.mem0 →
        SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt) a s' := by
      intro hi hj ha0 ha1 he0 hm
      rcases hSat with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
      unfold SatA; simp only [hi, hj, ha0, ha1, he0, hm]
      exact ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
        b14, b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
    -- Dispatch all remaining opcodes in `stepOne` order!
    cases hop : (pt[s.st]!.op == opMLoadE)
    case true =>
      replace hSO := step_pos hSO hop
      exact hWrap (by rw [beq_iff_eq.mp hop]; decide) (step_op0_loadE (beq_iff_eq.mp hop) hNotSp1 hSt'Lt hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMLinMem)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp4 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp4] at hStep; dsimp only at hStep
      obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          { a with diff568 := (a.e568 && pt[s.st]!.p0.toNat == 567 && pt[s.st]!.p1.toNat == 0 && pt[s.st]!.p2.toNat == glP - 1), e568 := false } s' := by
        rcases hSatClearE hIdx' hJ' hA0' hA1' hMem' with ⟨s1, s2, s3, s4, ssl, b1, _, rest⟩
        refine ⟨s1, s2, s3, s4, ssl, b1, fun hd => ?_, rest⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        obtain ⟨⟨⟨he568, hp0⟩, hp1⟩, hp2⟩ := hd
        have hp10 : pt[s.st]!.p1 = Goldilocks.zero := Goldilocks.toNat_injective hp1
        have hAddr : (pt[s.st]!.p0.add (pt[s.st]!.p1.mul s.a0)).toNat = 567 := by
          rw [hp10, gl_zero_mul, gl_add_zero_right]; exact hp0
        rw [hE0', hAddr, hSat.2.2.2.2.2.1 he568, hMem']
        exact gl_add_pSub1_mul_eq_zero_iff (s.mem0 568) (s.mem0 567) pt[s.st]!.p2 hp2
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp4]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMFoldPair || pt[s.st]!.op == opMMulMem || pt[s.st]!.op == opMrkInv ||
        pt[s.st]!.op == opChPubIo || pt[s.st]!.op == opChB2ReadOut || pt[s.st]!.op == opChDagPop || pt[s.st]!.op == opChSetE0)
    case true =>
      replace hSO := step_pos hSO hop
      simp only [Bool.or_eq_true, beq_iff_eq] at hop
      have hUnp : s'.st = pt[s.st]!.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.mem0 = s.mem0 ∧ pt[s.st]!.op ≠ opChDagPush := by
        rcases hop with (((((h | h) | h) | h) | h) | h) | h <;>
          (unfold FsmScalarStep at hStep; rw [h] at hStep; dsimp only at hStep)
        · exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hMem', hNeP⟩ := hUnp
      rw [← hSt'] at hSO
      exact hWrap hNeP (emit1_step_sound hSt'Lt hStk (hSatClearE hIdx' hJ' hA0' hA1' hMem') hSO hOuts
        (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMLoadY || pt[s.st]!.op == opMYSq || pt[s.st]!.op == opMrkAssertE0 ||
        pt[s.st]!.op == opChB2Call || pt[s.st]!.op == opChMrkMergeSib0)
    case true =>
      replace hSO := step_pos hSO hop
      simp only [Bool.or_eq_true, beq_iff_eq] at hop
      have hUnp : s'.st = pt[s.st]!.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0 ∧ s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0 ∧ pt[s.st]!.op ≠ opChDagPush := by
        rcases hop with (((h | h) | h) | h) | h <;>
          (unfold FsmScalarStep at hStep; rw [h] at hStep; dsimp only at hStep)
        · exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem', hNeP⟩ := hUnp
      rw [← hSt'] at hSO
      exact hWrap hNeP (emit1_step_sound hSt'Lt hStk (hSatSame hIdx' hJ' hA0' hA1' hE0' hMem') hSO hOuts
        (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChGetE0)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp38 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp38] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
      have hBase := satA_setA0 (vNew := .top) hSat hIdx' hJ' hA1' hE0' hMem' trivial
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          { clearA0Rels { a with a0 := .top } with a0diff568 := a.diff568 } s' := by
        rcases hBase with ⟨s1, s2, s3, s4, ssl, b1, b2, _, rest⟩
        exact ⟨s1, s2, s3, s4, ssl, b1, b2, fun hd => by rw [hA0', hMem']; exact hSat.2.2.2.2.2.2.1 hd, rest⟩
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp38]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMLoadA0)
    case true =>
      replace hSO := step_pos hSO hop
      exact hWrap (by rw [beq_iff_eq.mp hop]; decide) (step_op3_enter (beq_iff_eq.mp hop) hSt'Lt hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMStoreImm)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp5 := beq_iff_eq.mp hop
      exact hWrap (by rw [hOp5]; decide)
        (step_op5_storeImm hOp5 hSt'Lt hNotSp0 (fun hl hp1 => hSubWrSpec hl (Or.inr (Or.inl ⟨hOp5, hp1⟩))) hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChStoreA0)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp21 := beq_iff_eq.mp hop
      exact hWrap (by rw [hOp21]; decide)
        (step_op21_storeA0 hOp21 hSt'Lt hNotSp0 (fun hl => hSubWrSpec hl (Or.inr (Or.inr hOp21))) hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChSplitU64)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp25 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp25] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', hE0', hMem', hSp⟩ := hStep
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          { clearA0Rels { a with a0 := .top, a1 := .top, a1Eq373 := false } with
            a1Div595 := (pt[s.st]!.p0.toNat == splitModeByte && a.a0Slot == some .s595 && a.nz595) } s' := by
        rcases hSat with ⟨s1, s2, _, _, ssl, b1, b2, _, b4, _, b6, _, _, _, _, _, _, _, _, _, b16, _,
          o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
        unfold SatA clearA0Rels; simp only [hIdx', hJ', hE0', hMem']
        refine ⟨s1, s2, trivial, trivial, fun sl => by have h := ssl sl; cases sl <;> exact h,
          b1, b2, fun h => (nomatch h), b4, fun h => (nomatch h), b6, fun hd => ?_,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          b16, fun h => (nomatch h), fun _ h => (nomatch h), o2a, o2b, r1, r2, r3, r4, r5, r6,
          u1, u2, u3, u4, p1, p2, fun _ h => (nomatch h), hsp⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        obtain ⟨⟨hByte, hsl⟩, _⟩ := hd
        have ha595 := o1 .s595 hsl
        rcases hSp with ⟨hm, _⟩ | ⟨_, _, ha1⟩ | ⟨hm, _⟩
        · rw [hByte] at hm; exact absurd hm (by decide)
        · rw [ha1, gl_ofNat_toNat_eq (by have := s.a0.toNat_lt_order; omega), ha595]; rfl
        · rw [hByte] at hm; exact absurd hm (by decide)
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp25]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMRegLin)
    case true =>
      replace hSO := step_pos hSO hop
      exact hWrap (by rw [beq_iff_eq.mp hop]; decide) (step_op6_regLin (beq_iff_eq.mp hop) hSt'Lt hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChMovIdx)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp33 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp33] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          { a with idx := a.a0, a0IdxM1 := false, a0Diff575 := false, a0Sum973 := false } s' := by
        rcases hSat with ⟨_, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, _, _, b11, b12, _,
          b14, b15, b16, b17, rest⟩
        unfold SatA; simp only [hIdx', hJ', hA0', hA1', hE0', hMem']
        exact ⟨s3, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, fun h => (nomatch h),
          fun h => (nomatch h), b11, b12, fun h => (nomatch h), b14, b15, b16, b17, rest⟩
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp33]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChMovJ)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp34 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp34] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
      let incJB := a.a0EqJP1 && match a.j with | .iv _ hj => decide (hj < maxBound) | _ => false
      let incJIterB := !decide ((cert.subInfo s.st).1 > 0) && incJB &&
        match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
        | some pk => pk.kind == .jLoop | none => false
      cases hOkJ : !(decide ((cert.subInfo s.st).1 > 0) ||
          match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
          | some pk => pk.kind != .jLoop || incJB | none => true)
      case true => erw [hOkJ] at hSO; cases hSO
      replace hSO := step_neg hSO hOkJ
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          { a with j := a.a0, a0EqJ := true, a0EqJP1 := false, jEq570 := (a.a0Slot == some .s570) } s' := by
        rcases hSat with ⟨s1, _, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          _, _, _, b17, o1, rest⟩
        unfold SatA; simp only [hIdx', hJ', hA0', hA1', hE0', hMem']
        exact ⟨s1, s3, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
          fun _ => trivial, fun h => (nomatch h), fun h => o1 .s570 (beq_iff_eq.mp h), b17, o1, rest⟩
      have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
          (pk.kind = .jLoop → (incJIterB = true → s.j.toNat < s'.j.toNat) ∧ (incJIterB = false → s.j.toNat ≤ s'.j.toNat)) ∧
          (pk.kind = .m570Loop → (incJIterB = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                                 (incJIterB = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
        intro hLvl0 pk hPk
        have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
        refine ⟨fun hKind => ⟨fun hi => ?_, fun hno => ?_⟩,
                fun hKind => ⟨fun hi => ?_, fun _ => by rw [hMem']⟩⟩
        · dsimp only [incJIterB, incJB] at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hjp1, hjb⟩ := hi.1.2
          cases hj : a.j <;> rw [hj] at hjb <;> try cases hjb
          simp only [decide_eq_true_eq] at hjb
          have hvj := hSat.2.1; rw [hj] at hvj; dsimp only [SatV] at hvj
          have ha0j := hSat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hjp1
          rw [hJ', ha0j, gl_add_one_toNat (by omega)]; omega
        · exfalso
          have hNoB : incJB = false := by
            dsimp only [incJIterB] at hno
            simp only [hNotSub, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte, hPk, hKind,
              beq_self_eq_true, Bool.and_true] at hno
            exact hno
          simp only [hNotSub, decide_false, ↓reduceIte, hPk, hKind, bne_self_eq_false, hNoB,
            Bool.or_self, Bool.not_false] at hOkJ
          cases hOkJ
        · dsimp only [incJIterB] at hi
          simp [hNotSub, hPk, hKind] at hi

      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp34]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) hMainIt)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChMovA1)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp35 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp35] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem'⟩ := hStep
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          { a with a1 := a.a0, a1Div595 := false, a1Eq373 := (a.a0Slot == some .s373) } s' := by
        rcases hSat with ⟨s1, s2, s3, _, ssl, b1, b2, b3, b4, b5, b6, _, b8, b9, b10, _, b12, b13,
          b14, b15, b16, b17, o1, rest⟩
        unfold SatA; simp only [hIdx', hJ', hA0', hA1', hE0', hMem']
        exact ⟨s1, s2, s3, s3, ssl, b1, b2, b3, b4, b5, b6, fun h => (nomatch h), b8, b9, b10,
          fun h => o1 .s373 (beq_iff_eq.mp h), b12, b13, b14, b15, b16, b17, o1, rest⟩
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp35]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChWitA0)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp36 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp36] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', hA1', hE0', hMem'⟩ := hStep
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp36]; decide)
        (emit1_step_sound hSt'Lt hStk (satA_setA0 (vNew := .top) hSat hIdx' hJ' hA1' hE0' hMem' trivial)
          hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChERotate)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp32 := beq_iff_eq.mp hop
      unfold FsmScalarStep at hStep; rw [hOp32] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', _, hA1', hMem'⟩ := hStep
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          (clearA0Rels { a with a0 := .top, e568 := false, diff568 := false }) s' := by
        rcases hSat with ⟨s1, s2, _, s4, ssl, _, _, _, b4, _, b6, b7, _, _, _, b11, _, _, _, _, b16, _,
          _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
        unfold SatA clearA0Rels; simp only [hIdx', hJ', hA1', hMem']
        exact ⟨s1, s2, trivial, s4, fun sl => by have h := ssl sl; cases sl <;> exact h,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b4, fun h => (nomatch h), b6, b7,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b11, fun h => (nomatch h),
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b16, fun h => (nomatch h),
          fun _ h => (nomatch h), o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2,
          fun _ h => (nomatch h), fun hl r hr => ⟨(hsp hl r hr).1, fun h1 => absurd h1 (hNotSp1 hl), (hsp hl r hr).2.2⟩⟩
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp32]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChPackValPair || pt[s.st]!.op == opChPackU32Pair)
    case true =>
      replace hSO := step_pos hSO hop
      simp only [Bool.or_eq_true, beq_iff_eq] at hop
      have hUnp : s'.st = pt[s.st]!.nxt ∧ s'.idx = s.idx ∧ s'.j = s.j ∧ s'.a0 = s.a0.add Goldilocks.one ∧
          s'.a1 = s.a1 ∧ s'.e0 = s.e0 ∧ s'.mem0 = s.mem0 ∧ pt[s.st]!.op ≠ opChDagPush := by
        rcases hop with h | h <;> (unfold FsmScalarStep at hStep; rw [h] at hStep; dsimp only at hStep)
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
        · exact ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2, by rw [h]; decide⟩
      obtain ⟨hSt', hIdx', hJ', hA0', hA1', hE0', hMem', hNeP⟩ := hUnp
      have hvA0 : SatV (addVal a.a0 (.iv 1 1)) s'.a0 := by rw [hA0']; exact satV_add hSat.2.2.1 ⟨le_refl _, le_refl _, by decide⟩
      rw [← hSt'] at hSO
      exact hWrap hNeP (emit1_step_sound hSt'Lt hStk (satA_setA0 hSat hIdx' hJ' hA1' hE0' hMem' hvA0)
        hSO hOuts (fun _ _ _ _ => by rw [hMem']) (mainIter_const hJ' (by rw [hMem'])))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChMrkMergeInt || pt[s.st]!.op == opChMrkMergeSib1)
    case true =>
      replace hSO := step_pos hSO hop
      cases hOkM : !(decide ((cert.subInfo s.st).1 > 0) || pt[s.st]!.op != opChMrkMergeInt ||
          match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
          | some pk => pk.kind != .jLoop | none => true)
      case true => erw [hOkM] at hSO; cases hSO
      replace hSO := step_neg hSO hOkM
      simp only [Bool.or_eq_true, beq_iff_eq] at hop
      have hUnp : s'.st = pt[s.st]!.nxt ∧ s'.idx = s.idx.add Goldilocks.one ∧ s'.a0 = s.idx ∧
          s'.a1 = s.a1 ∧ s'.mem0 = s.mem0 ∧ (pt[s.st]!.op = opChMrkMergeSib1 → s'.j = s.j) ∧ pt[s.st]!.op ≠ opChDagPush := by
        rcases hop with h26 | h28
        · unfold FsmScalarStep at hStep; rw [h26] at hStep; dsimp only at hStep
          exact ⟨hStep.1, hStep.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2, fun h => absurd (h26.symm.trans h) (by decide), by rw [h26]; decide⟩
        · unfold FsmScalarStep at hStep; rw [h28] at hStep; dsimp only at hStep
          exact ⟨hStep.1, hStep.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2, fun _ => hStep.2.2.1, by rw [h28]; decide⟩
      obtain ⟨hSt', hIdx', hA0', hA1', hMem', hJSib1, hNeP⟩ := hUnp
      have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
          (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
          (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                                 (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
        intro hLvl0 pk hPk
        have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
        refine ⟨fun hKind => ⟨fun h => (nomatch h), fun _ => ?_⟩,
                fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hMem']⟩⟩
        rcases hop with h26 | h28
        · exfalso
          simp only [hNotSub, decide_false, h26, bne_self_eq_false, Bool.or_self, ↓reduceIte,
            hPk, hKind, Bool.not_false] at hOkM
          cases hOkM
        · rw [hJSib1 h28]
      rw [← hSt'] at hSO
      refine hWrap hNeP (emit1_step_sound hSt'Lt hStk ?_ hSO hOuts (fun _ _ _ _ => by rw [hMem']) hMainIt)
      rcases hSat with ⟨s1, s2, _, s4, ssl, _, _, _, b4, _, b6, b7, _, _, _, b11, _, _, _, _, b16, _,
          _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
      unfold SatA clearA0Rels; dsimp only
      rw [hIdx', hA0', hA1', hMem']
      refine ⟨satV_add s1 ⟨le_refl _, le_refl _, by decide⟩, ?_, s1, s4,
        fun sl => by have h := ssl sl; cases sl <;> exact h,
        fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b4, fun h => (nomatch h), b6, b7,
        fun h => (nomatch h), fun hm1 => ?_, fun h => (nomatch h), b11, fun h => (nomatch h),
        fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun hj5 => ?_,
        fun h => (nomatch h), fun _ h => (nomatch h), o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4,
        p1, p2, fun _ h => (nomatch h), fun hl r hr => ⟨(hsp hl r hr).1, fun h1 => absurd h1 (hNotSp1 hl), (hsp hl r hr).2.2⟩⟩
      · rcases hop with h26 | h28
        · rw [h26]; trivial
        · rw [h28]; simp only [opChMrkMergeSib1, opChMrkMergeInt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          rw [hJSib1 h28]; exact s2
      · cases hidx : a.idx <;> rw [hidx] at hm1 <;> try cases hm1
        simp only [decide_eq_true_eq] at hm1
        rw [hidx] at s1; dsimp only [SatV] at s1
        exact ⟨gl_add_one_toNat (by omega), by omega⟩
      · rcases hop with h26 | h28
        · rw [h26] at hj5; simp at hj5
        · rw [h28] at hj5; simp only [opChMrkMergeSib1, opChMrkMergeInt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hj5
          rw [hJSib1 h28]; exact b16 hj5
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opChMrkMarkNode)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp29 := beq_iff_eq.mp hop
      cases hSafe : (!safeAddrVal (.iv pt[s.st]!.p0.toNat (pt[s.st]!.p0.toNat + 4095)))
      case true => rw [hSafe] at hSO; cases hSO
      replace hSO := step_neg hSO hSafe
      have hSafeT : safeAddrVal (.iv pt[s.st]!.p0.toNat (pt[s.st]!.p0.toNat + 4095)) = true :=
        by simpa only [Bool.not_eq_false'] using hSafe
      unfold FsmScalarStep at hStep; rw [hOp29] at hStep; dsimp only at hStep
      obtain ⟨hSt', hIdx', hJ', sV, hsVLt, _, hMemNe⟩ := hStep
      have hBnd : pt[s.st]!.p0.toNat + 4095 ≤ maxBound := by
        unfold safeAddrVal at hSafeT; simp only [decide_eq_true_eq] at hSafeT; exact hSafeT.1
      have hAddNoW : (pt[s.st]!.p0.add sV).toNat = pt[s.st]!.p0.toNat + sV.toNat :=
        gl_toNat_add_of_lt (by unfold glP maxBound at *; rw [Goldilocks.order]; omega)
      have hDisj : slotBitOfNat? (pt[s.st]!.p0.add sV).toNat = none :=
        safeAddrVal_disjoint_satV hSafeT (by dsimp only [SatV]; rw [hAddNoW]; omega)
      obtain ⟨hNonSl, _, hNotSlot, hNe570⟩ := slotBitOfNat?_none_props hDisj
      have hLvlLe5 : cert.levelOf s.st ≤ 5 := by
        cases stk with | nil => unfold StackOk at hStk; omega | cons f _ => have := hStk.2.1; have := hStk.2.2.1; omega
      have hSl : ∀ sl : SlotId, s'.mem0 sl.toNat = s.mem0 sl.toNat := fun sl =>
        hMemNe sl.toNat (SlotId.ofNat?_eq_none hNonSl sl)
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          (clearA0Rels { a with a0 := .top, a1 := .top, a1Div595 := false, a1Eq373 := false, e568 := false, diff568 := false }) s' := by
        rcases hSat with ⟨s1, s2, _, _, ssl, _, _, _, b4, _, b6, _, _, _, _, _, _, _, _, _, b16, _,
          _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
        unfold SatA clearA0Rels; simp only [hIdx', hJ']
        exact ⟨s1, s2, trivial, trivial, fun sl => by have h := ssl sl; rw [hSl sl]; cases sl <;> exact h,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun h => by erw [hSl .s383]; exact b4 h, fun h => (nomatch h),
          fun h => by erw [hSl .s595]; exact b6 h, fun h => (nomatch h), fun h => (nomatch h),
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun h => by erw [hSl .s570]; exact b16 h, fun h => (nomatch h), fun _ h => (nomatch h),
          fun h => by erw [hSl .s567, hSl .s568]; exact o2a h,
          fun h => by erw [hSl .s567, hSl .s568]; exact o2b h,
          fun h => by erw [hSl .s561, hSl .s589]; exact r1 h,
          fun h => by erw [hSl .s561, hSl .s589, hSl .s570]; exact r2 h,
          fun h => by erw [hSl .s561, hSl .s589, hSl .s570]; exact r3 h,
          fun h => by erw [hSl .s561, hSl .s589]; exact r4 h,
          fun h => by erw [hSl .s561, hSl .s570]; exact r5 h,
          fun h => by erw [hSl .s561, hSl .s570]; exact r6 h,
          fun h => by erw [hSl .s374, hSl .s574]; exact u1 h,
          fun h => by erw [hSl .s374, hSl .s574, hSl .s575]; exact u2 h,
          fun h => by erw [hSl .s374, hSl .s574, hSl .s575]; exact u3 h,
          fun h => by erw [hSl .s374, hSl .s574]; exact u4 h,
          fun h => by erw [hSl .s569, hSl .s571]; exact p1 h,
          fun h => by erw [hSl .s569, hSl .s571]; exact p2 h,
          fun _ h => (nomatch h),
          fun hl r hr => ⟨fun h => by rw [hMemNe _ (Ne.symm (hNotSlot (cert.levelOf s.st) hl hLvlLe5).2)]; exact (hsp hl r hr).1 h,
                          fun h1 => absurd h1 (hNotSp1 hl),
                          fun h => by rw [hMemNe _ (Ne.symm (hNotSlot (cert.levelOf s.st) hl hLvlLe5).1)]; exact (hsp hl r hr).2.2 h⟩⟩
      have hSubM : cert.levelOf s.st > 0 → ∀ addr, (slotBitOfNat? addr).isSome = true →
          hasSlotBit (cert.modMaskOf s.st) addr = false → s'.mem0 addr = s.mem0 addr :=
        fun _ addr hSome _ => hMemNe addr fun hEq => by rw [hEq, hDisj] at hSome; cases hSome
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp29]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts hSubM (mainIter_const hJ' (hMemNe 570 hNe570.symm)))
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMrkLeafR0Even || pt[s.st]!.op == opMrkLeafR0Odd)
    case true =>
      replace hSO := step_pos hSO hop
      simp only [Bool.or_eq_true, beq_iff_eq] at hop
      exact hWrap (by rcases hop with h | h <;> rw [h] <;> decide)
        (step_op12_13_mrkLeaf hop hNotSp1 hSt'Lt hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMHorner)
    case true =>
      replace hSO := step_pos hSO hop
      exact hWrap (by rw [beq_iff_eq.mp hop]; decide) (step_op7_horner (beq_iff_eq.mp hop) hNotSp1 hSt'Lt hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMPwTerm)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp9 := beq_iff_eq.mp hop
      cases hOkP : !(decide ((cert.subInfo s.st).1 > 0) ||
          match (if (cert.subInfo s.st).1 > 0 then (0, 0, none) else cert.epochInfo s.st).2.2 with
          | some pk => pk.kind != .jLoop | none => true)
      case true => erw [hOkP] at hSO; cases hSO
      replace hSO := step_neg hSO hOkP
      unfold FsmScalarStep at hStep; rw [hOp9] at hStep; dsimp only at hStep
      obtain ⟨_, hSt', hIdx', hJ', hA0', hA1', hMem'⟩ := hStep
      have hSat' : SatA (cert.levelOf s.st) (stk.head?.map Frame.retSt)
          (clearA0Rels { a with j := addVal a.j (.iv 1 1), jEq570 := false, a0 := .iv 0 0, e568 := false, diff568 := false }) s' := by
        rcases hSat with ⟨s1, s2, _, s4, ssl, _, _, _, b4, _, b6, b7, _, _, _, b11, _, _, _, _, _, _,
          _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
        unfold SatA clearA0Rels; simp only [hIdx', hJ', hA0', hA1', hMem']
        exact ⟨s1, satV_add s2 ⟨le_refl _, le_refl _, by decide⟩, ⟨le_refl _, le_refl _, by decide⟩, s4,
          fun sl => by have h := ssl sl; cases sl <;> exact h,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b4, fun h => (nomatch h), b6, b7,
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b11, fun h => (nomatch h),
          fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
          fun _ h => (nomatch h), o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, fun _ h => (nomatch h),
          fun hl r hr => ⟨(hsp hl r hr).1, fun h1 => absurd h1 (hNotSp1 hl), (hsp hl r hr).2.2⟩⟩
      have hMainIt : cert.levelOf s.st = 0 → ∀ pk, (cert.epochInfo s.st).2.2 = some pk →
          (pk.kind = .jLoop → (false = true → s.j.toNat < s'.j.toNat) ∧ (false = false → s.j.toNat ≤ s'.j.toNat)) ∧
          (pk.kind = .m570Loop → (false = true → (s.mem0 570).toNat < (s'.mem0 570).toNat) ∧
                                 (false = false → (s.mem0 570).toNat ≤ (s'.mem0 570).toNat)) := by
        intro hLvl0 pk hPk
        have hNotSub : ¬ (cert.subInfo s.st).1 > 0 := by unfold DagPushCert.levelOf at hLvl0; omega
        refine ⟨fun hKind => ?_, fun _ => ⟨fun h => (nomatch h), fun _ => by rw [hMem']⟩⟩
        exfalso; simp only [hNotSub, decide_false, ↓reduceIte, hPk, hKind, bne_self_eq_false] at hOkP
        cases hOkP
      rw [← hSt'] at hSO
      exact hWrap (by rw [hOp9]; decide)
        (emit1_step_sound hSt'Lt hStk hSat' hSO hOuts (fun _ _ _ _ => by rw [hMem']) hMainIt)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMBrEq)
    case true =>
      replace hSO := step_pos hSO hop
      exact hWrap (by rw [beq_iff_eq.mp hop]; decide) (step_op11_brEq (beq_iff_eq.mp hop) hSt'Lt hSat hStk hSO hOuts hStep)
    replace hSO := step_neg hSO hop
    cases hop : (pt[s.st]!.op == opMStoreE)
    case true =>
      replace hSO := step_pos hSO hop
      have hOp2 := beq_iff_eq.mp hop
      exact hWrap (by rw [hOp2]; decide)
        (step_op2_storeE hOp2 hSt'Lt hNotSp0 (fun hl hp1 => hSubWrSpec hl (Or.inl ⟨hOp2, hp1⟩)) hSat hStk hSO hOuts hStep)
    rw [hop] at hSO; cases hSO

/-- **Master Soundness Theorem (`checkDagPushSafe_sound`):**
Whenever `checkDagPushSafe pt memSize cert = true`, EVERY concrete scalar execution
`snap : Fin (N + 1) → FsmSnap` starting at `FsmSnap.init` and taking valid `FsmScalarStep`
transitions along `pt` satisfies BOTH:
1. Every `opChDagPush` target index `(pt[st]!.p0 + j).toNat` lies strictly inside `[16, 349)`, AND
2. No two distinct `opChDagPush` steps `t1 ≠ t2` ever push the same DAG register index! -/
theorem checkDagPushSafe_sound {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    (hSafe : checkDagPushSafe pt memSize cert = true)
    {N : ℕ} (snap : Fin (N + 1) → FsmSnap)
    (hInit : snap 0 = FsmSnap.init)
    (hSteps : ∀ t : Fin N,
      (snap t.castSucc).st < pt.size ∧
      (snap t.succ).st < pt.size ∧
      FsmScalarStep memSize pt[(snap t.castSucc).st]! (snap t.castSucc) (snap t.succ)) :
    (∀ t : Fin N, pt[(snap t.castSucc).st]!.op = opChDagPush →
      16 ≤ (pt[(snap t.castSucc).st]!.p0.add (snap t.castSucc).j).toNat ∧
      (pt[(snap t.castSucc).st]!.p0.add (snap t.castSucc).j).toNat < 349) ∧
    (∀ t1 t2 : Fin N,
      pt[(snap t1.castSucc).st]!.op = opChDagPush →
      pt[(snap t2.castSucc).st]!.op = opChDagPush →
      pt[(snap t1.castSucc).st]!.p0.add (snap t1.castSucc).j =
        pt[(snap t2.castSucc).st]!.p0.add (snap t2.castSucc).j →
      t1 = t2) := by
  obtain ⟨inv, spec⟩ := checkSafeSpec_of_checkDagPushSafe hSafe
  obtain ⟨s0, hs0, hImp0⟩ := spec.hInv0
  have hLvl0 : cert.levelOf 0 = 0 := by
    have h0Lt : 0 < cert.subStart := spec.hSubPos
    unfold DagPushCert.levelOf DagPushCert.subInfo
    simp [h0Lt]
  have hInv0 : ExecInv spec (snap 0) (some (progressOf cert (snap 0) [])) := by
    rw [hInit]
    exact ExecInv.normal [] s0 (by change 0 < pt.size; have := spec.hRejLt; omega)
      (by change 0 ≠ cert.rejectSt; exact spec.hRejNe0.symm)
      (by change 0 ≠ cert.rejectSt + 1; omega) hs0 (by change SatA (cert.levelOf 0) none _ _; rw [hLvl0]; exact hImp0 0 none FsmSnap.init satA_initMain) hLvl0
  -- Construct progress witness `pOf : Fin (N + 1) → Option (ℕ × ℕ × ℕ)` by recursion on `k ≤ N`
  have hChain : ∀ k : ℕ, (hk : k ≤ N) →
      ∃ (pOf : Fin (k + 1) → Option (ℕ × ℕ × ℕ)),
        (∀ i : Fin (k + 1), ExecInv spec (snap ⟨i.val, by omega⟩) (pOf i)) ∧
        (∀ i : Fin k,
          optLex3Le (pOf i.castSucc) (pOf i.succ) ∧
          (pt[(snap ⟨i.val, by omega⟩).st]!.op = opChDagPush →
            optLex3Lt (pOf i.castSucc) (pOf i.succ) ∧
            16 ≤ (pt[(snap ⟨i.val, by omega⟩).st]!.p0.add (snap ⟨i.val, by omega⟩).j).toNat ∧
            (pt[(snap ⟨i.val, by omega⟩).st]!.p0.add (snap ⟨i.val, by omega⟩).j).toNat < 349 ∧
            ∃ epU pk, cert.epochInfo (snap ⟨i.val, by omega⟩).st = (epU, 0, some pk) ∧
              pOf i.castSucc = some (mainProgress cert (snap ⟨i.val, by omega⟩)) ∧
              pk.st = (snap ⟨i.val, by omega⟩).st ∧
              pk.p0 ≤ (pt[(snap ⟨i.val, by omega⟩).st]!.p0.add (snap ⟨i.val, by omega⟩).j).toNat ∧
              (pt[(snap ⟨i.val, by omega⟩).st]!.p0.add (snap ⟨i.val, by omega⟩).j).toNat < pk.p0 + pk.bound ∧
              (pt[(snap ⟨i.val, by omega⟩).st]!.p0.add (snap ⟨i.val, by omega⟩).j).toNat =
                pt[(snap ⟨i.val, by omega⟩).st]!.p0.toNat + (snap ⟨i.val, by omega⟩).j.toNat ∧
              (pk.kind = .m570Loop → (snap ⟨i.val, by omega⟩).j = (snap ⟨i.val, by omega⟩).mem0 570))) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨fun _ => some (progressOf cert (snap 0) []), fun i => by fin_cases i; exact hInv0,
        fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨pPrev, hPrevInv, hPrevStep⟩ := ih (by omega)
      have hStepK := hSteps ⟨k, by omega⟩
      obtain ⟨pNew, hNewInv, hLeK, hPushK⟩ :=
        execInv_step (hPrevInv ⟨k, by omega⟩) hStepK.2.1 hStepK.2.2
      let pNext : Fin (k + 2) → Option (ℕ × ℕ × ℕ) := fun i =>
        if hi : i.val ≤ k then pPrev ⟨i.val, by omega⟩ else pNew
      refine ⟨pNext, fun i => ?_, fun i => ?_⟩
      · dsimp only [pNext]; split_ifs with hi
        · exact hPrevInv ⟨i.val, by omega⟩
        · have hiEq : i.val = k + 1 := by omega
          have hSnapEq : (⟨i.val, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).succ := Fin.ext hiEq
          rw [hSnapEq]; exact hNewInv
      · by_cases hi : i.val < k
        · have h1 : pNext i.castSucc = pPrev ⟨i.val, by omega⟩ := by dsimp only [pNext]; simp [show i.val ≤ k by omega]
          have h2 : pNext i.succ = pPrev ⟨i.val + 1, by omega⟩ := by dsimp only [pNext]; simp [show i.val + 1 ≤ k by omega]
          rw [h1, h2]; exact hPrevStep ⟨i.val, hi⟩
        · have hiEq : i.val = k := by omega
          have h1 : pNext i.castSucc = pPrev ⟨k, by omega⟩ := by dsimp only [pNext]; simp [hiEq]
          have h2 : pNext i.succ = pNew := by dsimp only [pNext]; simp [show ¬ i.val + 1 ≤ k by omega]
          rw [h1, h2]
          have hSnapEq : (⟨i.val, by omega⟩ : Fin (N + 1)) = (⟨k, by omega⟩ : Fin N).castSucc := Fin.ext hiEq
          rw [hSnapEq]; exact ⟨hLeK, hPushK⟩
  obtain ⟨pOf, _, hStepProp⟩ := hChain N (le_refl N)
  have hMono : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b ≤ N),
      optLex3Le (pOf ⟨a, by omega⟩) (pOf ⟨b, by omega⟩) := by
    intro a b ha hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact optLex3Le_refl _
    | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact optLex3Le_refl _
      · exact optLex3Le_trans (ih (by omega) (by omega)) (hStepProp ⟨b, by omega⟩).1
  refine ⟨fun t hOp => ?_, fun t1 t2 hOp1 hOp2 hEqReg => ?_⟩
  · have hp := (hStepProp t).2 hOp
    exact ⟨hp.2.1, hp.2.2.1⟩
  · by_contra hne
    have hOrder : ∀ (u v : Fin N), u.val < v.val →
        pt[(snap u.castSucc).st]!.op = opChDagPush →
        pt[(snap v.castSucc).st]!.op = opChDagPush →
        pt[(snap u.castSucc).st]!.p0.add (snap u.castSucc).j ≠
          pt[(snap v.castSucc).st]!.p0.add (snap v.castSucc).j := by
      intro u v huv hOu hOv hEq
      have hpu := (hStepProp u).2 hOu
      have hpv := (hStepProp v).2 hOv
      obtain ⟨hLtu, _, _, ep1, pk1, hE1, hpEq1, hSt1, hR1a, hR1b, hNW1, hM1⟩ := hpu
      obtain ⟨_, _, _, ep2, pk2, hE2, hpEq2, hSt2, hR2a, hR2b, hNW2, hM2⟩ := hpv
      have hLtUV : optLex3Lt (pOf u.castSucc) (pOf v.castSucc) :=
        optLex3Lt_of_lt_of_le hLtu (hMono (u.val + 1) v.val (by omega) (by omega))
      rw [hpEq1, hpEq2] at hLtUV
      dsimp only [optLex3Lt, lex3Lt, mainProgress] at hLtUV
      rw [hE1, hE2] at hLtUV; dsimp only at hLtUV
      have hEqNat : (pt[(snap ⟨u.val, by omega⟩).st]!.p0.add (snap ⟨u.val, by omega⟩).j).toNat =
          (pt[(snap ⟨v.val, by omega⟩).st]!.p0.add (snap ⟨v.val, by omega⟩).j).toNat :=
        congrArg Goldilocks.toNat hEq
      rcases hLtUV with hEpLt | ⟨hEpEq, hIterLt | ⟨_, hPhLt⟩⟩
      · have hDisj := epochInfo_ne_epoch_disjoint spec.hPushes hE1 hE2 (by omega)
        omega
      · have hPkEq : pk1 = pk2 := epochInfo_eq_epoch_eq_pk hE1 (hEpEq ▸ hE2)
        subst hPkEq
        have hStEq : (snap ⟨u.val, by omega⟩).st = (snap ⟨v.val, by omega⟩).st := hSt1.symm.trans hSt2
        rw [hNW1, hNW2, hStEq] at hEqNat
        cases hKind : pk1.kind with
        | single => simp only [hKind] at hIterLt; omega
        | jLoop => simp only [hKind] at hIterLt; omega
        | m570Loop =>
          simp only [hKind] at hIterLt
          have hj1 := hM1 hKind; have hj2 := hM2 hKind
          rw [hj1, hj2] at hEqNat; omega
      · omega
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hOrder t1 t2 hlt hOp1 hOp2 hEqReg
    · exact hOrder t2 t1 hgt hOp2 hOp1 hEqReg.symm

/-! ## 5. Strict Axiom Audit Fence (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.checkDagPushSafe_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkDagPushSafe_sound

end Cryptix.CertiWHIR.Exec.TraceExtract
