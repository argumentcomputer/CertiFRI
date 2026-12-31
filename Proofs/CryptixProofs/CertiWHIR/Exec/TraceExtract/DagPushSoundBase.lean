/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/DagPushSoundBase.lean
  ----------------------------------------------------------------------
  Soundness foundation for the 1-pass PCC `OP_CH_DAG_PUSH` static safety verifier (`DagPushSafe`):
  1. `BinMap` get/set axioms & unconditional `SatV`/`SatA` monotonicity of `leVal`/`joinVal`/`joinState`.
  2. Single-pass post-fixpoint extraction (`checkOnePassList_spec` → `CheckSafeSpec`).
  3. `checkPushSpecs` & `epochInfo` disjointness/range/phase lemmas.
  4. `SatA` transfer lemmas (`satA_setA0`, `satA_writeSlot`, `satA_writeNonSlot`, `satA_havocAllSlots`, `satA_postCall`).
  5. Call-stack invariant (`Frame`, `StackOk`) & global lexicographic progress triple (`progressOf`, `lex3Le`, `lex3Lt`).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushSafe

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.WhirVerTables
open Cryptix.CertiWHIR.Hop4Air

/-! ## 1. `BinMap` Algebra & Unconditional `SatV` / `SatA` Semantics -/

theorem BinMap.getAux_empty {α : Type} (d k : ℕ) :
    BinMap.getAux d (.empty : BinMap α) k = none := by
  cases d <;> rfl

theorem BinMap.getAux_setAux_same {α : Type} (d : ℕ) (m : BinMap α) (k : ℕ) (v : α) :
    BinMap.getAux d (BinMap.setAux d m k v) k = some v := by
  induction d generalizing m k with
  | zero => rfl
  | succ d ih =>
    cases m with
    | empty | leaf _ =>
      unfold BinMap.setAux
      by_cases h : k % 2 = 0
      · simp only [beq_iff_eq.mpr h, ↓reduceIte, BinMap.getAux, ih]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, BinMap.getAux, ih]
    | node l r =>
      unfold BinMap.setAux
      by_cases h : k % 2 = 0
      · simp only [beq_iff_eq.mpr h, ↓reduceIte, BinMap.getAux, ih]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, BinMap.getAux, ih]

theorem BinMap.getAux_setAux_ne {α : Type} (d : ℕ) (m : BinMap α) (k1 k2 : ℕ) (v : α)
    (h1 : k1 < 2 ^ d) (h2 : k2 < 2 ^ d) (hne : k1 ≠ k2) :
    BinMap.getAux d (BinMap.setAux d m k1 v) k2 = BinMap.getAux d m k2 := by
  induction d generalizing m k1 k2 with
  | zero => simp at h1 h2; omega
  | succ d ih =>
    have hd1 : k1 / 2 < 2 ^ d := by rw [Nat.pow_succ] at h1; omega
    have hd2 : k2 / 2 < 2 ^ d := by rw [Nat.pow_succ] at h2; omega
    cases m with
    | empty =>
      unfold BinMap.setAux
      by_cases hp1 : k1 % 2 = 0 <;> by_cases hp2 : k2 % 2 = 0
      · simp only [beq_iff_eq.mpr hp1, beq_iff_eq.mpr hp2, ↓reduceIte, BinMap.getAux]
        exact (ih .empty (k1 / 2) (k2 / 2) hd1 hd2 (by omega)).trans (BinMap.getAux_empty d _)
      · simp only [beq_iff_eq.mpr hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
      · simp only [beq_false_of_ne hp1, beq_iff_eq.mpr hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
      · simp only [beq_false_of_ne hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
        exact (ih .empty (k1 / 2) (k2 / 2) hd1 hd2 (by omega)).trans (BinMap.getAux_empty d _)
    | leaf w =>
      unfold BinMap.setAux
      by_cases hp1 : k1 % 2 = 0 <;> by_cases hp2 : k2 % 2 = 0
      · simp only [beq_iff_eq.mpr hp1, beq_iff_eq.mpr hp2, ↓reduceIte, BinMap.getAux]
        exact (ih .empty (k1 / 2) (k2 / 2) hd1 hd2 (by omega)).trans (BinMap.getAux_empty d _)
      · simp only [beq_iff_eq.mpr hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
      · simp only [beq_false_of_ne hp1, beq_iff_eq.mpr hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
      · simp only [beq_false_of_ne hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
        exact (ih .empty (k1 / 2) (k2 / 2) hd1 hd2 (by omega)).trans (BinMap.getAux_empty d _)
    | node l r =>
      unfold BinMap.setAux
      by_cases hp1 : k1 % 2 = 0 <;> by_cases hp2 : k2 % 2 = 0
      · simp only [beq_iff_eq.mpr hp1, beq_iff_eq.mpr hp2, ↓reduceIte, BinMap.getAux]
        exact ih l (k1 / 2) (k2 / 2) hd1 hd2 (by omega)
      · simp only [beq_iff_eq.mpr hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
      · simp only [beq_false_of_ne hp1, beq_iff_eq.mpr hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
      · simp only [beq_false_of_ne hp1, beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, BinMap.getAux]
        exact ih r (k1 / 2) (k2 / 2) hd1 hd2 (by omega)

theorem BinMap.get_set_same {α : Type} (m : BinMap α) (k : ℕ) (v : α) :
    (m.set k v).get k = some v :=
  BinMap.getAux_setAux_same 11 m k v

theorem BinMap.get_set_ne {α : Type} (m : BinMap α) {k1 k2 : ℕ} (v : α)
    (h1 : k1 < 2048) (h2 : k2 < 2048) (hne : k1 ≠ k2) :
    (m.set k1 v).get k2 = m.get k2 :=
  BinMap.getAux_setAux_ne 11 m k1 k2 v h1 h2 hne

/-- Unconditional concrete semantics of `ValDom` (so `joinVal` is unconditionally sound even if an
unreachable `cert.hints` entry contains an arbitrary `.mh` constructor; `safeAddrVal` and `addVal`
explicitly enforce the disjointness bounds `384 ≤ lM`, `hM ≤ 559`, `596 ≤ lH`, `hH ≤ maxBound`). -/
def SatV (v : ValDom) (x : Goldilocks) : Prop :=
  match v with
  | .top => True
  | .iv lo hi => lo ≤ x.toNat ∧ x.toNat ≤ hi ∧ hi ≤ maxBound
  | .mh lM hM lH hH =>
    (lM ≤ x.toNat ∧ x.toNat ≤ hM) ∨ (lH ≤ x.toNat ∧ x.toNat ≤ hH)

theorem satV_of_le {a b : ValDom} {x : Goldilocks} (hle : leVal a b = true)
    (ha : SatV a x) : SatV b x := by
  cases a <;> cases b <;> simp [leVal, SatV] at hle ha ⊢ <;> omega

theorem satV_add {a b : ValDom} {x y : Goldilocks}
    (ha : SatV a x) (hb : SatV b y) : SatV (addVal a b) (x.add y) := by
  cases a <;> cases b <;> simp only [addVal, SatV] at ha hb ⊢
  · split_ifs with h
    · have hlt : x.toNat + y.toNat < glP := by unfold glP maxBound at *; rw [Goldilocks.order]; omega
      rw [gl_toNat_add_of_lt hlt]; omega
    · trivial
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt : x.toNat + y.toNat < glP := by unfold glP maxBound at *; rw [Goldilocks.order]; omega
      rw [gl_toNat_add_of_lt hlt]
      rcases hb with hb1 | hb2
      · left; omega
      · right; omega
    · trivial
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt : x.toNat + y.toNat < glP := by unfold glP maxBound at *; rw [Goldilocks.order]; omega
      rw [gl_toNat_add_of_lt hlt]
      rcases ha with ha1 | ha2
      · left; omega
      · right; omega
    · trivial

theorem satV_mul {a : ValDom} {x c : Goldilocks}
    (ha : SatV a x) : SatV (mulVal a c.toNat) (c.mul x) := by
  unfold mulVal
  by_cases hc0 : c.toNat = 0
  · simp only [hc0, beq_self_eq_true, ↓reduceIte, SatV]
    have hlt : c.toNat * x.toNat < glP := by rw [hc0, Nat.zero_mul, glP_val]; decide
    rw [gl_toNat_mul_of_lt hlt, hc0, Nat.zero_mul]; decide
  · simp only [beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte]
    cases a with
    | top => trivial
    | mh _ _ _ _ => trivial
    | iv l h =>
      simp only [SatV] at ha ⊢
      split_ifs with hb
      · have hmul : x.toNat * c.toNat ≤ h * c.toNat := Nat.mul_le_mul_right c.toNat ha.2.1
        have hlt : c.toNat * x.toNat < glP := by
          rw [Nat.mul_comm]; unfold glP maxBound at *; rw [Goldilocks.order]; omega
        rw [gl_toNat_mul_of_lt hlt]
        exact ⟨calc l * c.toNat ≤ x.toNat * c.toNat := Nat.mul_le_mul_right c.toNat ha.1
                  _ = c.toNat * x.toNat := Nat.mul_comm _ _,
               calc c.toNat * x.toNat = x.toNat * c.toNat := Nat.mul_comm _ _
                  _ ≤ h * c.toNat := hmul,
               hb⟩
      · trivial

theorem safeAddrVal_disjoint_satV {v : ValDom} {x : Goldilocks}
    (hsafe : safeAddrVal v = true) (hv : SatV v x) :
    slotBitOfNat? x.toNat = none := by
  cases v with
  | top => simp [safeAddrVal] at hsafe
  | mh lM hM lH hH =>
    simp only [safeAddrVal, decide_eq_true_eq] at hsafe
    simp only [SatV] at hv
    have hne : x.toNat ∉ [370, 371, 372, 373, 374, 375, 377, 383, 560, 561, 567, 568, 569, 570, 571, 574, 575, 576, 579, 589, 595] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    unfold slotBitOfNat?; split <;> simp_all
  | iv l h =>
    simp only [safeAddrVal, decide_eq_true_eq] at hsafe
    simp only [SatV] at hv
    have hne : x.toNat ∉ [370, 371, 372, 373, 374, 375, 377, 383, 560, 561, 567, 568, 569, 570, 571, 574, 575, 576, 579, 589, 595] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    unfold slotBitOfNat?; split <;> simp_all

theorem satV_join_left {a b : ValDom} {x : Goldilocks} (ha : SatV a x) :
    SatV (joinVal a b) x := by
  cases a <;> cases b
  · simp only [joinVal, SatV] at ha ⊢
    split_ifs with h1 h2 h3
    · exact Or.inl ⟨ha.1, ha.2.1⟩
    · exact Or.inr ⟨ha.1, ha.2.1⟩
    · exact ⟨le_trans (Nat.min_le_left _ _) ha.1, le_trans ha.2.1 (Nat.le_max_left _ _), h3⟩
    · trivial
  · simp only [joinVal, SatV] at ha ⊢
    split_ifs with h1 h2
    · exact Or.inl ⟨le_trans (Nat.min_le_right _ _) ha.1, le_trans ha.2.1 (Nat.le_max_right _ _)⟩
    · exact Or.inr ⟨le_trans (Nat.min_le_right _ _) ha.1, le_trans ha.2.1 (Nat.le_max_right _ _)⟩
    · trivial
  · trivial
  · simp only [joinVal, SatV] at ha ⊢
    split_ifs with h1 h2
    · rcases ha with hl | hr
      · exact Or.inl ⟨le_trans (Nat.min_le_left _ _) hl.1, le_trans hl.2 (Nat.le_max_left _ _)⟩
      · exact Or.inr hr
    · rcases ha with hl | hr
      · exact Or.inl hl
      · exact Or.inr ⟨le_trans (Nat.min_le_left _ _) hr.1, le_trans hr.2 (Nat.le_max_left _ _)⟩
    · trivial
  · simp only [joinVal, SatV] at ha ⊢
    rcases ha with hl | hr
    · exact Or.inl ⟨le_trans (Nat.min_le_left _ _) hl.1, le_trans hl.2 (Nat.le_max_left _ _)⟩
    · exact Or.inr ⟨le_trans (Nat.min_le_left _ _) hr.1, le_trans hr.2 (Nat.le_max_left _ _)⟩
  · trivial
  · trivial
  · trivial
  · trivial

theorem satV_join_right {a b : ValDom} {x : Goldilocks} (hb : SatV b x) :
    SatV (joinVal a b) x := by
  cases a <;> cases b
  · simp only [joinVal, SatV] at hb ⊢
    split_ifs with h1 h2 h3
    · exact Or.inr ⟨hb.1, hb.2.1⟩
    · exact Or.inl ⟨hb.1, hb.2.1⟩
    · exact ⟨le_trans (Nat.min_le_right _ _) hb.1, le_trans hb.2.1 (Nat.le_max_right _ _), h3⟩
    · trivial
  · simp only [joinVal, SatV] at hb ⊢
    split_ifs with h1 h2
    · rcases hb with hl | hr
      · exact Or.inl ⟨le_trans (Nat.min_le_left _ _) hl.1, le_trans hl.2 (Nat.le_max_left _ _)⟩
      · exact Or.inr hr
    · rcases hb with hl | hr
      · exact Or.inl hl
      · exact Or.inr ⟨le_trans (Nat.min_le_left _ _) hr.1, le_trans hr.2 (Nat.le_max_left _ _)⟩
    · trivial
  · trivial
  · simp only [joinVal, SatV] at hb ⊢
    split_ifs with h1 h2
    · exact Or.inl ⟨le_trans (Nat.min_le_right _ _) hb.1, le_trans hb.2.1 (Nat.le_max_right _ _)⟩
    · exact Or.inr ⟨le_trans (Nat.min_le_right _ _) hb.1, le_trans hb.2.1 (Nat.le_max_right _ _)⟩
    · trivial
  · simp only [joinVal, SatV] at hb ⊢
    rcases hb with hl | hr
    · exact Or.inl ⟨le_trans (Nat.min_le_right _ _) hl.1, le_trans hl.2 (Nat.le_max_right _ _)⟩
    · exact Or.inr ⟨le_trans (Nat.min_le_right _ _) hr.1, le_trans hr.2 (Nat.le_max_right _ _)⟩
  · trivial
  · trivial
  · trivial
  · trivial

/-- Concrete semantics of `AbsState` built on unconditional `SatV`. -/
def SatA (lvl : ℕ) (retTarget? : Option ℕ) (a : AbsState) (s : FsmSnap) : Prop :=
  SatV a.idx s.idx ∧ SatV a.j s.j ∧ SatV a.a0 s.a0 ∧ SatV a.a1 s.a1 ∧
  (∀ sl : SlotId, SatV (a.getSlot sl) (s.mem0 sl.toNat)) ∧
  (a.e568 = true → s.e0 = s.mem0 568) ∧
  (a.diff568 = true → (s.e0 = Goldilocks.zero ↔ s.mem0 568 = s.mem0 567)) ∧
  (a.a0diff568 = true → (s.a0 = Goldilocks.zero ↔ s.mem0 568 = s.mem0 567)) ∧
  (a.ev383 = true → (s.mem0 383).toNat % 2 = 0) ∧
  (a.a0Nz = true → s.a0 ≠ Goldilocks.zero) ∧
  (a.nz595 = true → s.mem0 595 ≠ Goldilocks.zero) ∧
  (a.a1Div595 = true → s.a1.toNat = (s.mem0 595).toNat / 256) ∧
  (a.a0Div595 = true → s.a0.toNat = (s.mem0 595).toNat / 256) ∧
  (a.a0IdxM1 = true → s.idx.toNat = s.a0.toNat + 1 ∧ s.a0.toNat < maxBound) ∧
  (a.a0Diff575 = true → (s.a0 = Goldilocks.zero ↔ s.mem0 575 = s.idx)) ∧
  (a.a1Eq373 = true → s.a1 = s.mem0 373) ∧
  (a.a0Sum373 = true → s.a0 = (s.mem0 575).add (s.mem0 373)) ∧
  (a.a0Sum973 = true → s.a0 = ((s.mem0 575).add (s.mem0 373)).add s.idx) ∧
  (a.a0EqJ = true → s.a0 = s.j) ∧
  (a.a0EqJP1 = true → s.a0 = s.j.add Goldilocks.one) ∧
  (a.jEq570 = true → s.j = s.mem0 570) ∧
  (a.a0EqRet = true → ∀ r, retTarget? = some r → s.a0.toNat = r) ∧
  (∀ sl, a.a0Slot = some sl → s.a0 = s.mem0 sl.toNat) ∧
  (a.ord567 = .le → (s.mem0 567).toNat ≤ (s.mem0 568).toNat) ∧
  (a.ord567 = .lt → (s.mem0 567).toNat < (s.mem0 568).toNat) ∧
  (a.rel561 = .r0 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat) ∧
  (a.rel561 = .r_i0 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat + (s.mem0 570).toNat) ∧
  (a.rel561 = .r_i0p1 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat + (s.mem0 570).toNat + 1) ∧
  (a.rel561 = .r_p3 → (s.mem0 561).toNat ≤ 3 * (s.mem0 589).toNat + 3) ∧
  (a.rel561 = .f_i0 → (s.mem0 561).toNat ≤ 18 + (s.mem0 570).toNat) ∧
  (a.rel561 = .f_i0p1 → (s.mem0 561).toNat ≤ 18 + (s.mem0 570).toNat + 1) ∧
  (a.rel374 = .s0 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat) ∧
  (a.rel374 = .s_i1 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat + (s.mem0 575).toNat) ∧
  (a.rel374 = .s_i1p1 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat + (s.mem0 575).toNat + 1) ∧
  (a.rel374 = .s_p4 → 488 ≤ (s.mem0 374).toNat ∧ (s.mem0 374).toNat ≤ 536 + 4 * (s.mem0 574).toNat + 4) ∧
  (a.rel569 = .l0 → (s.mem0 569).toNat ≤ 16 * (s.mem0 571).toNat) ∧
  (a.rel569 = .lp16 → (s.mem0 569).toNat ≤ 16 * ((s.mem0 571).toNat + 1)) ∧
  (∀ k, a.a0Le569 = some k → s.a0.toNat ≤ 16 * (s.mem0 571).toNat + k ∧ k ≤ 16) ∧
  (lvl > 0 → ∀ r, retTarget? = some r →
    (a.sp = .s0 → (s.mem0 (entSlotOfLvl lvl)).toNat = r) ∧
    (a.sp = .s1 → s.e0.toNat = r) ∧
    (a.sp = .s2 → (s.mem0 (retSlotOfLvl lvl)).toNat = r))

theorem satA_initMain : SatA 0 none AbsState.initMain FsmSnap.init := by
  have hz : Goldilocks.zero.toNat = 0 := rfl
  unfold SatA AbsState.initMain FsmSnap.init
  simp [SatV, hz]
  intro sl; cases sl <;> simp [AbsState.getSlot]

theorem satA_of_le {lvl : ℕ} {ret? : Option ℕ} {a b : AbsState} {s : FsmSnap}
    (hle : leState a b = true) (ha : SatA lvl ret? a s) : SatA lvl ret? b s := by
  unfold leState at hle
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hle
  rcases hle with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
    h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩,
    hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hb9⟩, hb10⟩, hb11⟩, hb12⟩, hb13⟩, hb14⟩, hb15⟩,
    hb16⟩, hb17⟩, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho7⟩
  rcases ha with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  refine ⟨satV_of_le h1 s1, satV_of_le h2 s2, satV_of_le h3 s3, satV_of_le h4 s4,
    fun sl => ?_,
    fun h => b1 (hb1.resolve_left (by simp [h])),
    fun h => b2 (hb2.resolve_left (by simp [h])),
    fun h => b3 (hb3.resolve_left (by simp [h])),
    fun h => b4 (hb4.resolve_left (by simp [h])),
    fun h => b5 (hb5.resolve_left (by simp [h])),
    fun h => b6 (hb6.resolve_left (by simp [h])),
    fun h => b7 (hb7.resolve_left (by simp [h])),
    fun h => b8 (hb8.resolve_left (by simp [h])),
    fun h => b9 (hb9.resolve_left (by simp [h])),
    fun h => b10 (hb10.resolve_left (by simp [h])),
    fun h => b11 (hb11.resolve_left (by simp [h])),
    fun h => b12 (hb12.resolve_left (by simp [h])),
    fun h => b13 (hb13.resolve_left (by simp [h])),
    fun h => b14 (hb14.resolve_left (by simp [h])),
    fun h => b15 (hb15.resolve_left (by simp [h])),
    fun h => b16 (hb16.resolve_left (by simp [h])),
    fun h => b17 (hb17.resolve_left (by simp [h])),
    fun sl hs => ?_, fun h => ?_, fun h => ?_,
    fun h => r1 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r2 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r3 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r4 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r5 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => r6 ((ho3.resolve_left (by simp [h])).trans h),
    fun h => u1 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => u2 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => u3 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => u4 ((ho4.resolve_left (by simp [h])).trans h),
    fun h => ?_, fun h => ?_, fun k hk => ?_, fun hl r hr => ?_⟩
  · cases sl
    · exact satV_of_le h5 (ssl .s373)
    · exact satV_of_le h6 (ssl .s374)
    · exact satV_of_le h7 (ssl .s375)
    · exact satV_of_le h8 (ssl .s383)
    · exact satV_of_le h9 (ssl .s560)
    · exact satV_of_le h10 (ssl .s561)
    · exact satV_of_le h11 (ssl .s567)
    · exact satV_of_le h12 (ssl .s568)
    · exact satV_of_le h13 (ssl .s569)
    · exact satV_of_le h14 (ssl .s570)
    · exact satV_of_le h15 (ssl .s571)
    · exact satV_of_le h16 (ssl .s574)
    · exact satV_of_le h17 (ssl .s575)
    · exact satV_of_le h18 (ssl .s576)
    · exact satV_of_le h19 (ssl .s579)
    · exact satV_of_le h20 (ssl .s589)
    · exact satV_of_le h21 (ssl .s595)
  · cases ha0 : a.a0Slot <;> simp [ha0, hs, leOpt] at ho1; exact o1 sl (by rw [ha0, ho1])
  · cases ha0 : a.ord567 <;> simp [ha0, h, leOrd567] at ho2
    · exact o2a ha0
    · exact Nat.le_of_lt (o2b ha0)
  · cases ha0 : a.ord567 <;> simp [ha0, h, leOrd567] at ho2; exact o2b ha0
  · cases ha0 : a.rel569 <;> simp [ha0, h, leRel569] at ho5; exact p1 ha0
  · cases ha0 : a.rel569 <;> simp [ha0, h, leRel569] at ho5
    · have := p1 ha0; omega
    · exact p2 ha0
  · cases ha0 : a.a0Le569 <;> simp [ha0, hk, leOpt] at ho6; exact p3 k (by rw [ha0, ho6])
  · have hsp' := hsp hl r hr
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases ha0 : a.sp <;> simp [ha0, h, leSavePhase] at ho7; exact hsp'.1 ha0
    · cases ha0 : a.sp <;> simp [ha0, h, leSavePhase] at ho7; exact hsp'.2.1 ha0
    · cases ha0 : a.sp <;> simp [ha0, h, leSavePhase] at ho7; exact hsp'.2.2 ha0

/-- Semantic implication between abstract states. -/
def AbsImplies (a b : AbsState) : Prop :=
  ∀ lvl ret? s, SatA lvl ret? a s → SatA lvl ret? b s

theorem absImplies_refl (a : AbsState) : AbsImplies a a := fun _ _ _ h => h

theorem absImplies_trans {a b c : AbsState} (h1 : AbsImplies a b) (h2 : AbsImplies b c) :
    AbsImplies a c := fun lvl ret? s h => h2 lvl ret? s (h1 lvl ret? s h)

theorem absImplies_of_le {a b : AbsState} (hle : leState a b = true) : AbsImplies a b :=
  fun _ _ _ h => satA_of_le hle h

private theorem eq_of_ite_eq_left {α : Type} [BEq α] {a b d x : α}
    (hd : d ≠ x) (h : (if a == b then a else d) = x) : a = x := by
  split_ifs at h
  · exact h
  · exact absurd h hd

private theorem eq_of_ite_eq_right {α : Type} [BEq α] [LawfulBEq α] {a b d x : α}
    (hd : d ≠ x) (h : (if a == b then a else d) = x) : b = x := by
  split_ifs at h with heq
  · exact (beq_iff_eq.mp heq).symm.trans h
  · exact absurd h hd

theorem absImplies_join_left (a b : AbsState) : AbsImplies a (joinState a b) := by
  intro lvl ret? s ha
  rcases ha with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  unfold SatA joinState joinOpt joinSavePhase
  dsimp only
  refine ⟨satV_join_left s1, satV_join_left s2, satV_join_left s3, satV_join_left s4,
    fun sl => ?_,
    fun h => b1 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b2 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b3 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b4 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b5 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b6 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b7 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b8 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b9 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b10 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b11 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b12 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b13 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b14 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b15 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b16 (Bool.and_eq_true _ _ |>.mp h).1,
    fun h => b17 (Bool.and_eq_true _ _ |>.mp h).1,
    fun sl hs => o1 sl (eq_of_ite_eq_left (d := none) (by simp) hs),
    fun h => ?_, fun h => ?_,
    fun h => r1 (eq_of_ite_eq_left (by decide) h),
    fun h => r2 (eq_of_ite_eq_left (by decide) h),
    fun h => r3 (eq_of_ite_eq_left (by decide) h),
    fun h => r4 (eq_of_ite_eq_left (by decide) h),
    fun h => r5 (eq_of_ite_eq_left (by decide) h),
    fun h => r6 (eq_of_ite_eq_left (by decide) h),
    fun h => u1 (eq_of_ite_eq_left (by decide) h),
    fun h => u2 (eq_of_ite_eq_left (by decide) h),
    fun h => u3 (eq_of_ite_eq_left (by decide) h),
    fun h => u4 (eq_of_ite_eq_left (by decide) h),
    fun h => ?_, fun h => ?_,
    fun k hk => p3 k (eq_of_ite_eq_left (d := none) (by simp) hk),
    fun hl r hr => ?_⟩
  · have h := ssl sl; cases sl <;> exact satV_join_left h
  · cases ha0 : a.ord567 <;> cases hb0 : b.ord567 <;> simp [joinOrd567, ha0, hb0] at h
    · exact o2a ha0
    · exact o2a ha0
    · exact Nat.le_of_lt (o2b ha0)
  · cases ha0 : a.ord567 <;> cases hb0 : b.ord567 <;> simp [joinOrd567, ha0, hb0] at h
    exact o2b ha0
  · cases ha0 : a.rel569 <;> cases hb0 : b.rel569 <;> simp [joinRel569, ha0, hb0] at h
    exact p1 ha0
  · cases ha0 : a.rel569 <;> cases hb0 : b.rel569 <;> simp [joinRel569, ha0, hb0] at h
    · have := p1 ha0; omega
    · exact p2 ha0
    · exact p2 ha0
  · have hsp' := hsp hl r hr
    exact ⟨fun h => hsp'.1 (eq_of_ite_eq_left (by decide) h),
           fun h => hsp'.2.1 (eq_of_ite_eq_left (by decide) h),
           fun h => hsp'.2.2 (eq_of_ite_eq_left (by decide) h)⟩

theorem absImplies_join_right (a b : AbsState) : AbsImplies b (joinState a b) := by
  intro lvl ret? s hb
  rcases hb with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  unfold SatA joinState joinOpt joinSavePhase
  dsimp only
  refine ⟨satV_join_right s1, satV_join_right s2, satV_join_right s3, satV_join_right s4,
    fun sl => ?_,
    fun h => b1 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b2 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b3 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b4 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b5 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b6 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b7 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b8 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b9 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b10 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b11 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b12 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b13 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b14 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b15 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b16 (Bool.and_eq_true _ _ |>.mp h).2,
    fun h => b17 (Bool.and_eq_true _ _ |>.mp h).2,
    fun sl hs => o1 sl (eq_of_ite_eq_right (d := none) (by simp) hs),
    fun h => ?_, fun h => ?_,
    fun h => r1 (eq_of_ite_eq_right (by decide) h),
    fun h => r2 (eq_of_ite_eq_right (by decide) h),
    fun h => r3 (eq_of_ite_eq_right (by decide) h),
    fun h => r4 (eq_of_ite_eq_right (by decide) h),
    fun h => r5 (eq_of_ite_eq_right (by decide) h),
    fun h => r6 (eq_of_ite_eq_right (by decide) h),
    fun h => u1 (eq_of_ite_eq_right (by decide) h),
    fun h => u2 (eq_of_ite_eq_right (by decide) h),
    fun h => u3 (eq_of_ite_eq_right (by decide) h),
    fun h => u4 (eq_of_ite_eq_right (by decide) h),
    fun h => ?_, fun h => ?_,
    fun k hk => p3 k (eq_of_ite_eq_right (d := none) (by simp) hk),
    fun hl r hr => ?_⟩
  · have h := ssl sl; cases sl <;> exact satV_join_right h
  · cases ha0 : a.ord567 <;> cases hb0 : b.ord567 <;> simp [joinOrd567, ha0, hb0] at h
    · exact o2a hb0
    · exact Nat.le_of_lt (o2b hb0)
    · exact o2a hb0
  · cases ha0 : a.ord567 <;> cases hb0 : b.ord567 <;> simp [joinOrd567, ha0, hb0] at h
    exact o2b hb0
  · cases ha0 : a.rel569 <;> cases hb0 : b.rel569 <;> simp [joinRel569, ha0, hb0] at h
    exact p1 hb0
  · cases ha0 : a.rel569 <;> cases hb0 : b.rel569 <;> simp [joinRel569, ha0, hb0] at h
    · exact p2 hb0
    · have := p1 hb0; omega
    · exact p2 hb0
  · have hsp' := hsp hl r hr
    exact ⟨fun h => hsp'.1 (eq_of_ite_eq_right (by decide) h),
           fun h => hsp'.2.1 (eq_of_ite_eq_right (by decide) h),
           fun h => hsp'.2.2 (eq_of_ite_eq_right (by decide) h)⟩

/-! ## 2. Single-Pass Post-Fixpoint Extraction (`checkDagPushSafe` → `CheckSafeSpec`) -/

/-- Pointwise semantic inclusion on `BinMap AbsState` for indices `< 2048`. -/
def MapSemLe (m1 m2 : BinMap AbsState) : Prop :=
  ∀ k < 2048, ∀ s1, m1.get k = some s1 → ∃ s2, m2.get k = some s2 ∧ AbsImplies s1 s2

theorem mapSemLe_refl (m : BinMap AbsState) : MapSemLe m m :=
  fun _ _ s1 h => ⟨s1, h, absImplies_refl s1⟩

theorem mapSemLe_trans {m1 m2 m3 : BinMap AbsState} (h1 : MapSemLe m1 m2) (h2 : MapSemLe m2 m3) :
    MapSemLe m1 m3 := fun k hk s1 hs1 => by
  obtain ⟨s2, hs2, hi1⟩ := h1 k hk s1 hs1
  obtain ⟨s3, hs3, hi2⟩ := h2 k hk s2 hs2
  exact ⟨s3, hs3, absImplies_trans hi1 hi2⟩

private theorem mem_emit1_lt {ptSize rej dst : ℕ} {sout : AbsState} {inc okE : Bool}
    {outs : List (ℕ × AbsState × Bool)} {p : ℕ × AbsState × Bool}
    (hE : (if okE = true then some (if dst ≥ ptSize || dst == rej then [] else [(dst, sout, inc)])
           else none) = some outs)
    (hp : p ∈ outs) : p.1 < ptSize ∧ p.1 ≠ rej := by
  cases okE
  · cases hE
  · cases hE
    cases h2 : (decide (dst ≥ ptSize) || dst == rej)
    · rw [h2] at hp
      have hpe : p = (dst, sout, inc) := List.mem_singleton.mp hp
      rw [hpe]; dsimp only
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h2
      omega
    · rw [h2] at hp; cases hp

private theorem mem_two_emit_lt {ptSize rej d1 d2 : ℕ} {s1 s2 : AbsState}
    {dead1 : Bool} {outs : List (ℕ × AbsState × Bool)} {p : ℕ × AbsState × Bool}
    (hE : outs =
      (if dead1 || d1 ≥ ptSize || d1 == rej then [] else [(d1, s1, false)]) ++
      (if d2 ≥ ptSize || d2 == rej then [] else [(d2, s2, false)]))
    (hp : p ∈ outs) : p.1 < ptSize ∧ p.1 ≠ rej := by
  subst hE
  rcases List.mem_append.mp hp with hp | hp
  · cases h : (dead1 || decide (d1 ≥ ptSize) || d1 == rej)
    · rw [h] at hp
      rw [List.mem_singleton.mp hp]; dsimp only
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h; omega
    · rw [h] at hp; cases hp
  · cases h : (decide (d2 ≥ ptSize) || d2 == rej)
    · rw [h] at hp
      rw [List.mem_singleton.mp hp]; dsimp only
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h; omega
    · rw [h] at hp; cases hp

theorem stepOne_outs_lt {ptSize memSize : ℕ} {cert : DagPushCert} {u : ℕ} {e : PhaseEntry}
    {s : AbsState} {outs : List (ℕ × AbsState × Bool)}
    (h : stepOne ptSize memSize cert u e s = some outs) :
    ∀ p ∈ outs, p.1 < ptSize ∧ p.1 ≠ cert.rejectSt := by
  intro p hp
  unfold stepOne at h
  dsimp only at h
  have hNil : ∀ (b : Bool), (if b = true then some ([] : List (ℕ × AbsState × Bool)) else none) = some outs → False := by
    intro b hb; cases b <;> cases hb; cases hp
  cases h1 : (e.op == opFsmHaltAccept)
  case true => rw [h1] at h; simp only [↓reduceIte] at h; exact absurd (hNil _ h) id
  rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases h2 : (e.op == opFsmRetA0)
  case true => rw [h2] at h; simp only [↓reduceIte] at h; exact absurd (hNil _ h) id
  rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases h3 : (e.op == opChDagPush)
  case true =>
    rw [h3] at h; simp only [↓reduceIte] at h
    cases hpk : (if (cert.subInfo u).1 > 0 then (0, 0, none) else cert.epochInfo u).2.2 with
    | none => rw [hpk] at h; cases h
    | some pk =>
      rw [hpk] at h; dsimp only at h
      have hPush : ∀ (okR okP : Bool) (st : AbsState),
          (if (okR && if decide (e.nxt ≥ ptSize) || e.nxt == cert.rejectSt then false else okP) = true
           then some [(e.nxt, st, false)] else none) = some outs → p.1 < ptSize ∧ p.1 ≠ cert.rejectSt := by
        intro okR okP st hE
        cases hN : (decide (e.nxt ≥ ptSize) || e.nxt == cert.rejectSt)
        · cases okR <;> cases okP <;> simp only [hN, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true] at hE <;> cases hE
          rw [List.mem_singleton.mp hp]; dsimp only
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hN; omega
        · simp only [hN, ↓reduceIte, Bool.and_false, Bool.false_eq_true] at hE; cases hE
      exact hPush _ _ _ h
  rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hIfT : ∀ {b : Bool} {a c : StepResult}, b = true → (if b = true then a else c) = some outs → a = some outs := by
    intro b a c hb hr; subst hb; exact hr
  have hIfF : ∀ {b : Bool} {a c : StepResult}, b = false → (if b = true then a else c) = some outs → c = some outs := by
    intro b a c hb hr; subst hb; exact hr
  have hIfSome : ∀ (b : Bool) (a : StepResult), (if b = true then a else none) = some outs → a = some outs := by
    intro b a hr; cases b; cases hr; exact hr
  cases h4 : (e.op == opMStoreImm && (e.p0.toNat == 370 || e.p0.toNat == 371 || e.p0.toNat == 372))
  case true =>
    have h := hIfT h4 h
    cases hpre : cert.subPreOf? e.nxt with
    | none => rw [hpre] at h; cases h
    | some pre =>
      rw [hpre] at h; dsimp only at h
      exact mem_emit1_lt (hIfSome _ _ h) hp
  have h := hIfF h4 h
  cases h5 : (decide ((cert.subInfo u).1 > 0) && (s.sp == .s0))
  case true =>
    have h := hIfT h5 h
    exact mem_emit1_lt (hIfSome _ _ h) hp
  have h := hIfF h5 h
  cases h6 : (decide ((cert.subInfo u).1 > 0) && (s.sp == .s1))
  case true =>
    have h := hIfT h6 h
    exact mem_emit1_lt (hIfSome _ _ h) hp
  have h := hIfF h6 h
  have hIfNone : ∀ {b : Bool} {a : StepResult}, (if b = true then none else a) = some outs → a = some outs := by
    intro b a hr; cases b; exact hr; cases hr
  have hIf2 : ∀ {b : Bool} {a c : StepResult}, (if b = true then a else c) = some outs →
      a = some outs ∨ c = some outs := by
    intro b a c hr; cases b; exact Or.inr hr; exact Or.inl hr
  have h := hIfNone h
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h
  · rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
    rcases hIf2 h with h | h
    · cases hSl : SlotId.ofNat? e.p0.toNat <;> (rw [hSl] at h; exact mem_emit1_lt h hp)
    · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h
  · have h := hIfNone h
    cases hSl : SlotId.ofNat? e.p0.toNat
    · rw [hSl] at h; exact mem_emit1_lt h hp
    · rw [hSl] at h; exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h
  · cases hSl : SlotId.ofNat? e.p0.toNat
    · rw [hSl] at h; exact mem_emit1_lt h hp
    · rw [hSl] at h; exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt h hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h
  · have h := hIfSome _ _ (hIfNone h); cases h; exact mem_two_emit_lt (dead1 := false) (by simp only [Bool.false_or]; rfl) hp
  rcases hIf2 h with h | h; · exact mem_emit1_lt (hIfNone h) hp
  rcases hIf2 h with h | h
  · have h := hIfSome _ _ h; cases h; exact mem_two_emit_lt rfl hp
  rcases hIf2 h with h | h
  · rcases hIf2 h with h | h
    · cases hSl : SlotId.ofNat? e.p0.toNat
      · rw [hSl] at h; exact mem_emit1_lt h hp
      · rw [hSl] at h; exact mem_emit1_lt (hIfNone h) hp
    · exact mem_emit1_lt (hIfNone (hIfNone h)) hp
  cases h

theorem applyOuts_spec {fixed : BinMap AbsState} {u : ℕ}
    (outs : List (ℕ × AbsState × Bool)) (acc : BinMap AbsState) {acc' : BinMap AbsState}
    (hLt : ∀ p ∈ outs, p.1 < 2048)
    (hFixAgree : ∀ k < 2048, ∀ sd, fixed.get k = some sd → acc.get k = some sd)
    (hApp : applyOuts fixed u outs acc = some acc') :
    MapSemLe acc acc' ∧
    (∀ k < 2048, k ≤ u → acc'.get k = acc.get k) ∧
    (∀ k < 2048, ∀ sd, fixed.get k = some sd → acc'.get k = some sd) ∧
    (∀ p ∈ outs, ∃ sd, acc'.get p.1 = some sd ∧ AbsImplies p.2.1 sd) := by
  induction outs generalizing acc with
  | nil =>
    cases hApp
    exact ⟨mapSemLe_refl _, fun _ _ _ => rfl, hFixAgree, fun _ hp => nomatch hp⟩
  | cons p rest ih =>
    rcases p with ⟨dst, sout, inc⟩
    have hDstLt : dst < 2048 := hLt _ (List.mem_cons_self ..)
    have hRestLt : ∀ q ∈ rest, q.1 < 2048 := fun q hq => hLt q (List.mem_cons_of_mem _ hq)
    unfold applyOuts at hApp
    cases hFixD : fixed.get dst with
    | some sd =>
      rw [hFixD] at hApp; dsimp only at hApp
      by_cases hLe : leState sout sd = true
      · simp only [hLe, ↓reduceIte] at hApp
        obtain ⟨hM, hLeU, hFA, hRest⟩ := ih acc hRestLt hFixAgree hApp
        refine ⟨hM, hLeU, hFA, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨sd, hFA dst hDstLt sd hFixD, absImplies_of_le hLe⟩
        · exact hRest q hq
      · simp only [hLe] at hApp; cases hApp
    | none =>
      rw [hFixD] at hApp; dsimp only at hApp
      by_cases hUD : u < dst
      · simp only [hUD, ↓reduceIte] at hApp
        let v' := match acc.get dst with | none => sout | some prev => joinState prev sout
        let acc1 := acc.set dst v'
        have hM01 : MapSemLe acc acc1 := fun k hk s1 hs1 => by
          by_cases hkd : k = dst
          · subst hkd; refine ⟨v', BinMap.get_set_same acc k v', ?_⟩
            dsimp only [v']; rw [hs1]; exact absImplies_join_left s1 sout
          · exact ⟨s1, by rw [BinMap.get_set_ne acc v' hDstLt hk (Ne.symm hkd)]; exact hs1, absImplies_refl s1⟩
        have hFA1 : ∀ k < 2048, ∀ sd, fixed.get k = some sd → acc1.get k = some sd := fun k hk sd hfk => by
          have hne : dst ≠ k := by intro heq; subst heq; rw [hFixD] at hfk; cases hfk
          rw [BinMap.get_set_ne acc v' hDstLt hk hne]
          exact hFixAgree k hk sd hfk
        have hSoutV : AbsImplies sout v' := by
          dsimp only [v']; cases acc.get dst with
          | none => exact absImplies_refl sout
          | some prev => exact absImplies_join_right prev sout
        obtain ⟨hM1, hLeU1, hFA', hRest⟩ := ih acc1 hRestLt hFA1 hApp
        refine ⟨mapSemLe_trans hM01 hM1, fun k hk hku => ?_, hFA', fun q hq => ?_⟩
        · rw [hLeU1 k hk hku, BinMap.get_set_ne acc v' hDstLt hk (by omega)]
        · rcases List.mem_cons.mp hq with rfl | hq
          · obtain ⟨sd, hsd, hImp⟩ := hM1 dst hDstLt v' (BinMap.get_set_same acc dst v')
            exact ⟨sd, hsd, absImplies_trans hSoutV hImp⟩
          · exact hRest q hq
      · simp only [hUD, ↓reduceIte] at hApp; cases hApp

theorem checkOnePassList_spec {ptSz memSize : ℕ} {cert : DagPushCert} {fixed : BinMap AbsState}
    (u : ℕ) (es : List PhaseEntry) (acc : BinMap AbsState) {finalInv : BinMap AbsState}
    (hPtLt : ptSz < 2048)
    (hFixAgree : ∀ k < 2048, ∀ sd, fixed.get k = some sd → acc.get k = some sd)
    (hRun : checkOnePassList ptSz memSize cert fixed u es acc = some finalInv) :
    MapSemLe acc finalInv ∧
    (∀ k < 2048, k < u → finalInv.get k = acc.get k) ∧
    (∀ k < 2048, ∀ sd, fixed.get k = some sd → finalInv.get k = some sd) ∧
    (∀ (i : ℕ) (hi : i < es.length),
      let v := u + i
      let e := es[i]'hi
      (v = cert.rejectSt → e.op = opMRegLin ∧ e.nxt = cert.rejectSt + 1) ∧
      (v = cert.rejectSt + 1 → e.op = opFsmHaltAccept) ∧
      (v ≠ cert.rejectSt → v ≠ cert.rejectSt + 1 → v < 2048 →
        ∀ s, finalInv.get v = some s →
          ∃ outs, stepOne ptSz memSize cert v e s = some outs ∧
            ∀ p ∈ outs, ∃ sd, finalInv.get p.1 = some sd ∧ AbsImplies p.2.1 sd)) := by
  induction es generalizing u acc with
  | nil =>
    cases hRun
    exact ⟨mapSemLe_refl _, fun _ _ _ => rfl, hFixAgree, fun _ hi => nomatch hi⟩
  | cons e rest ih =>
    unfold checkOnePassList at hRun
    cases hStep : checkOnePassStep ptSz memSize cert fixed u e acc with
    | none => rw [hStep] at hRun; cases hRun
    | some acc1 =>
      rw [hStep] at hRun; dsimp only at hRun
      have hStepSpec :
          MapSemLe acc acc1 ∧
          (∀ k < 2048, k ≤ u → acc1.get k = acc.get k) ∧
          (∀ k < 2048, ∀ sd, fixed.get k = some sd → acc1.get k = some sd) ∧
          (u = cert.rejectSt → e.op = opMRegLin ∧ e.nxt = cert.rejectSt + 1) ∧
          (u = cert.rejectSt + 1 → e.op = opFsmHaltAccept) ∧
          (u ≠ cert.rejectSt → u ≠ cert.rejectSt + 1 →
            ∀ s, acc.get u = some s →
              ∃ outs, stepOne ptSz memSize cert u e s = some outs ∧
                ∀ p ∈ outs, ∃ sd, acc1.get p.1 = some sd ∧ AbsImplies p.2.1 sd) := by
        unfold checkOnePassStep at hStep
        by_cases hR1 : u = cert.rejectSt
        · simp only [beq_iff_eq.mpr hR1, ↓reduceIte] at hStep
          cases hOk : (e.op == opMRegLin && e.nxt == cert.rejectSt + 1)
          · rw [hOk] at hStep; cases hStep
          · rw [hOk] at hStep; simp only [↓reduceIte, Option.some.injEq] at hStep; subst hStep
            simp only [Bool.and_eq_true, beq_iff_eq] at hOk
            exact ⟨mapSemLe_refl _, fun _ _ _ => rfl, hFixAgree,
              fun _ => hOk, fun h => by omega, fun h => absurd hR1 h⟩
        · simp only [beq_false_of_ne hR1, Bool.false_eq_true, ↓reduceIte] at hStep
          by_cases hR2 : u = cert.rejectSt + 1
          · simp only [beq_iff_eq.mpr hR2, ↓reduceIte] at hStep
            cases hOk : (e.op == opFsmHaltAccept)
            · rw [hOk] at hStep; cases hStep
            · rw [hOk] at hStep; simp only [↓reduceIte, Option.some.injEq] at hStep; subst hStep
              exact ⟨mapSemLe_refl _, fun _ _ _ => rfl, hFixAgree,
                fun h => absurd h hR1, fun _ => beq_iff_eq.mp hOk, fun _ h => absurd hR2 h⟩
          · simp only [beq_false_of_ne hR2, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hAccU : acc.get u with
            | none =>
              rw [hAccU] at hStep; dsimp only at hStep; cases hStep
              exact ⟨mapSemLe_refl _, fun _ _ _ => rfl, hFixAgree,
                fun h => absurd h hR1, fun h => absurd h hR2, fun _ _ _ hs => by cases hs⟩
            | some s0 =>
              rw [hAccU] at hStep; dsimp only at hStep
              cases hSO : stepOne ptSz memSize cert u e s0 with
              | none => rw [hSO] at hStep; cases hStep
              | some outs =>
                rw [hSO] at hStep; dsimp only at hStep
                have hOutsLt : ∀ p ∈ outs, p.1 < 2048 := fun p hp =>
                  lt_trans (stepOne_outs_lt hSO p hp).1 hPtLt
                obtain ⟨hM01, hLeU1, hFA1, hOut1⟩ := applyOuts_spec outs acc hOutsLt hFixAgree hStep
                refine ⟨hM01, hLeU1, hFA1, fun h => absurd h hR1, fun h => absurd h hR2,
                  fun _ _ s hs => ?_⟩
                have hsEq : s0 = s := Option.some.inj hs
                subst hsEq
                exact ⟨outs, hSO, hOut1⟩
      obtain ⟨hM01, hLeU1, hFA1, hU1, hU2, hUStep⟩ := hStepSpec
      obtain ⟨hM1F, hLeUF, hFAF, hRest⟩ := ih (u + 1) acc1 hFA1 hRun
      refine ⟨mapSemLe_trans hM01 hM1F, fun k hk hku => ?_, hFAF, fun i hi => ?_⟩
      · rw [hLeUF k hk (by omega), hLeU1 k hk (by omega)]
      · cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          refine ⟨hU1, hU2, fun hne1 hne2 huLt s hsF => ?_⟩
          have hsAcc : acc.get u = some s := by
            rw [← hLeU1 u huLt (le_refl u), ← hLeUF u huLt (by omega)]; exact hsF
          obtain ⟨outs, hSO, hOut1⟩ := hUStep hne1 hne2 s hsAcc
          refine ⟨outs, hSO, fun p hp => ?_⟩
          obtain ⟨sd1, hsd1, hImp1⟩ := hOut1 p hp
          have hpLt : p.1 < 2048 := lt_trans (stepOne_outs_lt hSO p hp).1 hPtLt
          obtain ⟨sd, hsd, hImp2⟩ := hM1F p.1 hpLt sd1 hsd1
          exact ⟨sd, hsd, absImplies_trans hImp1 hImp2⟩
        | succ i' =>
          have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
          have hIdx : u + (i' + 1) = (u + 1) + i' := by omega
          simpa only [List.getElem_cons_succ, hIdx] using hRest i' hi'

/-- Unpacked semantic post-fixpoint specification (`Prop`) extracted from `checkDagPushSafe pt memSize cert = true`. -/
structure CheckSafeSpec (pt : Array PhaseEntry) (memSize : ℕ) (cert : DagPushCert)
    (inv : BinMap AbsState) : Prop where
  hMemLe : memSize ≤ 65536
  hPtLt : pt.size < 2048
  hSubPos : 0 < cert.subStart
  hSubLe : cert.subStart ≤ pt.size
  hRejNe0 : cert.rejectSt ≠ 0
  hRejLt : cert.rejectSt + 1 < pt.size
  hPushes : checkPushSpecs cert.pushes = true
  hRej1 : pt[cert.rejectSt]!.op = opMRegLin ∧ pt[cert.rejectSt]!.nxt = cert.rejectSt + 1
  hRej2 : pt[cert.rejectSt + 1]!.op = opFsmHaltAccept
  hInv0 : ∃ s0, inv.get 0 = some s0 ∧ AbsImplies AbsState.initMain s0
  hSubPres : ∀ ent pre, cert.subPreOf? ent = some pre → ent < 2048 →
    ∃ s, inv.get ent = some s ∧ AbsImplies pre s
  hStepAt : ∀ u (_ : u < pt.size), u ≠ cert.rejectSt → u ≠ cert.rejectSt + 1 →
    ∀ s, inv.get u = some s →
      ∃ outs, stepOne pt.size memSize cert u pt[u]! s = some outs ∧
        ∀ p ∈ outs, ∃ sd, inv.get p.1 = some sd ∧ AbsImplies p.2.1 sd

theorem subPreOf?_mem {l : List (ℕ × AbsState)} {ent : ℕ} {pre : AbsState}
    (h : DagPushCert.subPreOf?.go ent l = some pre) : (ent, pre) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, st⟩
    unfold DagPushCert.subPreOf?.go at h
    by_cases hk : k = ent
    · simp only [beq_iff_eq.mpr hk, ↓reduceIte] at h
      cases h; subst hk; exact List.mem_cons_self ..
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem checkSafeSpec_of_checkDagPushSafe {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert}
    (hSafe : checkDagPushSafe pt memSize cert = true) :
    ∃ inv, CheckSafeSpec pt memSize cert inv := by
  unfold checkDagPushSafe at hSafe
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hSafe
  rcases hSafe with ⟨hHdr, finalInv, hRun⟩
  unfold checkDagPushSafeHeader at hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
  rcases hHdr with ⟨⟨⟨⟨hMemLe, hPtLt, hSubPos, hSubLe, hRejNe0, hRejLt⟩, hPushes⟩, h0⟩, hPresAll⟩
  obtain ⟨_, _, hFixFinal, hSteps⟩ :=
    checkOnePassList_spec 0 pt.toList (buildFixedMap cert) hPtLt (fun _ _ _ h => h) hRun
  have hRej1 : pt[cert.rejectSt]!.op = opMRegLin ∧ pt[cert.rejectSt]!.nxt = cert.rejectSt + 1 := by
    have hlt : cert.rejectSt < pt.toList.length := by rw [Array.length_toList]; omega
    have h := (hSteps cert.rejectSt hlt).1 (by omega)
    have hGet : pt.toList[cert.rejectSt]'hlt = pt[cert.rejectSt]! := by
      rw [getElem!_pos pt cert.rejectSt (by omega)]; rfl
    rwa [hGet] at h
  have hRej2 : pt[cert.rejectSt + 1]!.op = opFsmHaltAccept := by
    have hlt : cert.rejectSt + 1 < pt.toList.length := by rw [Array.length_toList]; omega
    have h := (hSteps (cert.rejectSt + 1) hlt).2.1 (by omega)
    have hGet : pt.toList[cert.rejectSt + 1]'hlt = pt[cert.rejectSt + 1]! := by
      rw [getElem!_pos pt (cert.rejectSt + 1) (by omega)]; rfl
    rwa [hGet] at h
  refine ⟨finalInv, ⟨hMemLe, hPtLt, hSubPos, hSubLe, hRejNe0, hRejLt, hPushes, hRej1, hRej2, ?_, ?_, ?_⟩⟩
  · cases hf0 : (buildFixedMap cert).get 0 with
    | none => rw [hf0] at h0; cases h0
    | some s0 =>
      rw [hf0] at h0
      exact ⟨s0, hFixFinal 0 (by decide) s0 hf0, absImplies_of_le h0⟩
  · intro ent pre hPre hEntLt
    have hMem : (ent, pre) ∈ cert.subPres := subPreOf?_mem hPre
    have hAll := List.all_eq_true.mp hPresAll (ent, pre) hMem
    cases hfe : (buildFixedMap cert).get ent with
    | none => rw [hfe] at hAll; cases hAll
    | some s =>
      rw [hfe] at hAll
      exact ⟨s, hFixFinal ent hEntLt s hfe, absImplies_of_le hAll⟩
  · intro u hu hne1 hne2 s hs
    have hlt : u < pt.toList.length := by rw [Array.length_toList]; exact hu
    have h := (hSteps u hlt).2.2 (by omega) (by omega) (by omega) s (by simpa using hs)
    have hGet : pt.toList[u]'hlt = pt[u]! := by rw [getElem!_pos pt u hu]; rfl
    simpa [hGet] using h

/-! ## 3. `checkPushSpecs` & `epochInfo` Disjointness and Range Lemmas -/

private theorem checkSorted_spec {prevEnd : ℕ} {ps : List PushSpec}
    (h : checkPushSpecs.checkSorted prevEnd ps = true) :
    (∀ pk ∈ ps, prevEnd ≤ pk.hdr ∧ pk.hdr ≤ pk.st ∧ pk.st ≤ pk.endSt ∧ 1 ≤ pk.bound ∧
      16 ≤ pk.p0 ∧ pk.p0 + pk.bound ≤ 349) ∧
    (∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length), i < j →
      (ps[i]'hi).endSt < (ps[j]'hj).hdr) := by
  induction ps generalizing prevEnd with
  | nil => exact ⟨fun _ hp => (nomatch hp), fun _ _ hi => (nomatch hi)⟩
  | cons pk rest ih =>
    unfold checkPushSpecs.checkSorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hPrev, h1, h2, h3, h4, h5⟩, hRest⟩
    obtain ⟨hMem, hOrd⟩ := ih hRest
    refine ⟨fun q hq => ?_, fun i j hi hj hij => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hPrev, h1, h2, h3, h4, h5⟩
      · have hq' := hMem q hq; omega
    · cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hq := hMem (rest[j']'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact hOrd i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private theorem checkDisj_spec {ps : List PushSpec}
    (h : checkPushSpecs.checkDisj ps = true) :
    ∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length), i ≠ j →
      (ps[i]'hi).p0 + (ps[i]'hi).bound ≤ (ps[j]'hj).p0 ∨
      (ps[j]'hj).p0 + (ps[j]'hj).bound ≤ (ps[i]'hi).p0 := by
  induction ps with
  | nil => intro _ _ hi; nomatch hi
  | cons pk rest ih =>
    unfold checkPushSpecs.checkDisj at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro i j hi hj hne
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact h.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact (h.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))).symm
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih h.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem checkPushSpecs_bounds {ps : List PushSpec} (h : checkPushSpecs ps = true) :
    ∀ pk ∈ ps, pk.hdr ≤ pk.st ∧ pk.st ≤ pk.endSt ∧ 1 ≤ pk.bound ∧ 16 ≤ pk.p0 ∧ pk.p0 + pk.bound ≤ 349 := by
  unfold checkPushSpecs at h
  have hS := (checkSorted_spec (Bool.and_eq_true _ _ |>.mp h).1).1
  intro pk hpk; exact (hS pk hpk).2

private theorem epochInfo_go_spec (u k : ℕ) (ps : List PushSpec) :
    match DagPushCert.epochInfo.go u k ps with
    | (ep, ph, none) => ep % 2 = 0 ∧ ph = 0
    | (ep, ph, some pk) =>
      ∃ (idx : ℕ) (hidx : idx < ps.length),
        ep = 2 * (k + idx) + 1 ∧ ps[idx]'hidx = pk ∧ pk.hdr ≤ u ∧ u ≤ pk.endSt ∧
        (u = pk.st → ph = 0) := by
  induction ps generalizing k with
  | nil => simp [DagPushCert.epochInfo.go]
  | cons pk rest ih =>
    unfold DagPushCert.epochInfo.go
    by_cases h1 : u < pk.hdr
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]; exact ⟨by omega, rfl⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]
      by_cases h2 : u ≤ pk.endSt
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
        refine ⟨0, by simp, by omega, rfl, Nat.le_of_not_lt h1, h2, fun hu => ?_⟩
        cases pk.kind <;> simp [hu]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
        have hih := ih (k + 1)
        cases hG : DagPushCert.epochInfo.go u (k + 1) rest with
        | mk ep r =>
          rcases r with ⟨ph, pk?⟩
          rw [hG] at hih
          cases pk? with
          | none => exact hih
          | some q =>
            obtain ⟨idx, hidx, hep, hget, hhdr, hend, hph⟩ := hih
            exact ⟨idx + 1, Nat.succ_lt_succ hidx, by omega, hget, hhdr, hend, hph⟩

theorem epochInfo_some_spec {cert : DagPushCert} {u ep ph : ℕ} {pk : PushSpec}
    (h : cert.epochInfo u = (ep, ph, some pk)) :
    ∃ (idx : ℕ) (hidx : idx < cert.pushes.length),
      ep = 2 * idx + 1 ∧ cert.pushes[idx]'hidx = pk ∧ pk.hdr ≤ u ∧ u ≤ pk.endSt ∧
      (u = pk.st → ph = 0) := by
  have hs := epochInfo_go_spec u 0 cert.pushes
  unfold DagPushCert.epochInfo at h
  rw [h] at hs
  simpa using hs

theorem epochInfo_none_spec {cert : DagPushCert} {u ep ph : ℕ}
    (h : cert.epochInfo u = (ep, ph, none)) : ep % 2 = 0 ∧ ph = 0 := by
  have hs := epochInfo_go_spec u 0 cert.pushes
  unfold DagPushCert.epochInfo at h
  rw [h] at hs; exact hs

theorem epochInfo_eq_epoch_eq_pk {cert : DagPushCert} {u1 u2 ep ph1 ph2 : ℕ} {pk1 pk2 : PushSpec}
    (h1 : cert.epochInfo u1 = (ep, ph1, some pk1))
    (h2 : cert.epochInfo u2 = (ep, ph2, some pk2)) : pk1 = pk2 := by
  obtain ⟨i1, hi1, he1, hg1, _⟩ := epochInfo_some_spec h1
  obtain ⟨i2, hi2, he2, hg2, _⟩ := epochInfo_some_spec h2
  have hiEq : i1 = i2 := by omega
  subst hiEq; exact hg1.symm.trans hg2

theorem epochInfo_ne_epoch_disjoint {cert : DagPushCert} (hP : checkPushSpecs cert.pushes = true)
    {u1 u2 ep1 ep2 ph1 ph2 : ℕ} {pk1 pk2 : PushSpec}
    (h1 : cert.epochInfo u1 = (ep1, ph1, some pk1))
    (h2 : cert.epochInfo u2 = (ep2, ph2, some pk2))
    (hne : ep1 ≠ ep2) :
    pk1.p0 + pk1.bound ≤ pk2.p0 ∨ pk2.p0 + pk2.bound ≤ pk1.p0 := by
  obtain ⟨i1, hi1, he1, hg1, _⟩ := epochInfo_some_spec h1
  obtain ⟨i2, hi2, he2, hg2, _⟩ := epochInfo_some_spec h2
  have hDisj := checkDisj_spec (Bool.and_eq_true _ _ |>.mp hP).2 i1 i2 hi1 hi2 (by omega)
  rwa [hg1, hg2] at hDisj

theorem entSlot_ne_retSlot {lvl clvl : ℕ} (h1 : 1 ≤ lvl) (h2 : lvl < clvl) (h3 : clvl ≤ 5) :
    entSlotOfLvl clvl ≠ retSlotOfLvl lvl := by
  have h1' : lvl ≤ 5 := by omega
  interval_cases lvl <;> interval_cases clvl <;> decide

theorem entSlot_not_slotId {clvl : ℕ} (h1 : 1 ≤ clvl) (h2 : clvl ≤ 5) (sl : SlotId) :
    sl.toNat ≠ entSlotOfLvl clvl := by
  interval_cases clvl <;> cases sl <;> decide

theorem retSlot_not_slotId_of_ge2 {lvl : ℕ} (h1 : 2 ≤ lvl) (h2 : lvl ≤ 5) (sl : SlotId) :
    sl.toNat ≠ retSlotOfLvl lvl := by
  interval_cases lvl <;> cases sl <;> decide

/-! ## 4. `SatA` Transfer Helpers & Goldilocks Modular Identities -/

theorem gl_add_add_pSub1_mul_self (a p2 c : Goldilocks) (hc : c.toNat = glP - 1) :
    (a.add p2).add (c.mul a) = p2 := by
  apply Goldilocks.toNat_injective
  unfold glP at hc
  have hp2 := p2.toNat_lt_order
  rw [gl_add_eq, gl_add_eq, gl_mul_eq, Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_mul, hc]
  have h1 : ((a.toNat + p2.toNat) % Goldilocks.order +
      ((Goldilocks.order - 1) * a.toNat) % Goldilocks.order) % Goldilocks.order =
      ((a.toNat + p2.toNat) + (Goldilocks.order - 1) * a.toNat) % Goldilocks.order := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : a.toNat + p2.toNat + (Goldilocks.order - 1) * a.toNat =
      p2.toNat + Goldilocks.order * a.toNat := by
    have hOrd : 1 ≤ Goldilocks.order := by decide
    calc a.toNat + p2.toNat + (Goldilocks.order - 1) * a.toNat
        = p2.toNat + (1 * a.toNat + (Goldilocks.order - 1) * a.toNat) := by omega
      _ = p2.toNat + (1 + (Goldilocks.order - 1)) * a.toNat := by rw [← Nat.add_mul]
      _ = p2.toNat + Goldilocks.order * a.toNat := by rw [Nat.add_sub_of_le hOrd]
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]

theorem gl_toNat_zero : Goldilocks.zero.toNat = 0 := rfl
theorem gl_toNat_one : Goldilocks.one.toNat = 1 := rfl

theorem gl_add_zero_right (a : Goldilocks) : a.add Goldilocks.zero = a := by
  apply Goldilocks.toNat_injective
  rw [gl_toNat_add_of_lt (by rw [gl_toNat_zero]; unfold glP; have := a.toNat_lt_order; omega),
    gl_toNat_zero, Nat.add_zero]

theorem gl_zero_add (a : Goldilocks) : Goldilocks.zero.add a = a := by
  apply Goldilocks.toNat_injective
  rw [gl_toNat_add_of_lt (by rw [gl_toNat_zero]; unfold glP; have := a.toNat_lt_order; omega),
    gl_toNat_zero, Nat.zero_add]

theorem gl_one_mul (a : Goldilocks) : Goldilocks.one.mul a = a := by
  apply Goldilocks.toNat_injective
  rw [gl_toNat_mul_of_lt (by rw [gl_toNat_one, Nat.one_mul]; exact a.toNat_lt_order),
    gl_toNat_one, Nat.one_mul]

theorem gl_zero_mul (a : Goldilocks) : Goldilocks.zero.mul a = Goldilocks.zero := by
  apply Goldilocks.toNat_injective
  rw [gl_toNat_mul_of_lt (by rw [gl_toNat_zero, Nat.zero_mul]; unfold glP; decide),
    gl_toNat_zero, Nat.zero_mul]

private theorem slotId_toNat_ne {sl sl0 : SlotId} (h : sl ≠ sl0) : sl.toNat ≠ sl0.toNat :=
  fun heq => h (SlotId.toNat_inj heq)

/-- Changing `a0` alone (with all `a0` relations cleared via `clearA0Rels`) preserves `SatA`. -/
theorem satA_setA0 {lvl : ℕ} {ret? : Option ℕ} {a : AbsState} {s s' : FsmSnap} {vNew : ValDom}
    (ha : SatA lvl ret? a s)
    (hIdx : s'.idx = s.idx) (hJ : s'.j = s.j) (hA1 : s'.a1 = s.a1)
    (hE0 : s'.e0 = s.e0) (hMem : s'.mem0 = s.mem0)
    (hA0 : SatV vNew s'.a0) :
    SatA lvl ret? (clearA0Rels { a with a0 := vNew }) s' := by
  rcases ha with ⟨s1, s2, _, s4, ssl, b1, b2, _, b4, _, b6, b7, _, _, _, b11, _, _, _, _, b16, _,
    _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
  unfold SatA clearA0Rels
  simp only [hIdx, hJ, hA1, hE0, hMem]
  refine ⟨s1, s2, hA0, s4, fun sl => by have h := ssl sl; cases sl <;> exact h,
    b1, b2, fun h => (nomatch h), b4, fun h => (nomatch h), b6, b7, fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), b11, fun h => (nomatch h), fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), b16, fun h => (nomatch h), fun _ h => (nomatch h),
    o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, fun _ h => (nomatch h), hsp⟩

/-- Writing a tracked `SlotId` `sl` (and clearing its relations via `clearSlotRels`) preserves `SatA`
provided `sl.toNat` is not the active subroutine's `retSlot`/`entSlot` when `lvl > 0`. -/
theorem satA_writeSlot {lvl : ℕ} {ret? : Option ℕ} {a : AbsState} {s s' : FsmSnap}
    {sl : SlotId} {vNew : ValDom}
    (ha : SatA lvl ret? a s)
    (hIdx : s'.idx = s.idx) (hJ : s'.j = s.j) (hA0 : s'.a0 = s.a0) (hA1 : s'.a1 = s.a1)
    (hE0 : s'.e0 = s.e0)
    (hMemNe : ∀ addr, addr ≠ sl.toNat → s'.mem0 addr = s.mem0 addr)
    (hVal : SatV vNew (s'.mem0 sl.toNat))
    (hNotRet : lvl > 0 → sl.toNat ≠ retSlotOfLvl lvl)
    (hNotEnt : lvl > 0 → sl.toNat ≠ entSlotOfLvl lvl) :
    SatA lvl ret? (clearSlotRels (a.setSlot sl vNew) sl) s' := by
  have hNe : ∀ k, sl.toNat ≠ k → s'.mem0 k = s.mem0 k := fun k hk => hMemNe k (Ne.symm hk)
  rcases ha with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  have hGetSet : ∀ sl2 : SlotId, ((clearSlotRels (a.setSlot sl vNew) sl).getSlot sl2) =
      if sl2 = sl then vNew else a.getSlot sl2 := fun sl2 => by
    unfold clearSlotRels; cases sl <;> cases sl2 <;> rfl
  unfold SatA
  simp only [hIdx, hJ, hA0, hA1, hE0]
  refine ⟨by cases sl <;> exact s1, by cases sl <;> exact s2, by cases sl <;> exact s3,
    by cases sl <;> exact s4, fun sl2 => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => b5 (by cases sl <;> exact h),
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => b9 (by cases sl <;> exact h),
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => b14 (by cases sl <;> exact h), fun h => b15 (by cases sl <;> exact h),
    fun h => ?_, fun h => b17 (by cases sl <;> exact h),
    fun sl2 hs => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun k hk => ?_, fun hl r hr => ?_⟩
  · rw [hGetSet sl2]; split_ifs with heq
    · subst heq; exact hVal
    · rw [hMemNe sl2.toNat (slotId_toNat_ne heq)]; exact ssl sl2
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h568 : sl = .s568
    · subst h568; simp at h
    · simp only [beq_false_of_ne h568, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 568 (slotId_toNat_ne h568)]; exact b1 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h567 : sl = .s567 ∨ sl = .s568
    · rcases h567 with rfl | rfl <;> simp at h
    · push Not at h567
      simp only [beq_false_of_ne h567.1, beq_false_of_ne h567.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 568 (slotId_toNat_ne h567.2), hNe 567 (slotId_toNat_ne h567.1)]
      exact b2 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h567 : sl = .s567 ∨ sl = .s568
    · rcases h567 with rfl | rfl <;> simp at h
    · push Not at h567
      simp only [beq_false_of_ne h567.1, beq_false_of_ne h567.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 568 (slotId_toNat_ne h567.2), hNe 567 (slotId_toNat_ne h567.1)]
      exact b3 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h383 : sl = .s383
    · subst h383; simp at h
    · simp only [beq_false_of_ne h383, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 383 (slotId_toNat_ne h383)]; exact b4 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h595 : sl = .s595
    · subst h595; simp at h
    · simp only [beq_false_of_ne h595, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 595 (slotId_toNat_ne h595)]; exact b6 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h595 : sl = .s595
    · subst h595; simp at h
    · simp only [beq_false_of_ne h595, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 595 (slotId_toNat_ne h595)]; exact b7 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h595 : sl = .s595
    · subst h595; simp at h
    · simp only [beq_false_of_ne h595, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 595 (slotId_toNat_ne h595)]; exact b8 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h575 : sl = .s575
    · subst h575; simp at h
    · simp only [beq_false_of_ne h575, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 575 (slotId_toNat_ne h575)]; exact b10 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h373 : sl = .s373
    · subst h373; simp at h
    · simp only [beq_false_of_ne h373, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 373 (slotId_toNat_ne h373)]; exact b11 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h3 : sl = .s373 ∨ sl = .s575
    · rcases h3 with rfl | rfl <;> simp at h
    · push Not at h3
      simp only [beq_false_of_ne h3.1, beq_false_of_ne h3.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 575 (slotId_toNat_ne h3.2), hNe 373 (slotId_toNat_ne h3.1)]
      exact b12 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h3 : sl = .s373 ∨ sl = .s575
    · rcases h3 with rfl | rfl <;> simp at h
    · push Not at h3
      simp only [beq_false_of_ne h3.1, beq_false_of_ne h3.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 575 (slotId_toNat_ne h3.2), hNe 373 (slotId_toNat_ne h3.1)]
      exact b13 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h570 : sl = .s570
    · subst h570; simp at h
    · simp only [beq_false_of_ne h570, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 570 (slotId_toNat_ne h570)]; exact b16 (by cases sl <;> exact h)
  · unfold clearSlotRels at hs; dsimp only at hs
    have hSetA0 : (a.setSlot sl vNew).a0Slot = a.a0Slot := by cases sl <;> rfl
    rw [hSetA0] at hs
    split_ifs at hs with heq
    have hne : sl2 ≠ sl := by intro hEq; subst hEq; rw [hs] at heq; simp at heq
    rw [hMemNe sl2.toNat (slotId_toNat_ne hne)]
    exact o1 sl2 hs
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h567 : sl = .s567 ∨ sl = .s568
    · rcases h567 with rfl | rfl <;> simp at h
    · push Not at h567
      simp only [beq_false_of_ne h567.1, beq_false_of_ne h567.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 567 (slotId_toNat_ne h567.1), hNe 568 (slotId_toNat_ne h567.2)]
      exact o2a (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases h567 : sl = .s567 ∨ sl = .s568
    · rcases h567 with rfl | rfl <;> simp at h
    · push Not at h567
      simp only [beq_false_of_ne h567.1, beq_false_of_ne h567.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 567 (slotId_toNat_ne h567.1), hNe 568 (slotId_toNat_ne h567.2)]
      exact o2b (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s561 ∨ sl = .s589 ∨ sl = .s570
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 561 (slotId_toNat_ne hc.1), hNe 589 (slotId_toNat_ne hc.2.1)]
      exact r1 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s561 ∨ sl = .s589 ∨ sl = .s570
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 561 (slotId_toNat_ne hc.1), hNe 589 (slotId_toNat_ne hc.2.1),
          hNe 570 (slotId_toNat_ne hc.2.2)]
      exact r2 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s561 ∨ sl = .s589 ∨ sl = .s570
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 561 (slotId_toNat_ne hc.1), hNe 589 (slotId_toNat_ne hc.2.1),
          hNe 570 (slotId_toNat_ne hc.2.2)]
      exact r3 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s561 ∨ sl = .s589 ∨ sl = .s570
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 561 (slotId_toNat_ne hc.1), hNe 589 (slotId_toNat_ne hc.2.1)]
      exact r4 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s561 ∨ sl = .s589 ∨ sl = .s570
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 561 (slotId_toNat_ne hc.1), hNe 570 (slotId_toNat_ne hc.2.2)]
      exact r5 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s561 ∨ sl = .s589 ∨ sl = .s570
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 561 (slotId_toNat_ne hc.1), hNe 570 (slotId_toNat_ne hc.2.2)]
      exact r6 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s374 ∨ sl = .s574 ∨ sl = .s575
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 374 (slotId_toNat_ne hc.1), hNe 574 (slotId_toNat_ne hc.2.1)]
      exact u1 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s374 ∨ sl = .s574 ∨ sl = .s575
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 374 (slotId_toNat_ne hc.1), hNe 574 (slotId_toNat_ne hc.2.1),
          hNe 575 (slotId_toNat_ne hc.2.2)]
      exact u2 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s374 ∨ sl = .s574 ∨ sl = .s575
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 374 (slotId_toNat_ne hc.1), hNe 574 (slotId_toNat_ne hc.2.1),
          hNe 575 (slotId_toNat_ne hc.2.2)]
      exact u3 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s374 ∨ sl = .s574 ∨ sl = .s575
    · rcases hc with rfl | rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 374 (slotId_toNat_ne hc.1), hNe 574 (slotId_toNat_ne hc.2.1)]
      exact u4 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s569 ∨ sl = .s571
    · rcases hc with rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 569 (slotId_toNat_ne hc.1), hNe 571 (slotId_toNat_ne hc.2)]
      exact p1 (by cases sl <;> exact h)
  · unfold clearSlotRels at h; dsimp only at h
    by_cases hc : sl = .s569 ∨ sl = .s571
    · rcases hc with rfl | rfl <;> simp at h
    · push Not at hc
      simp only [beq_false_of_ne hc.1, beq_false_of_ne hc.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      rw [hNe 569 (slotId_toNat_ne hc.1), hNe 571 (slotId_toNat_ne hc.2)]
      exact p2 (by cases sl <;> exact h)
  · unfold clearSlotRels at hk; dsimp only at hk
    by_cases hc : sl = .s571
    · subst hc; simp at hk
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at hk
      rw [hNe 571 (slotId_toNat_ne hc)]
      exact p3 k (by cases sl <;> exact hk)
  · have hsp' := hsp hl r hr
    have hSpEq : (clearSlotRels (a.setSlot sl vNew) sl).sp = a.sp := by cases sl <;> rfl
    rw [hSpEq]
    refine ⟨fun h => ?_, hsp'.2.1, fun h => ?_⟩
    · rw [hNe (entSlotOfLvl lvl) (hNotEnt hl)]; exact hsp'.1 h
    · rw [hNe (retSlotOfLvl lvl) (hNotRet hl)]; exact hsp'.2.2 h

/-- Writing a non-slot RAM address (`SlotId.ofNat? wAddr = none`) that is also disjoint from active
`entSlot`/`retSlot` preserves `SatA` unchanged. -/
theorem satA_writeNonSlot {lvl : ℕ} {ret? : Option ℕ} {a : AbsState} {s s' : FsmSnap} {wAddr : ℕ}
    (ha : SatA lvl ret? a s)
    (hIdx : s'.idx = s.idx) (hJ : s'.j = s.j) (hA0 : s'.a0 = s.a0) (hA1 : s'.a1 = s.a1)
    (hE0 : s'.e0 = s.e0)
    (hMemNe : ∀ addr, addr ≠ wAddr → s'.mem0 addr = s.mem0 addr)
    (hNonSlot : SlotId.ofNat? wAddr = none)
    (hNotRet : lvl > 0 → a.sp = .s2 → wAddr ≠ retSlotOfLvl lvl)
    (hNotEnt : lvl > 0 → a.sp = .s0 → wAddr ≠ entSlotOfLvl lvl) :
    SatA lvl ret? a s' := by
  have hSl : ∀ sl : SlotId, s'.mem0 sl.toNat = s.mem0 sl.toNat := fun sl =>
    hMemNe sl.toNat (SlotId.ofNat?_eq_none hNonSlot sl)
  have h373 := hSl .s373; have h374 := hSl .s374; have h383 := hSl .s383
  have h561 := hSl .s561; have h567 := hSl .s567; have h568 := hSl .s568
  have h569 := hSl .s569; have h570 := hSl .s570; have h571 := hSl .s571
  have h574 := hSl .s574; have h575 := hSl .s575; have h589 := hSl .s589; have h595 := hSl .s595
  dsimp only [SlotId.toNat] at h373 h374 h383 h561 h567 h568 h569 h570 h571 h574 h575 h589 h595
  rcases ha with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, o1, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, hsp⟩
  unfold SatA
  simp only [hIdx, hJ, hA0, hA1, hE0, h373, h374, h383, h561, h567, h568, h569, h570, h571, h574, h575, h589, h595]
  refine ⟨s1, s2, s3, s4, fun sl => by rw [hSl sl]; exact ssl sl,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    fun sl hs => by rw [hSl sl]; exact o1 sl hs,
    o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, p3, fun hl r hr => ?_⟩
  have hsp' := hsp hl r hr
  exact ⟨fun h => by rw [hMemNe _ (Ne.symm (hNotEnt hl h))]; exact hsp'.1 h,
         hsp'.2.1,
         fun h => by rw [hMemNe _ (Ne.symm (hNotRet hl h))]; exact hsp'.2.2 h⟩

/-- Havocking all 17 tracked slots at `lvl = 0` preserves `SatA` under ANY RAM write. -/
theorem satA_havocAllSlots {a : AbsState} {s s' : FsmSnap}
    (ha : SatA 0 none a s)
    (hIdx : s'.idx = s.idx) (hJ : s'.j = s.j) (hA0 : s'.a0 = s.a0) (hA1 : s'.a1 = s.a1) :
    SatA 0 none (havocAllSlots a) s' := by
  rcases ha with ⟨s1, s2, s3, s4, _, _, _, _, _, b5, _, _, _, b9, _, _, _, _, b14, b15, _, b17, _⟩
  unfold SatA havocAllSlots
  simp only [hIdx, hJ, hA0, hA1]
  refine ⟨s1, s2, s3, s4, fun sl => by cases sl <;> trivial,
    fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    b5, fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), b9,
    fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    b14, b15, fun h => (nomatch h), b17, fun _ h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h), fun hl => (nomatch hl)⟩

/-- Concrete semantics of a subroutine return postcondition tag `PostTag`. -/
def PostTagHolds (memSize : ℕ) (ptag : PostTag) (s : FsmSnap) : Prop :=
  match ptag with
  | .none => True
  | .m383Zero => SatV (.iv 0 0) (s.mem0 383) ∧ (s.mem0 383).toNat % 2 = 0
  | .m383Le32 => SatV (.iv 0 32) (s.mem0 383)
  | .m374LtMem => 909 ≤ memSize ∧ SatV (.iv 908 (memSize - 1)) (s.mem0 374)
  | .m560Le => 2572 ≤ memSize ∧ SatV (.iv 0 (memSize - 2572)) (s.mem0 560)

/-- Post-call `SatA` soundness: returning from a callee with `cmmask` and verified `PostTagHolds`
restores `SatA` on `postCallState memSize cptag cmmask callerState`! -/
theorem satA_postCall {memSize callerLvl calleeLvl cmmask : ℕ} {cptag : PostTag}
    {callerRet? : Option ℕ} {callerState : AbsState} {callerSnap retSnap : FsmSnap}
    (hCaller : SatA callerLvl callerRet? callerState callerSnap)
    (hLvl : callerLvl < calleeLvl ∧ calleeLvl ≤ 5)
    (hSp2 : callerLvl > 0 → callerState.sp = .s2 ∧ hasSlotBit cmmask (retSlotOfLvl callerLvl) = false)
    (hMemPres : ∀ a, (slotBitOfNat? a).isSome = true → a ≠ entSlotOfLvl calleeLvl →
      hasSlotBit cmmask a = false → retSnap.mem0 a = callerSnap.mem0 a)
    (hPost : PostTagHolds memSize cptag retSnap) :
    SatA callerLvl callerRet? (postCallState memSize cptag cmmask callerState) retSnap := by
  have hEntNeSl : ∀ sl : SlotId, sl.toNat ≠ entSlotOfLvl calleeLvl :=
    fun sl => entSlot_not_slotId (by omega) hLvl.2 sl
  have hPresBit : ∀ (sl : SlotId) (b : ℕ), slotBitOfNat? sl.toNat = some b →
      hasBit cmmask b = false → retSnap.mem0 sl.toNat = callerSnap.mem0 sl.toNat := fun sl b hsb hb =>
    hMemPres sl.toNat (by rw [hsb]; rfl) (hEntNeSl sl) (by unfold hasSlotBit; rw [hsb]; exact hb)
  have hPresN : ∀ (a b : ℕ), slotBitOfNat? a = some b → a ≠ entSlotOfLvl calleeLvl →
      hasBit cmmask b = false → retSnap.mem0 a = callerSnap.mem0 a := fun a b hsb hne hb =>
    hMemPres a (by rw [hsb]; rfl) hne (by unfold hasSlotBit; rw [hsb]; exact hb)
  have hNotEnt : ∀ a, a ∈ [373, 374, 383, 561, 567, 568, 569, 570, 571, 574, 575, 589, 595] →
      a ≠ entSlotOfLvl calleeLvl := fun a ha => by
    have hc1 : 1 ≤ calleeLvl := by omega
    have hc2 : calleeLvl ≤ 5 := hLvl.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      interval_cases calleeLvl <;> decide
  have hS2 : SatA callerLvl callerRet?
      (havocMask cmmask (clearA0Rels { callerState with
        idx := .top, j := .top, a0 := .top, a1 := .top,
        e568 := false, diff568 := false, a1Div595 := false, a1Eq373 := false, jEq570 := false })) retSnap := by
    rcases hCaller with ⟨_, _, _, _, ssl, _, _, _, b4, _, b6, _, _, _, _, _, _, _, _, _, _, _,
      _, o2a, o2b, r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, p1, p2, _, hsp⟩
    unfold SatA havocMask clearA0Rels
    dsimp only
    refine ⟨trivial, trivial, trivial, trivial, fun sl => ?_,
      fun h => (by split_ifs at h),
      fun h => (by split_ifs at h),
      fun h => (by split_ifs at h),
      fun h => ?_,
      fun h => (nomatch h),
      fun h => ?_,
      fun h => (by split_ifs at h),
      fun h => (by split_ifs at h),
      fun h => (nomatch h),
      fun h => (by split_ifs at h),
      fun h => (by split_ifs at h),
      fun h => (by split_ifs at h),
      fun h => (by split_ifs at h),
      fun h => (nomatch h), fun h => (nomatch h),
      fun h => (by split_ifs at h),
      fun h => (nomatch h),
      fun _ h => (nomatch h),
      fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun _ h => (by split_ifs at h),
      fun hl r hr => ?_⟩
    · have hTop : ∀ (b : Bool) (v : ValDom) (x : Goldilocks), (b = false → SatV v x) →
          SatV (if b = true then .top else v) x := by
        intro b v x h; cases b
        · exact h rfl
        · trivial
      cases sl
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s373 0 rfl hb]; exact ssl .s373
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s374 1 rfl hb]; exact ssl .s374
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s375 2 rfl hb]; exact ssl .s375
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s383 3 rfl hb]; exact ssl .s383
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s560 4 rfl hb]; exact ssl .s560
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s561 5 rfl hb]; exact ssl .s561
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s567 6 rfl hb]; exact ssl .s567
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s568 7 rfl hb]; exact ssl .s568
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s569 8 rfl hb]; exact ssl .s569
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s570 9 rfl hb]; exact ssl .s570
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s571 10 rfl hb]; exact ssl .s571
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s574 11 rfl hb]; exact ssl .s574
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s575 12 rfl hb]; exact ssl .s575
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s576 13 rfl hb]; exact ssl .s576
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s579 14 rfl hb]; exact ssl .s579
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s589 15 rfl hb]; exact ssl .s589
      · exact hTop _ _ _ fun hb => by rw [hPresBit .s595 16 rfl hb]; exact ssl .s595
    · split_ifs at h with hb
      rw [hPresN 383 3 rfl (hNotEnt 383 (by decide)) (Bool.eq_false_iff.mpr hb)]; exact b4 h
    · split_ifs at h with hb
      rw [hPresN 595 16 rfl (hNotEnt 595 (by decide)) (Bool.eq_false_iff.mpr hb)]; exact b6 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 567 6 rfl (hNotEnt 567 (by decide)) (Bool.eq_false_iff.mpr hb.1),
          hPresN 568 7 rfl (hNotEnt 568 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact o2a h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 567 6 rfl (hNotEnt 567 (by decide)) (Bool.eq_false_iff.mpr hb.1),
          hPresN 568 7 rfl (hNotEnt 568 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact o2b h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 561 5 rfl (hNotEnt 561 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 589 15 rfl (hNotEnt 589 (by decide)) (Bool.eq_false_iff.mpr hb.1.2)]
      exact r1 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 561 5 rfl (hNotEnt 561 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 589 15 rfl (hNotEnt 589 (by decide)) (Bool.eq_false_iff.mpr hb.1.2),
          hPresN 570 9 rfl (hNotEnt 570 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact r2 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 561 5 rfl (hNotEnt 561 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 589 15 rfl (hNotEnt 589 (by decide)) (Bool.eq_false_iff.mpr hb.1.2),
          hPresN 570 9 rfl (hNotEnt 570 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact r3 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 561 5 rfl (hNotEnt 561 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 589 15 rfl (hNotEnt 589 (by decide)) (Bool.eq_false_iff.mpr hb.1.2)]
      exact r4 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 561 5 rfl (hNotEnt 561 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 570 9 rfl (hNotEnt 570 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact r5 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 561 5 rfl (hNotEnt 561 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 570 9 rfl (hNotEnt 570 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact r6 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 374 1 rfl (hNotEnt 374 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 574 11 rfl (hNotEnt 574 (by decide)) (Bool.eq_false_iff.mpr hb.1.2)]
      exact u1 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 374 1 rfl (hNotEnt 374 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 574 11 rfl (hNotEnt 574 (by decide)) (Bool.eq_false_iff.mpr hb.1.2),
          hPresN 575 12 rfl (hNotEnt 575 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact u2 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 374 1 rfl (hNotEnt 374 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 574 11 rfl (hNotEnt 574 (by decide)) (Bool.eq_false_iff.mpr hb.1.2),
          hPresN 575 12 rfl (hNotEnt 575 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact u3 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 374 1 rfl (hNotEnt 374 (by decide)) (Bool.eq_false_iff.mpr hb.1.1),
          hPresN 574 11 rfl (hNotEnt 574 (by decide)) (Bool.eq_false_iff.mpr hb.1.2)]
      exact u4 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 569 8 rfl (hNotEnt 569 (by decide)) (Bool.eq_false_iff.mpr hb.1),
          hPresN 571 10 rfl (hNotEnt 571 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact p1 h
    · split_ifs at h with hb
      simp only [Bool.or_eq_true, not_or] at hb
      rw [hPresN 569 8 rfl (hNotEnt 569 (by decide)) (Bool.eq_false_iff.mpr hb.1),
          hPresN 571 10 rfl (hNotEnt 571 (by decide)) (Bool.eq_false_iff.mpr hb.2)]
      exact p2 h
    · obtain ⟨hSpEq, hRetBit⟩ := hSp2 hl
      have hsp' := hsp hl r hr
      refine ⟨fun h => (by rw [hSpEq] at h; cases h), fun h => (by rw [hSpEq] at h; cases h), fun _ => ?_⟩
      have hRetNeEnt : retSlotOfLvl callerLvl ≠ entSlotOfLvl calleeLvl :=
        Ne.symm (entSlot_ne_retSlot (by omega) hLvl.1 hLvl.2)
      have hRetSome : (slotBitOfNat? (retSlotOfLvl callerLvl)).isSome = true := by
        have hc1 : 1 ≤ callerLvl := by omega
        have hc2 : callerLvl ≤ 5 := by omega
        interval_cases callerLvl <;> decide
      rw [hMemPres _ hRetSome hRetNeEnt hRetBit]
      exact hsp'.2.2 hSpEq
  unfold postCallState
  dsimp only
  cases cptag with
  | none => exact hS2
  | m383Zero =>
    rcases hS2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, _, rest⟩
    exact ⟨s1, s2, s3, s4, fun sl => by have h := ssl sl; cases sl <;> first | exact hPost.1 | exact h,
      b1, b2, b3, fun _ => hPost.2, rest⟩
  | m383Le32 =>
    rcases hS2 with ⟨s1, s2, s3, s4, ssl, b1, b2, b3, _, rest⟩
    exact ⟨s1, s2, s3, s4, fun sl => by have h := ssl sl; cases sl <;> first | exact hPost | exact h,
      b1, b2, b3, fun h => (nomatch h), rest⟩
  | m374LtMem =>
    simp only [PostTagHolds] at hPost
    simp only [hPost.1, ↓reduceIte]
    rcases hS2 with ⟨s1, s2, s3, s4, ssl, rest⟩
    exact ⟨s1, s2, s3, s4, fun sl => by have h := ssl sl; cases sl <;> first | exact hPost.2 | exact h, rest⟩
  | m560Le =>
    simp only [PostTagHolds] at hPost
    simp only [hPost.1, ↓reduceIte]
    rcases hS2 with ⟨s1, s2, s3, s4, ssl, rest⟩
    exact ⟨s1, s2, s3, s4, fun sl => by have h := ssl sl; cases sl <;> first | exact hPost.2 | exact h, rest⟩

/-! ## 5. Call-Stack Invariant (`Frame`, `StackOk`) & Lexicographic Progress Triple -/

/-- One active subroutine call frame on the ghost verification stack. -/
structure Frame where
  callerLvl : ℕ
  calleeLvl : ℕ
  callerMask : ℕ
  callerPost : PostTag
  calleeMask : ℕ
  calleePost : PostTag
  retSt : ℕ
  callerState : AbsState
  retInvState : AbsState
  callerSnap : FsmSnap
  callerEp : ℕ
  callerPh : ℕ
  callerInM570 : Bool

/-- Well-formedness of the ghost call stack relative to `spec`, current `(lvl, mask, post)`, and `curSnap`. -/
def StackOk {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert} {inv : BinMap AbsState}
    (spec : CheckSafeSpec pt memSize cert inv) :
    List Frame → ℕ → ℕ → PostTag → FsmSnap → Prop
  | [], curLvl, _, _, _ => curLvl = 0
  | f :: rest, curLvl, curMask, curPost, curSnap =>
    f.callerLvl < f.calleeLvl ∧ f.calleeLvl ≤ 5 ∧ curLvl = f.calleeLvl ∧
    subMask curMask f.calleeMask = true ∧
    (f.calleePost = .none ∨ curPost = f.calleePost) ∧
    f.retSt < pt.size ∧ f.retSt ≠ cert.rejectSt ∧ f.retSt ≠ cert.rejectSt + 1 ∧
    cert.levelOf f.retSt = f.callerLvl ∧
    inv.get f.retSt = some f.retInvState ∧
    AbsImplies (postCallState memSize f.calleePost f.calleeMask f.callerState) f.retInvState ∧
    SatA f.callerLvl (rest.head?.map Frame.retSt) f.callerState f.callerSnap ∧
    (f.callerLvl > 0 →
      f.callerState.sp = .s2 ∧
      hasSlotBit f.callerMask (entSlotOfLvl f.calleeLvl) = true ∧
      subMask f.calleeMask f.callerMask = true ∧
      hasSlotBit f.calleeMask (retSlotOfLvl f.callerLvl) = false ∧
      subMask (cert.modMaskOf f.retSt) f.callerMask = true ∧
      (f.callerPost = .none ∨ cert.postTagOf f.retSt = f.callerPost)) ∧
    (f.callerLvl = 0 →
      rest = [] ∧
      f.callerEp = cert.epochOf f.callerSnap.st ∧
      f.callerPh = cert.phaseOf f.callerSnap.st ∧
      f.callerEp ≤ cert.epochOf f.retSt ∧
      (f.callerInM570 = true →
        hasSlotBit f.calleeMask 570 = false ∧
        cert.epochOf f.retSt = f.callerEp ∧
        f.callerPh ≤ cert.phaseOf f.retSt ∧
        ∃ pk, (cert.epochInfo f.callerSnap.st).2.2 = some pk ∧ pk.kind = .m570Loop) ∧
      (f.callerInM570 = false → (cert.epochInfo f.callerSnap.st).2.2 = none)) ∧
    (∀ a, (slotBitOfNat? a).isSome = true → a ≠ entSlotOfLvl f.calleeLvl →
      hasSlotBit f.calleeMask a = false → curSnap.mem0 a = f.callerSnap.mem0 a) ∧
    StackOk spec rest f.callerLvl f.callerMask f.callerPost f.callerSnap

/-- Updating `curSnap` (without writing any tracked/RA slot outside `curMask`), `curMask` (to a subset `dmmask`),
and `curPost` (preserving `f.calleePost`) preserves `StackOk` across intra-subroutine steps. -/
theorem stackOk_step_sub {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert} {inv : BinMap AbsState}
    {spec : CheckSafeSpec pt memSize cert inv}
    {stk : List Frame} {curLvl curMask dmmask : ℕ} {curPost dptag : PostTag} {s s' : FsmSnap}
    (hStk : StackOk spec stk curLvl curMask curPost s)
    (hLvl : curLvl > 0)
    (hSub : subMask dmmask curMask = true)
    (hPost : curPost = .none ∨ dptag = curPost)
    (hMem : ∀ a, (slotBitOfNat? a).isSome = true → hasSlotBit curMask a = false → s'.mem0 a = s.mem0 a) :
    StackOk spec stk curLvl dmmask dptag s' := by
  cases stk with
  | nil => unfold StackOk at hStk; omega
  | cons f rest =>
    rcases hStk with ⟨h1, h2, h3, hMask, hFP, hR1, hR2, hR3, hRL, hRI, hImp, hSat, hCpos, hC0, hPres, hRest⟩
    refine ⟨h1, h2, h3, subMask_trans hSub hMask, ?_, hR1, hR2, hR3, hRL, hRI, hImp, hSat, hCpos, hC0, ?_, hRest⟩
    · rcases hFP with hN | rfl
      · exact Or.inl hN
      · rcases hPost with hN | hEq
        · exact Or.inl hN
        · exact Or.inr hEq
    · intro a hSome hne hfa
      have hCurF : hasSlotBit curMask a = false := by
        cases h : hasSlotBit curMask a with
        | false => rfl
        | true => exact absurd (subMask_hasSlotBit hMask h) (by rw [hfa]; decide)
      exact (hMem a hSome hCurF).trans (hPres a hSome hne hfa)

/-- Bottom `MAIN`-spine progress triple `(epoch, iter, phase)` of an execution state `(s, stk)`. -/
def mainProgress (cert : DagPushCert) (s : FsmSnap) : ℕ × ℕ × ℕ :=
  let (ep, ph, pk?) := cert.epochInfo s.st
  let iter := match pk? with
    | none => 0
    | some pk => match pk.kind with
      | .single => 0
      | .jLoop => s.j.toNat
      | .m570Loop => (s.mem0 570).toNat
  (ep, iter, ph)

/-- Global progress triple for `(s, stk)`: `mainProgress cert s` when in `MAIN`, or the bottom
`MAIN` frame's `mainProgress cert f0.callerSnap` while inside any subroutine call. -/
def progressOf (cert : DagPushCert) (s : FsmSnap) : List Frame → ℕ × ℕ × ℕ
  | [] => mainProgress cert s
  | [f] => mainProgress cert f.callerSnap
  | _ :: f :: rest => progressOf cert s (f :: rest)

/-- Lexicographic `≤` on `ℕ × ℕ × ℕ`. -/
def lex3Le (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

/-- Lexicographic `<` on `ℕ × ℕ × ℕ`. -/
def lex3Lt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

theorem lex3Le_refl (a : ℕ × ℕ × ℕ) : lex3Le a a := Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩

theorem lex3Le_of_lt {a b : ℕ × ℕ × ℕ} (h : lex3Lt a b) : lex3Le a b := by
  rcases h with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr ⟨h2, Nat.le_of_lt h3⟩⟩

theorem lex3Le_trans {a b c : ℕ × ℕ × ℕ} (h1 : lex3Le a b) (h2 : lex3Le b c) : lex3Le a c := by
  unfold lex3Le at *; omega

theorem lex3Lt_of_lt_of_le {a b c : ℕ × ℕ × ℕ} (h1 : lex3Lt a b) (h2 : lex3Le b c) : lex3Lt a c := by
  unfold lex3Lt lex3Le at *; omega

theorem progressOf_cons_nonempty (cert : DagPushCert) (s : FsmSnap) (f : Frame) (rest : List Frame)
    (hne : rest ≠ []) : progressOf cert s (f :: rest) = progressOf cert s rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- On returning from the bottom `MAIN` frame (`stk = [f]`), `mainProgress` never decreases! -/
theorem mainProgress_ret_le {pt : Array PhaseEntry} {memSize : ℕ} {cert : DagPushCert} {inv : BinMap AbsState}
    {spec : CheckSafeSpec pt memSize cert inv} {f : Frame} {curLvl curMask : ℕ} {curPost : PostTag}
    {s s' : FsmSnap}
    (hStk : StackOk spec [f] curLvl curMask curPost s)
    (hSt' : s'.st = f.retSt) (hMem' : s'.mem0 = s.mem0) :
    lex3Le (progressOf cert s [f]) (progressOf cert s' []) := by
  rcases hStk with ⟨_, h2, _, _, _, _, _, _, _, _, _, _, _, hC0, hPres, hRest⟩
  have hf0 : f.callerLvl = 0 := hRest
  obtain ⟨_, hEp, hPh, hEpLe, hM570, hNoM570⟩ := hC0 hf0
  dsimp only [progressOf, mainProgress]
  rw [hSt', hMem']
  cases hE1 : cert.epochInfo f.callerSnap.st with
  | mk ep1 r1 =>
    rcases r1 with ⟨ph1, pk1?⟩
    cases hE2 : cert.epochInfo f.retSt with
    | mk ep2 r2 =>
      rcases r2 with ⟨ph2, pk2?⟩
      have hep1 : f.callerEp = ep1 := by rw [hEp]; unfold DagPushCert.epochOf; rw [hE1]
      have hph1 : f.callerPh = ph1 := by rw [hPh]; unfold DagPushCert.phaseOf; rw [hE1]
      have hep2 : cert.epochOf f.retSt = ep2 := by unfold DagPushCert.epochOf; rw [hE2]
      have hph2 : cert.phaseOf f.retSt = ph2 := by unfold DagPushCert.phaseOf; rw [hE2]
      rw [hep1, hep2] at hEpLe
      dsimp only
      cases hIn : f.callerInM570 with
      | false =>
        have hNone : pk1? = none := by
          have := hNoM570 hIn; rw [hE1] at this; exact this
        subst hNone
        have hPh0 : ph1 = 0 := (epochInfo_none_spec hE1).2
        subst hPh0
        rcases Nat.lt_or_eq_of_le hEpLe with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, by
            cases pk2? with
            | none => exact Or.inr ⟨rfl, Nat.zero_le _⟩
            | some pk2 =>
              dsimp only
              cases pk2.kind with
              | single => exact Or.inr ⟨rfl, Nat.zero_le _⟩
              | jLoop =>
                dsimp only
                by_cases hz : 0 < s'.j.toNat
                · exact Or.inl hz
                · exact Or.inr ⟨by omega, Nat.zero_le _⟩
              | m570Loop =>
                dsimp only
                by_cases hz : 0 < (s.mem0 570).toNat
                · exact Or.inl hz
                · exact Or.inr ⟨by omega, Nat.zero_le _⟩⟩
      | true =>
        obtain ⟨hNo570, hEpEq, hPhLe, pk, hPk, hKind⟩ := hM570 hIn
        rw [hE1] at hPk; dsimp only at hPk; subst hPk
        rw [hep1, hep2] at hEpEq
        rw [hph1, hph2] at hPhLe
        have hPk2Eq : pk2? = some pk := by
          cases hpk2 : pk2? with
          | none =>
            have hOdd := (epochInfo_some_spec hE1).choose_spec.choose_spec.1
            have hEv := (epochInfo_none_spec (hpk2 ▸ hE2)).1
            omega
          | some pk2 =>
            congr 1; exact (epochInfo_eq_epoch_eq_pk hE1 (hEpEq ▸ hpk2 ▸ hE2)).symm
        subst hPk2Eq
        have h570Eq : s.mem0 570 = f.callerSnap.mem0 570 :=
          hPres 570 rfl (entSlot_not_slotId (by omega) h2 .s570) hNo570
        dsimp only; rw [hKind, h570Eq]
        exact Or.inr ⟨hEpEq.symm, Or.inr ⟨rfl, hPhLe⟩⟩

end Cryptix.CertiWHIR.Exec.TraceExtract
