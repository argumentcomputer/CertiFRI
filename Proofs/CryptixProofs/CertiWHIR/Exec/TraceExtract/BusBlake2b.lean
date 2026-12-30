import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusBase

/-!
# Boundary 1, Stage 1F-b: Physical-Coordinate BLAKE2b-512, `packTable` & `b2Table` Extraction

Unifies `CoreChipAir` v2 and `WhirVerAir` through `SharedBlake2bTrace` and extracts:
1. **Exact Hypercube Coordinates** (`laneOfBits_bitsOfNat`, `laneRotP1OfBits_bitsOfNat`,
   `halfRoundOfBits_bitsOfNat`, `h0OfBits_bitsOfNat`).
2. **Physical `b2TableOfTrace` & `packTableOfTrace`** directly from committed base-field trace `W`.
3. **Unbroken 26-Step Chains (`shared_b2_unbroken_26_step_chains`)** from `TAG_B2_HCARRY` +
   `p0_1_blake2b_unbroken_26_step_chains`.
4. **Single-Valued `TAG_B2_OUT` (`shared_tagB2Out_sound`)** & **Exact `k = 4, c = 1`
   `TAG_MSG_PAIR` / `TAG_U64_PACK` Binding (`shared_u64Pack_client_sound`, `shared_b2_msg_words`)**.
5. **End-to-End RFC 7693 `BLAKE2b-512` Refinement (`shared_b2In_implies_compress`)** constructing
   `ValidBlake2bCompression` and invoking `blake2b512Air_refines_compress`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Exact Boolean Hypercube Coordinate Identities -/

private theorem laneOfBits_eq {EF : Type} [FieldOps EF] (xHi : Array EF) :
    laneOfBits xHi = xHi.getD 0 0 + ((1 : EF) + (1 : EF)) * xHi.getD 1 0 := rfl

private theorem laneRotP1OfBits_eq {EF : Type} [FieldOps EF] (xHi : Array EF) :
    laneRotP1OfBits xHi =
      ((1 : EF) - xHi.getD 0 0) + ((1 : EF) + (1 : EF)) *
        (xHi.getD 1 0 + xHi.getD 0 0 - ((1 : EF) + (1 : EF)) * xHi.getD 0 0 * xHi.getD 1 0) := rfl

private theorem h0OfBits_eq {EF : Type} [FieldOps EF] (xHi : Array EF) :
    h0OfBits xHi = xHi.getD 2 0 := rfl

private theorem halfRoundOfBits_eq {EF : Type} [FieldOps EF] (xHi : Array EF) :
    halfRoundOfBits xHi =
      halfRoundOfBits.go xHi ((1 : EF) + (1 : EF)) 2 0 1 (xHi.size - 2) := rfl

private theorem halfRoundOfBits_go_zero {EF : Type} [FieldOps EF]
    (xHi : Array EF) (two : EF) (idx : ℕ) (acc pow2 : EF) :
    halfRoundOfBits.go xHi two idx acc pow2 0 = acc := rfl

private theorem halfRoundOfBits_go_succ {EF : Type} [FieldOps EF]
    (xHi : Array EF) (two : EF) (idx : ℕ) (acc pow2 : EF) (rem : ℕ) :
    halfRoundOfBits.go xHi two idx acc pow2 (rem + 1) =
      halfRoundOfBits.go xHi two (idx + 1) (acc + pow2 * xHi.getD idx 0) (pow2 * two) rem := rfl

theorem laneOfBits_bitsOfNat {k : ℕ} (g : Fin (2 ^ k)) :
    laneOfBits (xHiOfBool (bitsOfNat k g.val)) = Goldilocks.ofNat (g.val % 4) := by
  rw [laneOfBits_eq]
  apply toZMod_injective
  rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_one,
      xHiOfBool_bitsOfNat_toZMod g 0, xHiOfBool_bitsOfNat_toZMod g 1, toZMod_ofNat]
  have h0 : (g.val >>> 0) % 2 = g.val % 2 := by simp
  have h1 : (g.val >>> 1) % 2 = (g.val / 2) % 2 := by simp [Nat.shiftRight_eq_div_pow]
  rw [h0, h1]
  have hdecomp : g.val % 4 = g.val % 2 + 2 * ((g.val / 2) % 2) := by omega
  rw [hdecomp]; push_cast; ring

theorem laneRotP1OfBits_bitsOfNat {k : ℕ} (g : Fin (2 ^ k)) :
    laneRotP1OfBits (xHiOfBool (bitsOfNat k g.val)) = Goldilocks.ofNat ((g.val % 4 + 1) % 4) := by
  rw [laneRotP1OfBits_eq, xHiOfBool_bitsOfNat_getD g 0, xHiOfBool_bitsOfNat_getD g 1]
  have h0 : (g.val >>> 0) % 2 = g.val % 2 := by simp
  have h1 : (g.val >>> 1) % 2 = (g.val / 2) % 2 := by simp [Nat.shiftRight_eq_div_pow]
  rw [h0, h1]
  have hmod : g.val % 4 = 0 ∨ g.val % 4 = 1 ∨ g.val % 4 = 2 ∨ g.val % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have ha : g.val % 2 = 0 := by omega
    have hb : (g.val / 2) % 2 = 0 := by omega
    rw [ha, hb, h]; decide
  · have ha : g.val % 2 = 1 := by omega
    have hb : (g.val / 2) % 2 = 0 := by omega
    rw [ha, hb, h]; decide
  · have ha : g.val % 2 = 0 := by omega
    have hb : (g.val / 2) % 2 = 1 := by omega
    rw [ha, hb, h]; decide
  · have ha : g.val % 2 = 1 := by omega
    have hb : (g.val / 2) % 2 = 1 := by omega
    rw [ha, hb, h]; decide

theorem h0OfBits_bitsOfNat {k : ℕ} (g : Fin (2 ^ k)) :
    h0OfBits (xHiOfBool (bitsOfNat k g.val)) = Goldilocks.ofNat ((g.val / 4) % 2) := by
  rw [h0OfBits_eq, xHiOfBool_bitsOfNat_getD g 2]
  have h2 : (g.val >>> 2) % 2 = (g.val / 4) % 2 := by simp [Nat.shiftRight_eq_div_pow]
  rw [h2]
  have hlt := Nat.mod_lt (g.val / 4) (by decide : 0 < 2)
  by_cases h1 : (g.val / 4) % 2 = 1
  · simp [h1]; decide
  · have h0 : (g.val / 4) % 2 = 0 := by omega
    simp [h0]; decide

theorem halfRoundOfBits_bitsOfNat {k : ℕ} (hk : 2 ≤ k) (g : Fin (2 ^ k)) :
    halfRoundOfBits (xHiOfBool (bitsOfNat k g.val)) = Goldilocks.ofNat (g.val / 4) := by
  set xHi := xHiOfBool (bitsOfNat k g.val)
  have hsz : xHi.size = k := by simp [xHi, xHiOfBool]
  have hgo : ∀ (rem idx : ℕ) (acc pow2 : Goldilocks) (accN : ℕ),
      Goldilocks.toZMod acc = (accN : GoldilocksField) →
      Goldilocks.toZMod pow2 = ((2 ^ (idx - 2) : ℕ) : GoldilocksField) →
      2 ≤ idx →
      Goldilocks.toZMod (halfRoundOfBits.go xHi ((1 : Goldilocks) + 1) idx acc pow2 rem) =
        ((accN + 2 ^ (idx - 2) * ((g.val / 2 ^ idx) % 2 ^ rem) : ℕ) : GoldilocksField) := by
    intro rem
    induction rem with
    | zero =>
      intro idx acc pow2 accN hacc _ _
      rw [halfRoundOfBits_go_zero, hacc]
      simp [Nat.mod_one]
    | succ rem ih =>
      intro idx acc pow2 accN hacc hpow hidx2
      rw [halfRoundOfBits_go_succ]
      have hbit : Goldilocks.toZMod (xHi.getD idx 0) = (((g.val / 2 ^ idx) % 2 : ℕ) : GoldilocksField) := by
        simpa [xHi, Nat.shiftRight_eq_div_pow] using xHiOfBool_bitsOfNat_toZMod g idx
      have hacc' : Goldilocks.toZMod (acc + pow2 * xHi.getD idx 0) =
          ((accN + 2 ^ (idx - 2) * ((g.val / 2 ^ idx) % 2) : ℕ) : GoldilocksField) := by
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, hacc, hpow, hbit]
        push_cast; ring
      have hpow' : Goldilocks.toZMod (pow2 * ((1 : Goldilocks) + 1)) =
          ((2 ^ (idx + 1 - 2) : ℕ) : GoldilocksField) := by
        rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_one, hpow]
        have he : idx + 1 - 2 = (idx - 2) + 1 := by omega
        rw [he, pow_succ]; push_cast; ring
      rw [ih (idx + 1) _ _ (accN + 2 ^ (idx - 2) * ((g.val / 2 ^ idx) % 2)) hacc' hpow' (by omega)]
      have he : idx + 1 - 2 = (idx - 2) + 1 := by omega
      have hmod : (g.val / 2 ^ idx) % 2 ^ (rem + 1) =
          (g.val / 2 ^ idx) % 2 + 2 * ((g.val / 2 ^ (idx + 1)) % 2 ^ rem) := by
        set q := g.val / 2 ^ idx
        have hq2 : g.val / 2 ^ (idx + 1) = q / 2 := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hq2, pow_succ']
        have h1 := Nat.div_add_mod q (2 * 2 ^ rem)
        have h2 := Nat.div_add_mod q 2
        have h3 := Nat.div_add_mod (q / 2) (2 ^ rem)
        have h4 : q / (2 * 2 ^ rem) = q / 2 / 2 ^ rem := by rw [← Nat.div_div_eq_div_mul]
        rw [h4] at h1
        have hmul : 2 * 2 ^ rem * (q / 2 / 2 ^ rem) = 2 * (2 ^ rem * (q / 2 / 2 ^ rem)) := by ring
        linarith
      rw [hmod, he, pow_succ]
      push_cast; ring
  apply toZMod_injective
  rw [halfRoundOfBits_eq, hsz, hgo (k - 2) 2 0 1 0 (by simp [Goldilocks.toZMod_zero])
    (by simp [Goldilocks.toZMod_one]) (le_refl 2)]
  have hlt : g.val / 4 < 2 ^ (k - 2) := by
    have hpow : 4 * 2 ^ (k - 2) = 2 ^ k := by
      have : k = 2 + (k - 2) := by omega
      conv_rhs => rw [this, pow_add]; norm_num
    have := g.isLt; omega
  rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.mod_eq_of_lt hlt, toZMod_ofNat]
  simp

theorem gl_ofNat_toNat_eq_of_lt {n : ℕ} (hn : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat = n := by
  rw [gl_toNat_eq_toZMod_val, toZMod_ofNat, ZMod.val_natCast_of_lt hn]

theorem gl_toNat_ofNat_self (x : Goldilocks) : Goldilocks.ofNat x.toNat = x := by
  apply toZMod_injective
  rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]

theorem u64OfHalves_eq_u64OfBytes {b : Fin 8 → ℕ} (hb : ∀ j, b j < 256) :
    u64OfHalves (lo32Nat b) (hi32Nat b) = u64OfBytes b := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (u64OfHalves (lo32Nat b) (hi32Nat b)).toNat = (u64OfBytes b).toNat
  rw [u64OfHalves_toNat _ _ (lo32Nat_lt b hb) (hi32Nat_lt b hb), u64OfBytes_toNat b hb]
  unfold wordNat; unfold lo32Nat hi32Nat; ring

theorem u64Lo32_u64OfHalves {lo hi : ℕ} (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    u64Lo32 (u64OfHalves lo hi) = lo ∧ u64Hi32 (u64OfHalves lo hi) = hi := by
  have ht := u64OfHalves_toNat lo hi hlo hhi
  unfold u64Lo32 u64Hi32
  rw [ht]; constructor <;> omega

/-! ## 2. Unified `SharedBlake2bTrace` & Physical-Coordinate `b2Table` / `packTable` -/

/-- Shared BLAKE2b + message-schedule + byte-XOR + carry4 + domain-H0 bus invariants common to
BOTH `CoreChipAir` v2 (`Hop 3`) and `WhirVerAir` (`Hop 4` / `4a` / `4b`). -/
structure SharedBlake2bTrace (m : ℕ) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem) (pubItems : List GlBusItem) where
  hm_ge     : 5 ≤ m
  hm_le     : m ≤ 27
  hwt       : GlBusWellTyped ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems)
  hbal      : Cryptix.CertiFRI.Stark.Model.Balanced
                (((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).map GlBusItem.toModel)
  hlenRow   : ∀ g, (rowItems g).length ≤ 35
  hlenPub   : pubItems.length ≤ 32
  -- Selector exclusivity & residual-zero on BLAKE2b rows
  hPart     : ∀ g : Fin (2 ^ (m - 2)),
    (selG (W g) = 0 ∨ selG (W g) = 1) ∧
    (selBInit (W g) = 0 ∨ selBInit (W g) = 1) ∧
    (selBFin (W g) = 0 ∨ selBFin (W g) = 1) ∧
    ¬(selG (W g) = 1 ∧ selBInit (W g) = 1) ∧
    ¬(selG (W g) = 1 ∧ selBFin (W g) = 1) ∧
    ¬(selBInit (W g) = 1 ∧ selBFin (W g) = 1)
  hGRes     : ∀ g : Fin (2 ^ (m - 2)), selG (W g) = 1 →
    rowItems g = gCallBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g) ∧
    ∀ r ∈ gCallResiduals inv2_32Base (W g) (traceShiftIn W g), r = Goldilocks.zero
  hBIRes    : ∀ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 →
    rowItems g = b2InitBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) ∧
    ∀ r ∈ b2BoundaryResiduals (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g), r = Goldilocks.zero
  hBFRes    : ∀ g : Fin (2 ^ (m - 2)), selBFin (W g) = 1 →
    rowItems g = b2FinBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g) ∧
    (∀ r ∈ b2BoundaryResiduals (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g), r = Goldilocks.zero) ∧
    (∀ r ∈ b2FinPredResiduals (W g) (traceShiftIn W g), r = Goldilocks.zero)
  -- Lookup soundness (`TAG_XOR`, `TAG_CARRY4`, `TAG_V7_CIRC`)
  hXorSound : ∀ {a b c : Goldilocks},
    (1, tagXor, [a, b, c]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems →
    a.toNat < 256 ∧ b.toNat < 256 ∧ c.toNat < 256 ∧ c.toNat = Nat.xor a.toNat b.toNat
  hCarry4   : ∀ {v0 v1 v2 v3 : Goldilocks},
    (1, tagCarry4, [v0, v1, v2, v3]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems →
    ∃ c0 c1 c2 c3 : ℕ, c0 ≤ 2 ∧ c1 ≤ 2 ∧ c2 ≤ 2 ∧ c3 ≤ 2 ∧
      v0 = Goldilocks.ofNat c0 ∧ v1 = Goldilocks.ofNat c1 ∧
      v2 = Goldilocks.ofNat c2 ∧ v3 = Goldilocks.ofNat c3
  hV7Circ   : ∀ {domId h6Lo h6Hi h7Lo h7Hi : Goldilocks},
    (1, tagV7Circ, [0, domId, h6Lo, h6Hi, h7Lo, h7Hi]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems →
    domId.toNat < numBlake2bDomains ∧
    let h0 := blake2bDomainH0 domId.toNat
    h6Lo = Goldilocks.ofNat (h0.w6.toNat % 2 ^ 32) ∧
    h6Hi = Goldilocks.ofNat (h0.w6.toNat / 2 ^ 32) ∧
    h7Lo = Goldilocks.ofNat (h0.w7.toNat % 2 ^ 32) ∧
    h7Hi = Goldilocks.ofNat (h0.w7.toNat / 2 ^ 32)
  -- Exclusive tag-emitter predicates (zero `pubItems` carry internal BLAKE2b tags!)
  hNoPubInt : ∀ it ∈ pubItems,
    it.2.1 ≠ tagB2HCarry ∧ it.2.1 ≠ tagB2In ∧ it.2.1 ≠ tagB2Out ∧
    it.2.1 ≠ tagMsgPair ∧ it.2.1 ≠ tagU64Pack
  hB2HCarryOnly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagB2HCarry →
    selBInit (W g) = 1 ∨ selBFin (W g) = 1
  hB2InOnly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagB2In →
    it.1 = -1 ∨ it.1 = 0 ∨ selBInit (W g) = 1
  hB2OutOnly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagB2Out →
    it.1 = 1 ∨ it.1 = 0 ∨ selBFin (W g) = 1
  -- Message-schedule rows (`isSM g q`) emit `msgScheduleBusItems q (W g)` and are the ONLY `-1`
  -- emitters on `tagMsgPair` and ONLY `+1` emitters on `tagU64Pack`!
  isSM      : Fin (2 ^ (m - 2)) → Fin 4 → Prop
  hSMDec    : ∀ g q, Decidable (isSM g q)
  hSMDisj   : ∀ g q1 q2, isSM g q1 → isSM g q2 → q1 = q2
  hSMItems  : ∀ g q, isSM g q → rowItems g = msgScheduleBusItems q (W g)
  hMsgPairOnly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagMsgPair →
    selG (W g) = 1 ∨ ∃ q : Fin 4, isSM g q
  -- Every non-`isSM` item on `tagU64Pack` has multiplicity `0` OR `-4` with all 4 word limbs `< 2^32`!
  hU64PackOnly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagU64Pack →
    (∃ q : Fin 4, isSM g q) ∨
    it.1 = 0 ∨
    (it.1 = -(Goldilocks.ofNat 4) ∧
      ∃ pid w0Lo w0Hi w1Lo w1Hi : Goldilocks,
        it.2.2 = [pid, w0Lo, w0Hi, w1Lo, w1Hi] ∧
        w0Lo.toNat < 2 ^ 32 ∧ w0Hi.toNat < 2 ^ 32 ∧ w1Lo.toNat < 2 ^ 32 ∧ w1Hi.toNat < 2 ^ 32)

/-- Helper: total bus length `< Goldilocks.order` for any `SharedBlake2bTrace`. -/
theorem SharedBlake2bTrace.bus_length_lt {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems) :
    ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length < Goldilocks.order := by
  have htr : ((List.finRange (2 ^ (m - 2))).flatMap rowItems).length ≤ 35 * 2 ^ (m - 2) := by
    have haux : ∀ l : List (Fin (2 ^ (m - 2))), (l.flatMap rowItems).length ≤ 35 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := T.hlenRow x; omega
    simpa [List.length_finRange] using haux (List.finRange (2 ^ (m - 2)))
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
  have hord : 35 * 2 ^ 25 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hbl := List.length_append (as := (List.finRange (2 ^ (m - 2))).flatMap rowItems) (bs := pubItems)
  have := T.hlenPub
  omega

/-- Helper: `4 * ((List.finRange _).flatMap rowItems ++ pubItems).length < Goldilocks.order`. -/
theorem SharedBlake2bTrace.four_mul_bus_length_lt {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems) :
    4 * ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length < Goldilocks.order := by
  have htr : ((List.finRange (2 ^ (m - 2))).flatMap rowItems).length ≤ 35 * 2 ^ (m - 2) := by
    have haux : ∀ l : List (Fin (2 ^ (m - 2))), (l.flatMap rowItems).length ≤ 35 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := T.hlenRow x; omega
    simpa [List.length_finRange] using haux (List.finRange (2 ^ (m - 2)))
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
  have hord : 4 * (35 * 2 ^ 25 + 32) < Goldilocks.order := by unfold Goldilocks.order; decide
  have hbl := List.length_append (as := (List.finRange (2 ^ (m - 2))).flatMap rowItems) (bs := pubItems)
  have := T.hlenPub
  omega

/-- Physical-coordinate `b2Table`: reads the 8 `UInt64` output words directly from the 4 physical
`B2Fin(hInit + 25, L)` macro-rows (`L = 0..3`) of committed trace `W`! -/
def b2TableOfTrace {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (hInit : ℕ) : Digest64 :=
  let h := hInit % Goldilocks.order
  let laneLo (L : ℕ) : UInt64 :=
    let idx := macroIdx (h + 25) L
    if hlt : idx < 2 ^ (m - 2) then
      u64OfBytes (fun j => (b2FinHOutLo (W ⟨idx, hlt⟩) j).toNat)
    else 0
  let laneHi (L : ℕ) : UInt64 :=
    let idx := macroIdx (h + 25) L
    if hlt : idx < 2 ^ (m - 2) then
      u64OfBytes (fun j => (b2FinHOutHi (W ⟨idx, hlt⟩) j).toNat)
    else 0
  ⟨laneLo 0, laneLo 1, laneLo 2, laneLo 3, laneHi 0, laneHi 1, laneHi 2, laneHi 3⟩

/-- Physical-coordinate `packTable`: looks up the unique `s_M_0` row whose `8 * hInit + p` matches
`Goldilocks.ofNat pairId` (for `p < 8`) and returns `(u64OfHalves mLo[2*p] mHi[2*p], u64OfHalves mLo[2*p+1] mHi[2*p+1])`! -/
noncomputable def packTableOfTrace {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (isSM0 : Fin (2 ^ (m - 2)) → Prop) (pairId : ℕ) : UInt64 × UInt64 := by
  classical
  exact
    if hex : ∃ (g : Fin (2 ^ (m - 2))) (p : Fin 8),
        isSM0 g ∧ Goldilocks.ofNat 8 * W g 2 0 + Goldilocks.ofNat p.val = Goldilocks.ofNat pairId then
      let g := Classical.choose hex
      let p := Classical.choose (Classical.choose_spec hex)
      let w0 := u64OfHalves (W g 0 ⟨2 * p.val, by omega⟩).toNat (W g 1 ⟨2 * p.val, by omega⟩).toNat
      let w1 := u64OfHalves (W g 0 ⟨2 * p.val + 1, by omega⟩).toNat (W g 1 ⟨2 * p.val + 1, by omega⟩).toNat
      (w0, w1)
    else (0, 0)

/-! ## 3. `TAG_B2_HCARRY`, Unbroken 26-Step Chains & Single-Valued `TAG_B2_OUT` -/

private theorem traceRow_mem_flatMap {m : ℕ} {rowItems : Fin (2 ^ (m - 2)) → List GlBusItem}
    (g : Fin (2 ^ (m - 2))) {it : GlBusItem} (hit : it ∈ rowItems g) :
    it ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
  List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hit⟩

private theorem gl_sub_25_eq_ofNat_iff {HMax hFin hInit : ℕ}
    (hMaxLt : HMax + 25 < Goldilocks.order) (hFinLt : hFin < HMax) (hInitLt : hInit < HMax) :
    Goldilocks.ofNat hFin - Goldilocks.ofNat 25 = Goldilocks.ofNat hInit ↔ hFin = hInit + 25 := by
  constructor
  · intro heq
    have hadd : Goldilocks.ofNat hFin = Goldilocks.ofNat (hInit + 25) := by
      apply toZMod_injective
      have hz := congrArg Goldilocks.toZMod heq
      rw [Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat] at hz
      rw [toZMod_ofNat, toZMod_ofNat, Nat.cast_add]
      linear_combination hz
    exact gl_ofNat_inj_of_lt (by omega) (by omega) hadd
  · intro heq
    subst heq
    apply toZMod_injective
    rw [Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add]
    ring

/-- **`TAG_B2_HCARRY` Exact Pairing Theorem:**
1. Every `B2Init(hInit, L)` forces `hInit + 25 < 2^(m-4)`, `selBFin` at `(hInit + 25, L)` AND
   `(hInit + 25, (L+1)%4)`, with EXACT `lo32`/`hi32` match of `b2FinHInLo`/`b2FinHInHi` to `gA2`/`gB2`!
2. Every `B2Fin(hFin, L)` forces `25 ≤ hFin`, `selBInit` at `(hFin - 25, L)` AND `(hFin - 25, (L+3)%4)`! -/
theorem SharedBlake2bTrace.b2HCarry_sound {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems) :
    let HMax := 2 ^ (m - 4)
    ∀ (h : ℕ) (hh : h < HMax) (L : Fin 4),
      (selBInit (traceToNat W (macroIdx h L.val)) = 1 →
        ∃ (h25 : h + 25 < HMax),
          let gI : Fin (2 ^ (m - 2)) := ⟨macroIdx h L.val, by
            unfold macroIdx; have := T.hm_ge
            have h4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
            omega⟩
          let gF0 : Fin (2 ^ (m - 2)) := ⟨macroIdx (h + 25) L.val, by
            unfold macroIdx; have := T.hm_ge
            have h4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
            omega⟩
          let gF1 : Fin (2 ^ (m - 2)) := ⟨macroIdx (h + 25) ((L.val + 1) % 4), by
            unfold macroIdx; have := T.hm_ge
            have h4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
            have := Nat.mod_lt (L.val + 1) (by decide : 0 < 4); omega⟩
          selBFin (W gF0) = 1 ∧ selBFin (W gF1) = 1 ∧
          lo32 (b2FinHInLo (W gF0)) = lo32 (gA2 (W gI)) ∧
          hi32 (b2FinHInLo (W gF0)) = hi32 (gA2 (W gI)) ∧
          lo32 (b2FinHInHi (W gF1)) = lo32 (gB2 (W gI)) ∧
          hi32 (b2FinHInHi (W gF1)) = hi32 (gB2 (W gI))) ∧
      (selBFin (traceToNat W (macroIdx h L.val)) = 1 →
        25 ≤ h ∧
        selBInit (traceToNat W (macroIdx (h - 25) L.val)) = 1 ∧
        selBInit (traceToNat W (macroIdx (h - 25) ((L.val + 3) % 4))) = 1) := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hHMaxLt : 2 ^ (m - 4) + 25 < Goldilocks.order := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    unfold Goldilocks.order; omega
  have hord4 : 4 < Goldilocks.order := by unfold Goldilocks.order; decide
  have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
  have h01 : (0 : Goldilocks) ≠ (1 : Goldilocks) := by decide
  have htraceEq : ∀ (h : ℕ) (L : ℕ) (hlt : macroIdx h L < 2 ^ (m - 2)),
      traceToNat W (macroIdx h L) = W ⟨macroIdx h L, hlt⟩ := fun h L hlt => by
    simp [traceToNat, hlt]
  -- Helper: any `it ∈ b2InitBusItems` with `it.2.1 = tagB2HCarry` has `it.1 = -1` and exact half 0 or 1
  have hBI_hc : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem),
      it ∈ b2InitBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) →
      it.2.1 = tagB2HCarry →
      it = (-1, tagB2HCarry, [Goldilocks.ofNat (g.val / 4), Goldilocks.ofNat (g.val % 4), 0,
              lo32 (gA2 (W g)), hi32 (gA2 (W g))]) ∨
      it = (-1, tagB2HCarry, [Goldilocks.ofNat (g.val / 4), Goldilocks.ofNat ((g.val % 4 + 1) % 4), 1,
              lo32 (gB2 (W g)), hi32 (gB2 (W g))]) := by
    intro g it hit htag
    unfold b2InitBusItems at hit
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g,
        laneOfBits_bitsOfNat g, laneRotP1OfBits_bitsOfNat g] at hit
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with ((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl))
    all_goals first
      | (dsimp only at htag; exact absurd htag (by decide))
      | exact Or.inl rfl
      | exact Or.inr rfl
  have hBF_hc : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem),
      it ∈ b2FinBusItems (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g) →
      it.2.1 = tagB2HCarry →
      it = (1, tagB2HCarry, [Goldilocks.ofNat (g.val / 4) - Goldilocks.ofNat 25, Goldilocks.ofNat (g.val % 4), 0,
              lo32 (b2FinHInLo (W g)), hi32 (b2FinHInLo (W g))]) ∨
      it = (1, tagB2HCarry, [Goldilocks.ofNat (g.val / 4) - Goldilocks.ofNat 25, Goldilocks.ofNat (g.val % 4), 1,
              lo32 (b2FinHInHi (W g)), hi32 (b2FinHInHi (W g))]) := by
    intro g it hit htag
    unfold b2FinBusItems at hit
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g, laneOfBits_bitsOfNat g] at hit
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals first
      | (dsimp only at htag; exact absurd htag (by decide))
      | exact Or.inl rfl
      | exact Or.inr rfl
  -- Two symmetric match helpers: `-1` requires `+1` from `s_B_fin`, `+1` requires `-1` from `s_B_init`!
  have hMatchBF : ∀ (hInit L half : ℕ) (lo hi : Goldilocks),
      hInit < 2 ^ (m - 4) → (hLLt : L < 4) → half < 2 →
      (-1, tagB2HCarry, [Goldilocks.ofNat hInit, Goldilocks.ofNat L, Goldilocks.ofNat half, lo, hi]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems →
      ∃ (h25 : hInit + 25 < 2 ^ (m - 4)),
        let gF : Fin (2 ^ (m - 2)) := ⟨macroIdx (hInit + 25) L, by unfold macroIdx; have := hm4; have := hLLt; omega⟩
        selBFin (W gF) = 1 ∧
        (half = 0 → lo32 (b2FinHInLo (W gF)) = lo ∧ hi32 (b2FinHInLo (W gF)) = hi) ∧
        (half = 1 → lo32 (b2FinHInHi (W gF)) = lo ∧ hi32 (b2FinHInHi (W gF)) = hi) := by
    intro hInit L half lo hi hhLt hLLt hhf hex
    obtain ⟨it, hit, htag, hvals, g, hgBF, hmemG⟩ :=
      glBus_exists_server_of_const_client T.hwt T.hbal tagB2HCarry (by decide)
        [Goldilocks.ofNat hInit, Goldilocks.ofNat L, Goldilocks.ofNat half, lo, hi] rfl
        (-1 : Goldilocks) hm1_ne0
        (fun it => ∃ g : Fin (2 ^ (m - 2)), selBFin (W g) = 1 ∧ it ∈ rowItems g)
        (Or.inr (by rw [hm1_neg, h1_nat, one_mul]; exact T.bus_length_lt))
        ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
        (fun it hit htag _ => by
          rcases List.mem_append.mp hit with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
            rcases T.hB2HCarryOnly g it hm htag with hBI | hBF
            · rw [(T.hBIRes g hBI).1] at hm
              rcases hBI_hc g it hm htag with rfl | rfl <;> exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨g, hBF, hm⟩)
          · exact absurd htag (T.hNoPubInt it h2).1)
    rw [(T.hBFRes g hgBF).1] at hmemG
    have hgH : g.val / 4 < 2 ^ (m - 4) := by have := g.isLt; omega
    have hgL : g.val % 4 < 4 := Nat.mod_lt _ (by decide)
    rcases hBF_hc g it hmemG htag with rfl | rfl
    · dsimp only at hvals
      rcases List.cons.inj hvals with ⟨eh, hvals⟩
      rcases List.cons.inj hvals with ⟨el, hvals⟩
      rcases List.cons.inj hvals with ⟨ehf, hvals⟩
      rcases List.cons.inj hvals with ⟨elo, hvals⟩
      rcases List.cons.inj hvals with ⟨ehi, _⟩
      have hFinEq : g.val / 4 = hInit + 25 :=
        (gl_sub_25_eq_ofNat_iff hHMaxLt hgH hhLt).mp eh
      have hLEq : g.val % 4 = L := gl_ofNat_inj_of_lt (by omega) (by omega) el
      have hhf0 : half = 0 := by
        have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := rfl
        rw [h0eq] at ehf
        exact (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; omega) ehf).symm
      have hgEq : g = ⟨macroIdx (hInit + 25) L, by unfold macroIdx; omega⟩ := by
        ext; dsimp [macroIdx]; omega
      rw [hgEq] at hgBF elo ehi
      exact ⟨by omega, hgBF, fun _ => ⟨elo, ehi⟩, fun h1 => by omega⟩
    · dsimp only at hvals
      rcases List.cons.inj hvals with ⟨eh, hvals⟩
      rcases List.cons.inj hvals with ⟨el, hvals⟩
      rcases List.cons.inj hvals with ⟨ehf, hvals⟩
      rcases List.cons.inj hvals with ⟨elo, hvals⟩
      rcases List.cons.inj hvals with ⟨ehi, _⟩
      have hFinEq : g.val / 4 = hInit + 25 :=
        (gl_sub_25_eq_ofNat_iff hHMaxLt hgH hhLt).mp eh
      have hLEq : g.val % 4 = L := gl_ofNat_inj_of_lt (by omega) (by omega) el
      have hhf1 : half = 1 := by
        have h1eq : (1 : Goldilocks) = Goldilocks.ofNat 1 := rfl
        rw [h1eq] at ehf
        exact (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; omega) ehf).symm
      have hgEq : g = ⟨macroIdx (hInit + 25) L, by unfold macroIdx; omega⟩ := by
        ext; dsimp [macroIdx]; omega
      rw [hgEq] at hgBF elo ehi
      exact ⟨by omega, hgBF, fun h0 => by omega, fun _ => ⟨elo, ehi⟩⟩
  have hMatchBI : ∀ (hFin L half : ℕ) (lo hi : Goldilocks),
      hFin < 2 ^ (m - 4) → L < 4 → half < 2 →
      (1, tagB2HCarry, [Goldilocks.ofNat hFin - Goldilocks.ofNat 25, Goldilocks.ofNat L, Goldilocks.ofNat half, lo, hi]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems →
      25 ≤ hFin ∧
      (half = 0 → selBInit (traceToNat W (macroIdx (hFin - 25) L)) = 1) ∧
      (half = 1 → selBInit (traceToNat W (macroIdx (hFin - 25) ((L + 3) % 4))) = 1) := by
    intro hFin L half lo hi hhLt hLLt hhf hex
    obtain ⟨it, hit, htag, hvals, g, hgBI, hmemG⟩ :=
      glBus_exists_server_of_const_client T.hwt T.hbal tagB2HCarry (by decide)
        [Goldilocks.ofNat hFin - Goldilocks.ofNat 25, Goldilocks.ofNat L, Goldilocks.ofNat half, lo, hi] rfl
        (1 : Goldilocks) h1_ne0
        (fun it => ∃ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 ∧ it ∈ rowItems g)
        (Or.inl (by rw [h1_nat, one_mul]; exact T.bus_length_lt))
        ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
        (fun it hit htag _ => by
          rcases List.mem_append.mp hit with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
            rcases T.hB2HCarryOnly g it hm htag with hBI | hBF
            · exact Or.inr (Or.inr ⟨g, hBI, hm⟩)
            · rw [(T.hBFRes g hBF).1] at hm
              rcases hBF_hc g it hm htag with rfl | rfl <;> exact Or.inl rfl
          · exact absurd htag (T.hNoPubInt it h2).1)
    rw [(T.hBIRes g hgBI).1] at hmemG
    have hgH : g.val / 4 < 2 ^ (m - 4) := by have := g.isLt; omega
    have hgL : g.val % 4 < 4 := Nat.mod_lt _ (by decide)
    rcases hBI_hc g it hmemG htag with rfl | rfl
    · dsimp only at hvals
      rcases List.cons.inj hvals with ⟨eh, hvals⟩
      rcases List.cons.inj hvals with ⟨el, hvals⟩
      rcases List.cons.inj hvals with ⟨ehf, _⟩
      have hFinEq : hFin = g.val / 4 + 25 :=
        (gl_sub_25_eq_ofNat_iff hHMaxLt hhLt hgH).mp eh.symm
      have hLEq : g.val % 4 = L := gl_ofNat_inj_of_lt (by omega) (by omega) el
      have hhf0 : half = 0 := by
        have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := rfl
        rw [h0eq] at ehf
        exact (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; omega) ehf).symm
      have hgEq : macroIdx (hFin - 25) L = g.val := by unfold macroIdx; omega
      refine ⟨by omega, fun _ => ?_, fun h1 => by omega⟩
      rw [hgEq, show traceToNat W g.val = W g by simp [traceToNat, g.isLt]]
      exact hgBI
    · dsimp only at hvals
      rcases List.cons.inj hvals with ⟨eh, hvals⟩
      rcases List.cons.inj hvals with ⟨el, hvals⟩
      rcases List.cons.inj hvals with ⟨ehf, _⟩
      have hFinEq : hFin = g.val / 4 + 25 :=
        (gl_sub_25_eq_ofNat_iff hHMaxLt hhLt hgH).mp eh.symm
      have hLEq : (g.val % 4 + 1) % 4 = L :=
        gl_ofNat_inj_of_lt (by have := Nat.mod_lt (g.val % 4 + 1) (by decide : 0 < 4); omega) (by omega) el
      have hhf1 : half = 1 := by
        have h1eq : (1 : Goldilocks) = Goldilocks.ofNat 1 := rfl
        rw [h1eq] at ehf
        exact (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; omega) ehf).symm
      have hgL' : g.val % 4 = (L + 3) % 4 := by omega
      have hgEq : macroIdx (hFin - 25) ((L + 3) % 4) = g.val := by unfold macroIdx; omega
      refine ⟨by omega, fun h0 => by omega, fun _ => ?_⟩
      rw [hgEq, show traceToNat W g.val = W g by simp [traceToNat, g.isLt]]
      exact hgBI
  dsimp only
  intro h hh L
  have hidxLt : macroIdx h L.val < 2 ^ (m - 2) := by unfold macroIdx; omega
  let g0 : Fin (2 ^ (m - 2)) := ⟨macroIdx h L.val, hidxLt⟩
  have hg0Div : g0.val / 4 = h := by dsimp [g0, macroIdx]; omega
  have hg0Mod : g0.val % 4 = L.val := by dsimp [g0, macroIdx]; omega
  constructor
  · intro hBI
    rw [htraceEq h L.val hidxLt] at hBI
    have hitems := (T.hBIRes g0 hBI).1
    have h0eq : Goldilocks.ofNat 0 = (0 : Goldilocks) := rfl
    have h1eq : Goldilocks.ofNat 1 = (1 : Goldilocks) := rfl
    have hm0 : (-1, tagB2HCarry, [Goldilocks.ofNat h, Goldilocks.ofNat L.val, Goldilocks.ofNat 0,
        lo32 (gA2 (W g0)), hi32 (gA2 (W g0))]) ∈ rowItems g0 := by
      rw [hitems]; unfold b2InitBusItems
      rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g0,
          laneOfBits_bitsOfNat g0, hg0Div, hg0Mod, h0eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hm1 : (-1, tagB2HCarry, [Goldilocks.ofNat h, Goldilocks.ofNat ((L.val + 1) % 4), Goldilocks.ofNat 1,
        lo32 (gB2 (W g0)), hi32 (gB2 (W g0))]) ∈ rowItems g0 := by
      rw [hitems]; unfold b2InitBusItems
      rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g0,
          laneRotP1OfBits_bitsOfNat g0, hg0Div, hg0Mod, h1eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨h25, hBF0, hEq0, _⟩ := hMatchBF h L.val 0 _ _ hh L.isLt (by decide) (traceRow_mem_flatMap g0 hm0)
    obtain ⟨_, hBF1, _, hEq1⟩ := hMatchBF h ((L.val + 1) % 4) 1 _ _ hh (Nat.mod_lt _ (by decide)) (by decide)
      (traceRow_mem_flatMap g0 hm1)
    exact ⟨h25, hBF0, hBF1, (hEq0 rfl).1, (hEq0 rfl).2, (hEq1 rfl).1, (hEq1 rfl).2⟩
  · intro hBF
    rw [htraceEq h L.val hidxLt] at hBF
    have hitems := (T.hBFRes g0 hBF).1
    have h0eq : Goldilocks.ofNat 0 = (0 : Goldilocks) := rfl
    have h1eq : Goldilocks.ofNat 1 = (1 : Goldilocks) := rfl
    have hm0 : (1, tagB2HCarry, [Goldilocks.ofNat h - Goldilocks.ofNat 25, Goldilocks.ofNat L.val, Goldilocks.ofNat 0,
        lo32 (b2FinHInLo (W g0)), hi32 (b2FinHInLo (W g0))]) ∈ rowItems g0 := by
      rw [hitems]; unfold b2FinBusItems
      rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g0,
          laneOfBits_bitsOfNat g0, hg0Div, hg0Mod, h0eq]
      exact List.mem_append_right _ List.mem_cons_self
    have hm1 : (1, tagB2HCarry, [Goldilocks.ofNat h - Goldilocks.ofNat 25, Goldilocks.ofNat L.val, Goldilocks.ofNat 1,
        lo32 (b2FinHInHi (W g0)), hi32 (b2FinHInHi (W g0))]) ∈ rowItems g0 := by
      rw [hitems]; unfold b2FinBusItems
      rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g0,
          laneOfBits_bitsOfNat g0, hg0Div, hg0Mod, h1eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hge25, hBI0, _⟩ := hMatchBI h L.val 0 _ _ hh L.isLt (by decide) (traceRow_mem_flatMap g0 hm0)
    obtain ⟨_, _, hBI1⟩ := hMatchBI h L.val 1 _ _ hh L.isLt (by decide) (traceRow_mem_flatMap g0 hm1)
    exact ⟨hge25, hBI0 rfl, hBI1 rfl⟩

/-- **Unbroken 26-Step Chain Theorem (`p0_1_blake2b_unbroken_26_step_chains` Instantiated):**
Every `B2Init(hInit, L₀)` row (`hInit < 2^(m-4)`) forces an unbroken 26-step × 4-lane chain
`B2Init(hInit) → 24×sG(hInit+1..hInit+24) → B2Fin(hInit+25)` with `hInit % 2 = 0`! -/
theorem SharedBlake2bTrace.unbroken_chain_of_b2Init {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {hInit : ℕ} (hh : hInit < 2 ^ (m - 4)) (L₀ : Fin 4)
    (hBI0 : selBInit (traceToNat W (macroIdx hInit L₀.val)) = 1) :
    hInit + 25 < 2 ^ (m - 4) ∧
    hInit % 2 = 0 ∧
    (∀ L : Fin 4, selBInit (traceToNat W (macroIdx hInit L.val)) = 1) ∧
    (∀ (k : ℕ), 1 ≤ k → k ≤ 24 → ∀ L : Fin 4, selG (traceToNat W (macroIdx (hInit + k) L.val)) = 1) ∧
    (∀ L : Fin 4, selBFin (traceToNat W (macroIdx (hInit + 25) L.val)) = 1) := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hhc := T.b2HCarry_sound
  obtain ⟨h25, hBF0, _, _, _, _, _⟩ := (hhc hInit hh L₀).1 hBI0
  have hPartNat : ∀ g : ℕ,
      (selG (traceToNat W g) = 0 ∨ selG (traceToNat W g) = 1) ∧
      (selBInit (traceToNat W g) = 0 ∨ selBInit (traceToNat W g) = 1) ∧
      (selBFin (traceToNat W g) = 0 ∨ selBFin (traceToNat W g) = 1) ∧
      ¬(selG (traceToNat W g) = 1 ∧ selBFin (traceToNat W g) = 1) ∧
      ¬(selBInit (traceToNat W g) = 1 ∧ selBFin (traceToNat W g) = 1) := fun g => by
    unfold traceToNat; split_ifs with hlt
    · have hp := T.hPart ⟨g, hlt⟩
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    · have h01 : (0 : Goldilocks) ≠ 1 := by decide
      refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => h01 h.1, fun h => h01 h.1⟩
  have hGPred : ∀ h (L : Fin 4), selG (traceToNat W (macroIdx h L.val)) = 1 →
      ∀ r ∈ gCallResiduals inv2_32Base (traceToNat W (macroIdx h L.val)) (shiftInAt (traceToNat W) h L.val),
        r = Goldilocks.zero := fun h L hsg => by
    by_cases hlt : macroIdx h L.val < 2 ^ (m - 2)
    · have hW : traceToNat W (macroIdx h L.val) = W ⟨macroIdx h L.val, hlt⟩ := by simp [traceToNat, hlt]
      rw [hW] at hsg ⊢
      have hres := (T.hGRes ⟨macroIdx h L.val, hlt⟩ hsg).2
      have hsh : traceShiftIn W ⟨macroIdx h L.val, hlt⟩ = shiftInAt (traceToNat W) h L.val := by
        unfold traceShiftIn
        have hdiv : (⟨macroIdx h L.val, hlt⟩ : Fin (2 ^ (m - 2))).val / 4 = h := by dsimp [macroIdx]; omega
        have hmod : (⟨macroIdx h L.val, hlt⟩ : Fin (2 ^ (m - 2))).val % 4 = L.val := by dsimp [macroIdx]; omega
        rw [hdiv, hmod]
      rwa [hsh] at hres
    · exfalso; simp [traceToNat, hlt, selG] at hsg; exact absurd hsg (by decide)
  have hBFPred : ∀ h (L : Fin 4), selBFin (traceToNat W (macroIdx h L.val)) = 1 →
      ∀ r ∈ b2FinPredResiduals (traceToNat W (macroIdx h L.val)) (shiftInAt (traceToNat W) h L.val),
        r = Goldilocks.zero := fun h L hbf => by
    by_cases hlt : macroIdx h L.val < 2 ^ (m - 2)
    · have hW : traceToNat W (macroIdx h L.val) = W ⟨macroIdx h L.val, hlt⟩ := by simp [traceToNat, hlt]
      rw [hW] at hbf ⊢
      have hres := (T.hBFRes ⟨macroIdx h L.val, hlt⟩ hbf).2.2
      have hsh : traceShiftIn W ⟨macroIdx h L.val, hlt⟩ = shiftInAt (traceToNat W) h L.val := by
        unfold traceShiftIn
        have hdiv : (⟨macroIdx h L.val, hlt⟩ : Fin (2 ^ (m - 2))).val / 4 = h := by dsimp [macroIdx]; omega
        have hmod : (⟨macroIdx h L.val, hlt⟩ : Fin (2 ^ (m - 2))).val % 4 = L.val := by dsimp [macroIdx]; omega
        rw [hdiv, hmod]
      rwa [hsh] at hres
    · exfalso; simp [traceToNat, hlt, selBFin] at hbf; exact absurd hbf (by decide)
  have hCarry : ∀ h < 2 ^ (m - 4), ∀ L : Fin 4,
      (selBInit (traceToNat W (macroIdx h L.val)) = 1 →
        h + 25 < 2 ^ (m - 4) ∧
        selBFin (traceToNat W (macroIdx (h + 25) L.val)) = 1 ∧
        selBFin (traceToNat W (macroIdx (h + 25) ((L.val + 1) % 4))) = 1) ∧
      (selBFin (traceToNat W (macroIdx h L.val)) = 1 →
        25 ≤ h ∧
        selBInit (traceToNat W (macroIdx (h - 25) L.val)) = 1 ∧
        selBInit (traceToNat W (macroIdx (h - 25) ((L.val + 3) % 4))) = 1) := fun h hhLt L => by
    refine ⟨fun hbi => ?_, (hhc h hhLt L).2⟩
    obtain ⟨h25', hbf0', hbf1', _, _, _, _⟩ := (hhc h hhLt L).1 hbi
    have hlt0 : macroIdx (h + 25) L.val < 2 ^ (m - 2) := by unfold macroIdx; omega
    have hlt1 : macroIdx (h + 25) ((L.val + 1) % 4) < 2 ^ (m - 2) := by
      unfold macroIdx; have := Nat.mod_lt (L.val + 1) (by decide : 0 < 4); omega
    exact ⟨h25', by simpa [traceToNat, hlt0] using hbf0', by simpa [traceToNat, hlt1] using hbf1'⟩
  have hbfNat : selBFin (traceToNat W (macroIdx (hInit + 25) L₀.val)) = 1 := by
    have hlt0 : macroIdx (hInit + 25) L₀.val < 2 ^ (m - 2) := by unfold macroIdx; omega
    simpa [traceToNat, hlt0] using hBF0
  obtain ⟨_, hAllBI, hAllG, hAllBF⟩ :=
    p0_1_blake2b_unbroken_26_step_chains (2 ^ (m - 4)) (traceToNat W) hPartNat hGPred hBFPred hCarry
      (hInit + 25) h25 L₀ hbfNat
  have hsub : hInit + 25 - 25 = hInit := by omega
  rw [hsub] at hAllBI hAllG
  -- Extract `hInit % 2 = 0` from `sBI * h0OfBits = 0` in `b2BoundaryResiduals`!
  have heven : hInit % 2 = 0 := by
    have hltI : macroIdx hInit L₀.val < 2 ^ (m - 2) := by unfold macroIdx; omega
    let gI : Fin (2 ^ (m - 2)) := ⟨macroIdx hInit L₀.val, hltI⟩
    have hBI' : selBInit (W gI) = 1 := by simpa [gI, traceToNat, hltI] using hBI0
    have hres0 := (T.hBIRes gI hBI').2 (selBInit (W gI) * h0OfBits (xHiOfBool (bitsOfNat (m - 2) gI.val))) (by
      unfold b2BoundaryResiduals; exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    have hx4 : h0OfBits (xHiOfBool (bitsOfNat (m - 2) gI.val)) = Goldilocks.zero :=
      gl_mul_eq_zero_of_one hBI' hres0
    rw [h0OfBits_bitsOfNat gI] at hx4
    have hdiv : gI.val / 4 = hInit := by dsimp [gI, macroIdx]; omega
    rw [hdiv] at hx4
    have h0eq : (Goldilocks.zero : Goldilocks) = Goldilocks.ofNat 0 := rfl
    rw [h0eq] at hx4
    exact gl_ofNat_inj_of_lt (by have := Nat.mod_lt hInit (by decide : 0 < 2); unfold Goldilocks.order; omega)
      (by unfold Goldilocks.order; decide) hx4
  exact ⟨h25, heven, hAllBI, hAllG, hAllBF⟩

/-- **`TAG_B2_OUT` Single-Valued Extraction (`b2TableOfTrace`):**
ANY `+1` `TAG_B2_OUT` client at `(h, l, lo0, hi0, lo4, hi4)` forces:
- `l.toNat < 4`, `h.toNat + 25 < 2^(m-4)`, `selBFin` active at `(h.toNat + 25, l.toNat)`,
- All 4 limbs `< 2^32`, AND
- `(lo0, hi0, lo4, hi4) = digest64LaneLimbs (b2TableOfTrace W h.toNat) l.toNat`! -/
theorem SharedBlake2bTrace.tagB2Out_sound {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {h l lo0 hi0 lo4 hi4 : Goldilocks}
    (hex : (1, tagB2Out, [h, l, lo0, hi0, lo4, hi4]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    l.toNat < 4 ∧ h.toNat + 25 < 2 ^ (m - 4) ∧
    selBFin (traceToNat W (macroIdx (h.toNat + 25) l.toNat)) = 1 ∧
    lo0.toNat < 2 ^ 32 ∧ hi0.toNat < 2 ^ 32 ∧ lo4.toNat < 2 ^ 32 ∧ hi4.toNat < 2 ^ 32 ∧
    digest64LaneLimbs (b2TableOfTrace W h.toNat) l.toNat = (lo0, hi0, lo4, hi4) := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hHMaxLt : 2 ^ (m - 4) + 25 < Goldilocks.order := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    unfold Goldilocks.order; omega
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, htag, hvals, g, hgBF, hmemG⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagB2Out (by decide)
      [h, l, lo0, hi0, lo4, hi4] rfl (1 : Goldilocks) h1_ne0
      (fun it => ∃ g : Fin (2 ^ (m - 2)), selBFin (W g) = 1 ∧ it ∈ rowItems g)
      (Or.inl (by rw [h1_nat, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
          rcases T.hB2OutOnly g it hm htag with h1' | h0' | hBF
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h0')
          · exact Or.inr (Or.inr ⟨g, hBF, hm⟩)
        · exact absurd htag (T.hNoPubInt it h2).2.2.1)
  have hitems := (T.hBFRes g hgBF).1
  rw [hitems] at hmemG
  have hBF_out : it = (-(W g 0 17), tagB2Out,
      [Goldilocks.ofNat (g.val / 4) - Goldilocks.ofNat 25, Goldilocks.ofNat (g.val % 4),
       lo32 (b2FinHOutLo (W g)), hi32 (b2FinHOutLo (W g)),
       lo32 (b2FinHOutHi (W g)), hi32 (b2FinHOutHi (W g))]) := by
    unfold b2FinBusItems at hmemG
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g, laneOfBits_bitsOfNat g] at hmemG
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
  rw [hBF_out] at hvals
  dsimp only at hvals
  rcases List.cons.inj hvals with ⟨eh, hvals⟩
  rcases List.cons.inj hvals with ⟨el, hvals⟩
  rcases List.cons.inj hvals with ⟨elo0, hvals⟩
  rcases List.cons.inj hvals with ⟨ehi0, hvals⟩
  rcases List.cons.inj hvals with ⟨elo4, hvals⟩
  rcases List.cons.inj hvals with ⟨ehi4, _⟩
  -- Since `selBFin (W g) = 1`, `b2HCarry_sound` proves `25 ≤ g.val / 4`!
  have hgH : g.val / 4 < 2 ^ (m - 4) := by have := g.isLt; omega
  have hgL : g.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hgBFNat : selBFin (traceToNat W (macroIdx (g.val / 4) (g.val % 4))) = 1 := by
    have hidx : macroIdx (g.val / 4) (g.val % 4) = g.val := by unfold macroIdx; omega
    rw [hidx]; simpa [traceToNat, g.isLt] using hgBF
  have hge25 : 25 ≤ g.val / 4 := (T.b2HCarry_sound (g.val / 4) hgH ⟨g.val % 4, hgL⟩).2 hgBFNat |>.1
  have hhEq : h = Goldilocks.ofNat (g.val / 4 - 25) := by
    rw [← eh]
    apply toZMod_injective
    rw [Goldilocks.toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
    have : g.val / 4 = (g.val / 4 - 25) + 25 := by omega
    conv_lhs => rw [this]
    push_cast; ring
  have hhNat : h.toNat = g.val / 4 - 25 := by
    rw [hhEq, gl_ofNat_toNat_eq_of_lt (by omega)]
  have hlNat : l.toNat = g.val % 4 := by
    rw [← el, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  -- Extract `< 256` bounds on `b2FinHOutLo` and `b2FinHOutHi` from `b2FinBusItems` `TAG_XOR`!
  have hOutLoLt : ∀ j : Fin 8, (b2FinHOutLo (W g) j).toNat < 256 := fun j => by
    have hmemX : (1, tagXor, [b2FinHInLo (W g) j, b2FinT0 (W g) j, b2FinHOutLo (W g) j]) ∈ rowItems g := by
      rw [hitems]; unfold b2FinBusItems
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
    exact (T.hXorSound (traceRow_mem_flatMap g hmemX)).2.2.1
  have hOutHiLt : ∀ j : Fin 8, (b2FinHOutHi (W g) j).toNat < 256 := fun j => by
    have hmemX : (1, tagXor, [b2FinHInHi (W g) j, b2FinT1 (W g) j, b2FinHOutHi (W g) j]) ∈ rowItems g := by
      rw [hitems]; unfold b2FinBusItems
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    exact (T.hXorSound (traceRow_mem_flatMap g hmemX)).2.2.1
  have hlo0Eq : lo0 = Goldilocks.ofNat (lo32Nat (fun j => (b2FinHOutLo (W g) j).toNat)) := by
    rw [← elo0]; apply toZMod_injective
    rw [toZMod_lo32 _ (fun j => (b2FinHOutLo (W g) j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]),
        toZMod_ofNat]
  have hhi0Eq : hi0 = Goldilocks.ofNat (hi32Nat (fun j => (b2FinHOutLo (W g) j).toNat)) := by
    rw [← ehi0]; apply toZMod_injective
    rw [toZMod_hi32 _ (fun j => (b2FinHOutLo (W g) j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]),
        toZMod_ofNat]
  have hlo4Eq : lo4 = Goldilocks.ofNat (lo32Nat (fun j => (b2FinHOutHi (W g) j).toNat)) := by
    rw [← elo4]; apply toZMod_injective
    rw [toZMod_lo32 _ (fun j => (b2FinHOutHi (W g) j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]),
        toZMod_ofNat]
  have hhi4Eq : hi4 = Goldilocks.ofNat (hi32Nat (fun j => (b2FinHOutHi (W g) j).toNat)) := by
    rw [← ehi4]; apply toZMod_injective
    rw [toZMod_hi32 _ (fun j => (b2FinHOutHi (W g) j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]),
        toZMod_ofNat]
  have hlt32 : ∀ n : ℕ, n < 2 ^ 32 → (Goldilocks.ofNat n).toNat < 2 ^ 32 := fun n hn => by
    rw [gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; exact hn
  have huLo := u64OfBytes_toNat (fun j => (b2FinHOutLo (W g) j).toNat) hOutLoLt
  have huHi := u64OfBytes_toNat (fun j => (b2FinHOutHi (W g) j).toNat) hOutHiLt
  have hmodLo : (u64OfBytes (fun j => (b2FinHOutLo (W g) j).toNat)).toNat % 2 ^ 32 =
      lo32Nat (fun j => (b2FinHOutLo (W g) j).toNat) := by
    rw [huLo]; have := lo32Nat_lt _ hOutLoLt; unfold wordNat lo32Nat hi32Nat at *; omega
  have hdivLo : (u64OfBytes (fun j => (b2FinHOutLo (W g) j).toNat)).toNat / 2 ^ 32 =
      hi32Nat (fun j => (b2FinHOutLo (W g) j).toNat) := by
    rw [huLo]; have := lo32Nat_lt _ hOutLoLt; unfold wordNat lo32Nat hi32Nat at *; omega
  have hmodHi : (u64OfBytes (fun j => (b2FinHOutHi (W g) j).toNat)).toNat % 2 ^ 32 =
      lo32Nat (fun j => (b2FinHOutHi (W g) j).toNat) := by
    rw [huHi]; have := lo32Nat_lt _ hOutHiLt; unfold wordNat lo32Nat hi32Nat at *; omega
  have hdivHi : (u64OfBytes (fun j => (b2FinHOutHi (W g) j).toNat)).toNat / 2 ^ 32 =
      hi32Nat (fun j => (b2FinHOutHi (W g) j).toNat) := by
    rw [huHi]; have := lo32Nat_lt _ hOutHiLt; unfold wordNat lo32Nat hi32Nat at *; omega
  have hidxEq : macroIdx (h.toNat + 25) l.toNat = g.val := by unfold macroIdx; omega
  have hmodP : h.toNat % Goldilocks.order = h.toNat := Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, by omega, by rw [hidxEq]; simpa [traceToNat, g.isLt] using hgBF,
    hlo0Eq ▸ hlt32 _ (lo32Nat_lt _ hOutLoLt), hhi0Eq ▸ hlt32 _ (hi32Nat_lt _ hOutLoLt),
    hlo4Eq ▸ hlt32 _ (lo32Nat_lt _ hOutHiLt), hhi4Eq ▸ hlt32 _ (hi32Nat_lt _ hOutHiLt), ?_⟩
  have hlaneLimbs : ∀ (d : Digest64) (k : ℕ),
      (k = 0 → digest64LaneLimbs d k =
        (Goldilocks.ofNat (d.w0.toNat % 2 ^ 32), Goldilocks.ofNat (d.w0.toNat / 2 ^ 32),
         Goldilocks.ofNat (d.w4.toNat % 2 ^ 32), Goldilocks.ofNat (d.w4.toNat / 2 ^ 32))) ∧
      (k = 1 → digest64LaneLimbs d k =
        (Goldilocks.ofNat (d.w1.toNat % 2 ^ 32), Goldilocks.ofNat (d.w1.toNat / 2 ^ 32),
         Goldilocks.ofNat (d.w5.toNat % 2 ^ 32), Goldilocks.ofNat (d.w5.toNat / 2 ^ 32))) ∧
      (k = 2 → digest64LaneLimbs d k =
        (Goldilocks.ofNat (d.w2.toNat % 2 ^ 32), Goldilocks.ofNat (d.w2.toNat / 2 ^ 32),
         Goldilocks.ofNat (d.w6.toNat % 2 ^ 32), Goldilocks.ofNat (d.w6.toNat / 2 ^ 32))) ∧
      (k = 3 → digest64LaneLimbs d k =
        (Goldilocks.ofNat (d.w3.toNat % 2 ^ 32), Goldilocks.ofNat (d.w3.toNat / 2 ^ 32),
         Goldilocks.ofNat (d.w7.toNat % 2 ^ 32), Goldilocks.ofNat (d.w7.toNat / 2 ^ 32))) := fun d k =>
    ⟨fun hk => by subst hk; rfl, fun hk => by subst hk; rfl, fun hk => by subst hk; rfl, fun hk => by subst hk; rfl⟩
  have hlCases : l.toNat = 0 ∨ l.toNat = 1 ∨ l.toNat = 2 ∨ l.toNat = 3 := by omega
  rcases hlCases with hl0 | hl1 | hl2 | hl3
  · rw [(hlaneLimbs _ _).1 hl0]
    have hlt0 : macroIdx (h.toNat + 25) 0 < 2 ^ (m - 2) := by have := g.isLt; unfold macroIdx at *; omega
    have hg0 : (⟨macroIdx (h.toNat + 25) 0, hlt0⟩ : Fin (2 ^ (m - 2))) = g := Fin.ext (by dsimp only; unfold macroIdx at *; omega)
    dsimp only [b2TableOfTrace]; simp only [hmodP, hlt0, ↓reduceDIte, hg0, hmodLo, hdivLo, hmodHi, hdivHi, hlo0Eq, hhi0Eq, hlo4Eq, hhi4Eq]
  · rw [(hlaneLimbs _ _).2.1 hl1]
    have hlt1 : macroIdx (h.toNat + 25) 1 < 2 ^ (m - 2) := by have := g.isLt; unfold macroIdx at *; omega
    have hg1 : (⟨macroIdx (h.toNat + 25) 1, hlt1⟩ : Fin (2 ^ (m - 2))) = g := Fin.ext (by dsimp only; unfold macroIdx at *; omega)
    dsimp only [b2TableOfTrace]; simp only [hmodP, hlt1, ↓reduceDIte, hg1, hmodLo, hdivLo, hmodHi, hdivHi, hlo0Eq, hhi0Eq, hlo4Eq, hhi4Eq]
  · rw [(hlaneLimbs _ _).2.2.1 hl2]
    have hlt2 : macroIdx (h.toNat + 25) 2 < 2 ^ (m - 2) := by have := g.isLt; unfold macroIdx at *; omega
    have hg2 : (⟨macroIdx (h.toNat + 25) 2, hlt2⟩ : Fin (2 ^ (m - 2))) = g := Fin.ext (by dsimp only; unfold macroIdx at *; omega)
    dsimp only [b2TableOfTrace]; simp only [hmodP, hlt2, ↓reduceDIte, hg2, hmodLo, hdivLo, hmodHi, hdivHi, hlo0Eq, hhi0Eq, hlo4Eq, hhi4Eq]
  · rw [(hlaneLimbs _ _).2.2.2 hl3]
    have hlt3 : macroIdx (h.toNat + 25) 3 < 2 ^ (m - 2) := by have := g.isLt; unfold macroIdx at *; omega
    have hg3 : (⟨macroIdx (h.toNat + 25) 3, hlt3⟩ : Fin (2 ^ (m - 2))) = g := Fin.ext (by dsimp only; unfold macroIdx at *; omega)
    dsimp only [b2TableOfTrace]; simp only [hmodP, hlt3, ↓reduceDIte, hg3, hmodLo, hdivLo, hmodHi, hdivHi, hlo0Eq, hhi0Eq, hlo4Eq, hhi4Eq]

/-! ## 4. `TAG_MSG_PAIR` Physical Uniqueness & `TAG_U64_PACK` (`k = 4, c = 1`) Theorem -/

private theorem gl_mul8_add_inj {h1 h2 : Goldilocks} {s1 s2 p1 p2 : ℕ}
    (hs1 : s1 < 2 ^ 23) (hs2 : s2 < 2 ^ 23)
    (hk1 : ∃ k1 : ℕ, k1 ≤ 24 ∧ h1 + Goldilocks.ofNat k1 = Goldilocks.ofNat s1)
    (hk2 : ∃ k2 : ℕ, k2 ≤ 24 ∧ h2 + Goldilocks.ofNat k2 = Goldilocks.ofNat s2)
    (hp1 : p1 < 8) (hp2 : p2 < 8)
    (heq : Goldilocks.ofNat 8 * h1 + Goldilocks.ofNat p1 = Goldilocks.ofNat 8 * h2 + Goldilocks.ofNat p2) :
    h1 = h2 ∧ p1 = p2 := by
  obtain ⟨k1, hk1le, hh1⟩ := hk1
  obtain ⟨k2, hk2le, hh2⟩ := hk2
  let z1 : ℤ := (s1 : ℤ) - (k1 : ℤ)
  let z2 : ℤ := (s2 : ℤ) - (k2 : ℤ)
  have hz1 : h1.toZMod = (z1 : GoldilocksField) := by
    have hz := congrArg Goldilocks.toZMod hh1
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
    simp only [z1, Int.cast_sub, Int.cast_natCast]; linear_combination hz
  have hz2 : h2.toZMod = (z2 : GoldilocksField) := by
    have hz := congrArg Goldilocks.toZMod hh2
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
    simp only [z2, Int.cast_sub, Int.cast_natCast]; linear_combination hz
  have hdiff0 : ((8 * (z1 - z2) + ((p1 : ℤ) - (p2 : ℤ)) : ℤ) : GoldilocksField) = 0 := by
    have hz := congrArg Goldilocks.toZMod heq
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
        toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, hz1, hz2] at hz
    push_cast; linear_combination hz
  have habs : (8 * (z1 - z2) + ((p1 : ℤ) - (p2 : ℤ))).natAbs < Goldilocks.order := by
    have hord : 8 * (2 ^ 23 + 24) + 8 < Goldilocks.order := by unfold Goldilocks.order; decide
    dsimp only [z1, z2]; omega
  have hdiv : (Goldilocks.order : ℤ) ∣ (8 * (z1 - z2) + ((p1 : ℤ) - (p2 : ℤ))) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ Goldilocks.order).mp hdiff0
  have hnat : Goldilocks.order ∣ (8 * (z1 - z2) + ((p1 : ℤ) - (p2 : ℤ))).natAbs :=
    Int.natCast_dvd.mp hdiv
  have h0 : 8 * (z1 - z2) + ((p1 : ℤ) - (p2 : ℤ)) = 0 :=
    Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hnat habs)
  have hpEq : p1 = p2 := by omega
  have hzEq : z1 = z2 := by omega
  exact ⟨toZMod_injective (by rw [hz1, hz2, hzEq]), hpEq⟩

/-- Every `isSM g q` row emits `-1` on `TAG_MSG_PAIR` for all 24 `(dr, step, L)` slots in its
3-round quarter `3*q .. 3*q + 2`, pinning EVERY such `(hStep, L)` to a physical `s_G` row with
exact `(gXLo, gXHi, gYLo, gYHi)` equality! -/
theorem SharedBlake2bTrace.sM_pins_sG {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {g : Fin (2 ^ (m - 2))} {q : Fin 4} (hsm : T.isSM g q)
    (dr : Fin 3) (step : Fin 2) (L : Fin 4) :
    let r := 3 * q.val + dr.val
    let k := 2 * r + 1 + step.val
    let idxX := blake2bSigma r (8 * step.val + 2 * L.val)
    let idxY := blake2bSigma r (8 * step.val + 2 * L.val + 1)
    ∃ (hStep : ℕ) (hhLt : hStep < 2 ^ (m - 4)),
      W g 2 0 + Goldilocks.ofNat k = Goldilocks.ofNat hStep ∧
      let gG : Fin (2 ^ (m - 2)) := ⟨macroIdx hStep L.val, by
        unfold macroIdx
        have := T.hm_ge
        have : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
        omega⟩
      selG (W gG) = 1 ∧
      gXLo (W gG) = W g 0 ⟨idxX.val, by omega⟩ ∧
      gXHi (W gG) = W g 1 ⟨idxX.val, by omega⟩ ∧
      gYLo (W gG) = W g 0 ⟨idxY.val, by omega⟩ ∧
      gYHi (W gG) = W g 1 ⟨idxY.val, by omega⟩ := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
  have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  let r := 3 * q.val + dr.val
  let k := 2 * r + 1 + step.val
  let idxX := blake2bSigma r (8 * step.val + 2 * L.val)
  let idxY := blake2bSigma r (8 * step.val + 2 * L.val + 1)
  have hmem : (-1, tagMsgPair, [W g 2 0 + Goldilocks.ofNat k, Goldilocks.ofNat L.val,
      W g 0 ⟨idxX.val, by omega⟩, W g 1 ⟨idxX.val, by omega⟩,
      W g 0 ⟨idxY.val, by omega⟩, W g 1 ⟨idxY.val, by omega⟩]) ∈ rowItems g := by
    rw [T.hSMItems g q hsm]; unfold msgScheduleBusItems
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨4 * dr.val + 2 * step.val + L.val / 2, by omega⟩,
      List.mem_finRange _, ?_⟩)
    have hdiv4 : (4 * dr.val + 2 * step.val + L.val / 2) / 4 = dr.val := by omega
    have hrem : (4 * dr.val + 2 * step.val + L.val / 2) % 4 = 2 * step.val + L.val / 2 := by omega
    have hst : (2 * step.val + L.val / 2) / 2 = step.val := by omega
    have hpi : (2 * step.val + L.val / 2) % 2 = L.val / 2 := by omega
    simp only [hdiv4, hrem, hst, hpi, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hpar : L.val % 2 = 0
    · left; have h2 : 2 * (L.val / 2) = L.val := by omega
      simp only [h2, r, k, idxX, idxY]
    · right; have h2 : 2 * (L.val / 2) + 1 = L.val := by omega
      simp only [h2, r, k, idxX, idxY]
  obtain ⟨it, _, htag, hvals, gG, hgG, hmemG⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagMsgPair (by decide)
      [W g 2 0 + Goldilocks.ofNat k, Goldilocks.ofNat L.val,
       W g 0 ⟨idxX.val, by omega⟩, W g 1 ⟨idxX.val, by omega⟩,
       W g 0 ⟨idxY.val, by omega⟩, W g 1 ⟨idxY.val, by omega⟩] rfl
      (-1 : Goldilocks) hm1_ne0
      (fun it => ∃ gG : Fin (2 ^ (m - 2)), selG (W gG) = 1 ∧ it ∈ rowItems gG)
      (Or.inr (by rw [hm1_neg, h1_nat, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ (traceRow_mem_flatMap g hmem), rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          rcases T.hMsgPairOnly g' it hm htag with hG | ⟨q', hsm'⟩
          · exact Or.inr (Or.inr ⟨g', hG, hm⟩)
          · rw [T.hSMItems g' q' hsm'] at hm; unfold msgScheduleBusItems at hm
            simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · dsimp only at htag; exact absurd htag (by decide)
            · dsimp only at htag; exact absurd htag (by decide)
        · exact absurd htag (T.hNoPubInt it h2).2.2.2.1)
  rw [(T.hGRes gG hgG).1] at hmemG
  have hgIt : it = (1, tagMsgPair, [Goldilocks.ofNat (gG.val / 4), Goldilocks.ofNat (gG.val % 4),
      gXLo (W gG), gXHi (W gG), gYLo (W gG), gYHi (W gG)]) := by
    unfold gCallBusItems at hmemG
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) gG, laneOfBits_bitsOfNat gG] at hmemG
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
    all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | rfl
  rw [hgIt] at hvals
  dsimp only at hvals
  rcases List.cons.inj hvals with ⟨eh, hvals⟩
  rcases List.cons.inj hvals with ⟨el, hvals⟩
  rcases List.cons.inj hvals with ⟨exl, hvals⟩
  rcases List.cons.inj hvals with ⟨exh, hvals⟩
  rcases List.cons.inj hvals with ⟨eyl, hvals⟩
  rcases List.cons.inj hvals with ⟨eyh, _⟩
  have hGL : gG.val % 4 = L.val :=
    gl_ofNat_inj_of_lt (by have := Nat.mod_lt gG.val (by decide : 0 < 4); unfold Goldilocks.order; omega)
      (by unfold Goldilocks.order; omega) el
  have hGH : gG.val / 4 < 2 ^ (m - 4) := by have := gG.isLt; omega
  have hgGEq : gG = ⟨macroIdx (gG.val / 4) L.val, by unfold macroIdx; omega⟩ := by
    ext; dsimp [macroIdx]; omega
  rw [hgGEq] at hgG exl exh eyl eyh
  exact ⟨gG.val / 4, hGH, eh.symm, hgG, exl, exh, eyl, eyh⟩

/-- **Physical Uniqueness of `s_M_q` Rows:**
For every quarter `q : Fin 4` and every `hInit : Goldilocks`, AT MOST ONE row `g` satisfies
`isSM g q ∧ W g 2 0 = hInit`! -/
theorem SharedBlake2bTrace.sM_unique {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {g1 g2 : Fin (2 ^ (m - 2))} {q : Fin 4}
    (h1 : T.isSM g1 q) (h2 : T.isSM g2 q) (hh : W g1 2 0 = W g2 2 0) :
    g1 = g2 := by
  by_contra hne
  -- Both `g1` and `g2` emit `-1` on `TAG_MSG_PAIR` at `(W g1 2 0 + (6*q + 1), 0, ...)`!
  -- By `sM_pins_sG` at `(dr=0, step=0, L=0)`, BOTH match the SAME physical `s_G(hStep, 0)` row!
  obtain ⟨hS1, hhS1, heq1, hgG1, exl1, exh1, eyl1, eyh1⟩ := T.sM_pins_sG h1 0 0 0
  obtain ⟨hS2, hhS2, heq2, _, exl2, exh2, eyl2, eyh2⟩ := T.sM_pins_sG h2 0 0 0
  have hHMaxLt : 2 ^ (m - 4) < Goldilocks.order := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    unfold Goldilocks.order; omega
  have hhSEq : hS1 = hS2 := gl_ofNat_inj_of_lt (by omega) (by omega) (heq1.symm.trans (by rw [hh]; exact heq2))
  subst hhSEq
  -- Now look at the exact `ℤ` net flow of `TAG_MSG_PAIR` at `(hS1, 0, gXLo, gXHi, gYLo, gYHi)`!
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  let gG : Fin (2 ^ (m - 2)) := ⟨macroIdx hS1 0, by unfold macroIdx; omega⟩
  let vals : List Goldilocks := [Goldilocks.ofNat hS1, Goldilocks.ofNat 0,
    gXLo (W gG), gXHi (W gG), gYLo (W gG), gYHi (W gG)]
  have hnet0 := glBus_netFlowInt_eq_zero T.hwt T.hbal T.bus_length_lt tagMsgPair (by decide) vals rfl
    (fun it hit htag _ => by
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g', _, hm⟩
        rcases T.hMsgPairOnly g' it hm htag with hG | ⟨q', hsm'⟩
        · rw [(T.hGRes g' hG).1] at hm; unfold gCallBusItems at hm
          simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
          all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inl rfl)
        · rw [T.hSMItems g' q' hsm'] at hm; unfold msgScheduleBusItems at hm
          simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
          all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inr (Or.inr rfl)
      · exact absurd htag (T.hNoPubInt it hpub).2.2.2.1)
  -- Split `glNetFlowInt` across the rows of `List.finRange (2^(m-2))` (plus `0` from `pubItems`)!
  let rowFlow (g : Fin (2 ^ (m - 2))) : ℤ := glNetFlowInt (rowItems g) tagMsgPair vals
  have hsumFlow : ((List.finRange (2 ^ (m - 2))).map rowFlow).sum = 0 := by
    have hsplit : ∀ l1 l2 : List GlBusItem,
        glNetFlowInt (l1 ++ l2) tagMsgPair vals = glNetFlowInt l1 tagMsgPair vals + glNetFlowInt l2 tagMsgPair vals := by
      intro l1 l2; simp [glNetFlowInt, List.filter_append, List.map_append, List.sum_append]
    have hflat : ∀ l : List (Fin (2 ^ (m - 2))),
        glNetFlowInt (l.flatMap rowItems) tagMsgPair vals = (l.map rowFlow).sum := by
      intro l; induction l with
      | nil => simp [glNetFlowInt]
      | cons x tl ih => rw [List.flatMap_cons, hsplit, ih, List.map_cons, List.sum_cons]
    have hpub0 : glNetFlowInt pubItems tagMsgPair vals = 0 := by
      unfold glNetFlowInt
      have : pubItems.filter (fun it => decide (it.2.1 = tagMsgPair ∧ it.2.2 = vals)) = [] :=
        List.filter_eq_nil_iff.mpr fun it hit => by
          simp [(T.hNoPubInt it hit).2.2.2.1]
      rw [this]; rfl
    rw [hsplit, hflat, hpub0, add_zero] at hnet0
    exact hnet0
  -- Every row `g ≠ gG` has `rowFlow g ≤ 0`; `rowFlow gG ≤ 1`; AND `rowFlow g1 ≤ -1`, `rowFlow g2 ≤ -1`!
  have hrowBound : ∀ g : Fin (2 ^ (m - 2)),
      rowFlow g ≤ (if g = gG then 1 else 0) ∧
      (g = g1 → rowFlow g ≤ -1) ∧
      (g = g2 → rowFlow g ≤ -1) := by
    intro g
    have hfilt_le : ∀ (l : List GlBusItem) (k : ℤ),
        (∀ it ∈ l, it.2.1 = tagMsgPair → it.2.2 = vals → glSignInt it.1 ≤ 0) →
        glNetFlowInt l tagMsgPair vals ≤ 0 := by
      intro l _ hle
      unfold glNetFlowInt
      have haux : ∀ xs : List GlBusItem, (∀ it ∈ xs, glSignInt it.1 ≤ 0) →
          (xs.map fun it => glSignInt it.1).sum ≤ 0 := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hall; simp only [List.map_cons, List.sum_cons]
          have := hall a List.mem_cons_self
          have := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
          omega
      exact haux _ fun it hit => by
        rcases List.mem_filter.mp hit with ⟨hm, hd⟩
        obtain ⟨ht, hv⟩ := of_decide_eq_true hd
        exact hle it hm ht hv
    have hsmFlowNeg : ∀ (g' : Fin (2 ^ (m - 2))), T.isSM g' q → W g' 2 0 = W g1 2 0 →
        gXLo (W gG) = W g' 0 ⟨(blake2bSigma (3 * q.val) 0).val, by omega⟩ →
        gXHi (W gG) = W g' 1 ⟨(blake2bSigma (3 * q.val) 0).val, by omega⟩ →
        gYLo (W gG) = W g' 0 ⟨(blake2bSigma (3 * q.val) 1).val, by omega⟩ →
        gYHi (W gG) = W g' 1 ⟨(blake2bSigma (3 * q.val) 1).val, by omega⟩ →
        rowFlow g' ≤ -1 := fun g' hsm' hh' hxl hxh hyl hyh => by
      dsimp only [rowFlow]
      rw [T.hSMItems g' q hsm']
      unfold glNetFlowInt
      have hmem0 : (-1, tagMsgPair, vals) ∈ msgScheduleBusItems q (W g') := by
        unfold msgScheduleBusItems
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩)
        simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero,
          List.mem_cons, List.not_mem_nil, or_false]
        left
        dsimp only [vals]
        have heq1' : W g1 2 0 + Goldilocks.ofNat (2 * (3 * q.val) + 1) = Goldilocks.ofNat hS1 := by
          simpa using heq1
        rw [hh', heq1', hxl, hxh, hyl, hyh]
      have hfltMem : (-1, tagMsgPair, vals) ∈
          (msgScheduleBusItems q (W g')).filter (fun it => decide (it.2.1 = tagMsgPair ∧ it.2.2 = vals)) :=
        List.mem_filter.mpr ⟨hmem0, decide_eq_true ⟨rfl, rfl⟩⟩
      have hallNeg : ∀ it ∈ (msgScheduleBusItems q (W g')).filter (fun it => decide (it.2.1 = tagMsgPair ∧ it.2.2 = vals)),
          glSignInt it.1 ≤ 0 := fun it hit => by
        rcases List.mem_filter.mp hit with ⟨hm, hd⟩
        obtain ⟨ht, _⟩ := of_decide_eq_true hd
        unfold msgScheduleBusItems at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
        · change glSignInt (-1 : Goldilocks) ≤ 0; decide
        · change glSignInt (-1 : Goldilocks) ≤ 0; decide
        · dsimp only at ht; exact absurd ht (by decide)
        · dsimp only at ht; exact absurd ht (by decide)
      have hsum_le : ∀ (xs : List GlBusItem) (a : GlBusItem),
          a ∈ xs → (∀ x ∈ xs, glSignInt x.1 ≤ 0) → (xs.map fun it => glSignInt it.1).sum ≤ glSignInt a.1 := by
        intro xs a ha hall
        have hperm := List.perm_cons_erase ha
        rw [hperm.map _ |>.sum_eq, List.map_cons, List.sum_cons]
        have hrest : ((xs.erase a).map fun it => glSignInt it.1).sum ≤ 0 := by
          have haux : ∀ l : List GlBusItem, (∀ x ∈ l, glSignInt x.1 ≤ 0) → (l.map fun it => glSignInt it.1).sum ≤ 0 := by
            intro l; induction l with
            | nil => intro _; simp
            | cons y tl ih =>
              intro hl; simp only [List.map_cons, List.sum_cons]
              have := hl y List.mem_cons_self; have := ih fun z hz => hl z (List.mem_cons_of_mem y hz); omega
          exact haux _ fun x hx => hall x (List.mem_of_mem_erase hx)
        omega
      have hle := hsum_le _ (-1, tagMsgPair, vals) hfltMem hallNeg
      have hsgn : glSignInt (-1 : Goldilocks) = -1 := by decide
      rw [hsgn] at hle; exact hle
    refine ⟨?_, fun hg1 => by rw [hg1]; exact hsmFlowNeg g1 h1 rfl exl1 exh1 eyl1 eyh1,
                fun hg2 => by rw [hg2]; exact hsmFlowNeg g2 h2 hh.symm exl2 exh2 eyl2 eyh2⟩
    by_cases hgg : g = gG
    · subst hgg
      simp only [↓reduceIte]
      dsimp only [rowFlow]
      rw [(T.hGRes gG hgG1).1]; unfold glNetFlowInt gCallBusItems
      -- `gCallBusItems` has ONLY ONE item with `tagMsgPair`!
      have hfilt : (gCallBusItems (xHiOfBool (bitsOfNat (m - 2) gG.val)) (W gG) (traceShiftIn W gG)).filter
          (fun it => decide (it.2.1 = tagMsgPair ∧ it.2.2 = vals)) =
          [(1, tagMsgPair, vals)] := by
        unfold gCallBusItems
        rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) gG, laneOfBits_bitsOfNat gG]
        have hdiv : gG.val / 4 = hS1 := by dsimp [gG, macroIdx]; omega
        have hmod : gG.val % 4 = 0 := by dsimp [gG, macroIdx]; omega
        rw [hdiv, hmod]
        simp only [List.filter_append, List.filter_cons, List.filter_nil]
        have hnil : ∀ f : Fin 8 → GlBusItem, (∀ j, (f j).2.1 ≠ tagMsgPair) →
            ((List.finRange 8).map f).filter (fun it => decide (it.2.1 = tagMsgPair ∧ it.2.2 = vals)) = [] := by
          intro f hf; exact List.filter_eq_nil_iff.mpr fun it hit => by
            rcases List.mem_map.mp hit with ⟨j, _, rfl⟩; simp [hf j]
        have hne1 : tagXor ≠ tagMsgPair := by decide
        have hne2 : tagCarry4 ≠ tagMsgPair := by decide
        rw [hnil _ (fun _ => hne1), hnil _ (fun _ => hne1), hnil _ (fun _ => hne1), hnil _ (fun _ => hne1)]
        simp [hne2, vals]
      unfold gCallBusItems at hfilt
      rw [hfilt]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change glSignInt (1 : Goldilocks) ≤ 1; decide
    · simp only [hgg, ↓reduceIte]
      refine hfilt_le (rowItems g) 0 fun it hm htag hval => ?_
      rcases T.hMsgPairOnly g it hm htag with hG | ⟨q', hsm'⟩
      · exfalso
        rw [(T.hGRes g hG).1] at hm; unfold gCallBusItems at hm
        rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g, laneOfBits_bitsOfNat g] at hm
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        dsimp only [vals] at hval
        rcases List.cons.inj hval with ⟨eh, hval⟩
        rcases List.cons.inj hval with ⟨el, _⟩
        have hgH : g.val / 4 < 2 ^ (m - 4) := by have := g.isLt; omega
        have hH : g.val / 4 = hS1 := gl_ofNat_inj_of_lt (by omega) (by omega) eh
        have hL : g.val % 4 = 0 := gl_ofNat_inj_of_lt (by have := Nat.mod_lt g.val (by decide : 0 < 4); unfold Goldilocks.order; omega)
          (by unfold Goldilocks.order; decide) el
        exact hgg (Fin.ext (by dsimp [gG, macroIdx]; omega))
      · rw [T.hSMItems g q' hsm'] at hm; unfold msgScheduleBusItems at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
        · change glSignInt (-1 : Goldilocks) ≤ 0; decide
        · change glSignInt (-1 : Goldilocks) ≤ 0; decide
        · dsimp only at htag; exact absurd htag (by decide)
        · dsimp only at htag; exact absurd htag (by decide)
  -- Sum over `List.finRange (2^(m-2))`: `gG` contributes `≤ 1`, `g1` & `g2` (distinct, both `≠ gG`) each contribute `≤ -1`, all others `≤ 0` → total `≤ -1`, contradicting `= 0`!
  have h1notG : g1 ≠ gG := fun h => by
    rw [h] at h1
    have hmemU : (1, tagU64Pack, [Goldilocks.ofNat 8 * W gG 2 0 + Goldilocks.ofNat 0,
        W gG 0 0, W gG 1 0, W gG 0 1, W gG 1 1]) ∈ rowItems gG := by
      rw [T.hSMItems gG q h1]; unfold msgScheduleBusItems
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, by simp⟩)
    rw [(T.hGRes gG hgG1).1] at hmemU
    exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by change tagU64Pack ∉ _; decide) hmemU rfl
  have h2notG : g2 ≠ gG := fun h => by
    rw [h] at h2
    have hmemU : (1, tagU64Pack, [Goldilocks.ofNat 8 * W gG 2 0 + Goldilocks.ofNat 0,
        W gG 0 0, W gG 1 0, W gG 0 1, W gG 1 1]) ∈ rowItems gG := by
      rw [T.hSMItems gG q h2]; unfold msgScheduleBusItems
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, by simp⟩)
    rw [(T.hGRes gG hgG1).1] at hmemU
    exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by change tagU64Pack ∉ _; decide) hmemU rfl
  have hsumLe : ((List.finRange (2 ^ (m - 2))).map rowFlow).sum ≤ -1 := by
    have hle : ∀ l : List (Fin (2 ^ (m - 2))),
        l.Nodup → gG ∈ l → g1 ∈ l → g2 ∈ l → (l.map rowFlow).sum ≤ -1 := by
      intro l hnd hgM h1M h2M
      have hp1 := List.perm_cons_erase hgM
      have h1M' : g1 ∈ l.erase gG := (List.mem_erase_of_ne h1notG).mpr h1M
      have hp2 := List.perm_cons_erase h1M'
      have h2M' : g2 ∈ (l.erase gG).erase g1 := (List.mem_erase_of_ne (Ne.symm hne)).mpr ((List.mem_erase_of_ne h2notG).mpr h2M)
      have hp3 := List.perm_cons_erase h2M'
      have hperm : l.Perm (gG :: g1 :: g2 :: ((l.erase gG).erase g1).erase g2) :=
        hp1.trans (List.Perm.cons gG (hp2.trans (List.Perm.cons g1 hp3)))
      rw [hperm.map rowFlow |>.sum_eq, List.map_cons, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, List.sum_cons]
      have hnd3 : (((l.erase gG).erase g1).erase g2).Nodup := ((hnd.erase gG).erase g1).erase g2
      have hrest : ((((l.erase gG).erase g1).erase g2).map rowFlow).sum ≤ 0 := by
        have haux : ∀ xs : List (Fin (2 ^ (m - 2))), (∀ x ∈ xs, x ≠ gG) → (xs.map rowFlow).sum ≤ 0 := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons x tl ih =>
            intro hxs; simp only [List.map_cons, List.sum_cons]
            have hx := (hrowBound x).1; simp only [hxs x List.mem_cons_self, ↓reduceIte] at hx
            have := ih fun y hy => hxs y (List.mem_cons_of_mem x hy); omega
        exact haux _ fun x hx => by
          have hmem' : x ∈ l.erase gG := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hnd) hmem'
      have hbG := (hrowBound gG).1; simp only [↓reduceIte] at hbG
      have hb1 := (hrowBound g1).2.1 rfl
      have hb2 := (hrowBound g2).2.2 rfl
      omega
    exact hle (List.finRange _) (List.nodup_finRange _) (List.mem_finRange _) (List.mem_finRange _) (List.mem_finRange _)
  omega

/-- Helper: `isSM g q` always pins `W g 2 0` within `24` of some `hStep < 2^23`. -/
private theorem SharedBlake2bTrace.sM_hInit_near {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {g : Fin (2 ^ (m - 2))} {q : Fin 4} (hsm : T.isSM g q) :
    ∃ (s : ℕ) (k : ℕ), s < 2 ^ 23 ∧ k ≤ 24 ∧ W g 2 0 + Goldilocks.ofNat k = Goldilocks.ofNat s := by
  obtain ⟨hS, hhS, heq, _, _, _, _, _⟩ := T.sM_pins_sG hsm 0 0 0
  have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
  exact ⟨hS, 2 * (3 * q.val + 0) + 1 + 0, lt_of_lt_of_le hhS hpow, by omega, heq⟩

private theorem flatMap_pair_nodup {α : Type} (f : ℕ → α)
    (hf : ∀ i j, i < 8 → j < 8 → f i = f j → i = j) :
    ((List.finRange 4).flatMap fun k => [f (2 * k.val), f (2 * k.val + 1)]).Nodup := by
  have hmap : ((List.finRange 4).flatMap fun k => [f (2 * k.val), f (2 * k.val + 1)]) =
      (List.finRange 8).map fun p : Fin 8 => f p.val := by
    have h4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    have h8 : List.finRange 8 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
        ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
    rw [h4, h8]; rfl
  rw [hmap]
  exact (List.nodup_finRange 8).map fun a b hab => Fin.ext (hf a.val b.val a.isLt b.isLt hab)

private theorem msgScheduleBusItems_pack_filter_le_one (q : Fin 4) (w : MacroRow Goldilocks)
    (vals : List Goldilocks) :
    ((msgScheduleBusItems q w).filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)).length ≤ 1 := by
  unfold msgScheduleBusItems
  dsimp only
  rw [List.filter_append]
  have hmsg0 : ∀ l : List GlBusItem, (∀ it ∈ l, it.2.1 ≠ tagU64Pack) →
      (l.filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)) = [] := fun l hl =>
    List.filter_eq_nil_iff.mpr fun it hit => by simp [hl it hit]
  rw [hmsg0 _ (fun it hit => by
    rcases List.mem_flatMap.mp hit with ⟨_, _, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> (change tagMsgPair ≠ tagU64Pack; decide)), List.nil_append]
  have hfilt1 : ∀ (xs : List GlBusItem) (P : GlBusItem → Bool),
      (xs.map fun it => it.2.2.head?).Nodup →
      (∀ a b, a ∈ xs → b ∈ xs → P a = true → P b = true → a.2.2.head? = b.2.2.head?) →
      (xs.filter P).length ≤ 1 := by
    intro xs P hnd hinj
    by_contra hgt
    have hge2 : 2 ≤ (xs.filter P).length := by omega
    match hfl : xs.filter P with
    | [] => rw [hfl] at hge2; simp at hge2
    | [_] => rw [hfl] at hge2; simp at hge2
    | a :: b :: rest =>
      have hsub : (a :: b :: rest).Sublist xs := hfl ▸ List.filter_sublist
      have hndH : ((a :: b :: rest).map fun it => it.2.2.head?).Nodup := hnd.sublist (hsub.map _)
      have haM : a ∈ xs := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).1
      have haP : P a = true := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).2
      have hbM : b ∈ xs := (List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem a List.mem_cons_self)).1
      have hbP : P b = true := (List.mem_filter.mp (hfl ▸ List.mem_cons_of_mem a List.mem_cons_self)).2
      have heq := hinj a b haM hbM haP hbP
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hndH
      exact hndH.1 (Or.inl heq)
  refine hfilt1 _ _ ?_ (fun a b _ _ haP hbP => by
    have h1 := (of_decide_eq_true haP).2.1
    have h2 := (of_decide_eq_true hbP).2.1
    exact congrArg List.head? (h1.trans h2.symm))
  have hcomp : ∀ (xs : List (Fin 4)) (g : Fin 4 → List GlBusItem) (f : ℕ → Option Goldilocks),
      (∀ k, (g k).map (fun it => it.2.2.head?) = [f (2 * k.val), f (2 * k.val + 1)]) →
      (xs.flatMap g).map (fun it => it.2.2.head?) = xs.flatMap fun k => [f (2 * k.val), f (2 * k.val + 1)] := by
    intro xs g f hg
    induction xs with
    | nil => rfl
    | cons a tl ih => rw [List.flatMap_cons, List.map_append, hg a, ih, List.flatMap_cons]
  rw [hcomp (List.finRange 4) _ (fun n => some (Goldilocks.ofNat 8 * w 2 0 + Goldilocks.ofNat n)) (fun _ => rfl)]
  refine flatMap_pair_nodup (fun n => some (Goldilocks.ofNat 8 * w 2 0 + Goldilocks.ofNat n)) fun i j hi hj heq => ?_
  have heq1 := Option.some.inj heq
  have hpeq : Goldilocks.ofNat i = Goldilocks.ofNat j := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod heq1
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add] at hz
    linear_combination hz
  exact gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) hpeq

/-- **Exact `TAG_U64_PACK` (`k = 4, c = 1`) Balance Theorem:**
At ANY bucket `(tagU64Pack, [pid, w0Lo, w0Hi, w1Lo, w1Hi])`:
1. If ANY `-4` client OR ANY `+1` `isSM` row emits `[pid, w0Lo, w0Hi, w1Lo, w1Hi]`, then:
   - ALL FOUR `s_M_0, s_M_1, s_M_2, s_M_3` exist at a UNIQUE `(hInit, p)` (`p < 8`, `8 * hInit + p = pid`),
   - ALL FOUR `s_M_q` have exact word limbs `(w0Lo, w0Hi, w1Lo, w1Hi)` at pair `p`,
   - ALL FOUR word limbs are `< 2^32`, AND
   - **`packTableOfTrace W (fun g => T.isSM g 0) pid.toNat = (u64OfHalves w0Lo.toNat w0Hi.toNat, u64OfHalves w1Lo.toNat w1Hi.toNat)`**! -/
theorem SharedBlake2bTrace.u64Pack_exact {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {pid w0Lo w0Hi w1Lo w1Hi : Goldilocks}
    (hex : (-(Goldilocks.ofNat 4), tagU64Pack, [pid, w0Lo, w0Hi, w1Lo, w1Hi]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems ∨
      (1, tagU64Pack, [pid, w0Lo, w0Hi, w1Lo, w1Hi]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    ∃ (hInit : Goldilocks) (p : Fin 8),
      Goldilocks.ofNat 8 * hInit + Goldilocks.ofNat p.val = pid ∧
      w0Lo.toNat < 2 ^ 32 ∧ w0Hi.toNat < 2 ^ 32 ∧ w1Lo.toNat < 2 ^ 32 ∧ w1Hi.toNat < 2 ^ 32 ∧
      (∀ q : Fin 4, ∃ g : Fin (2 ^ (m - 2)), T.isSM g q ∧ W g 2 0 = hInit ∧
        W g 0 ⟨2 * p.val, by omega⟩ = w0Lo ∧ W g 1 ⟨2 * p.val, by omega⟩ = w0Hi ∧
        W g 0 ⟨2 * p.val + 1, by omega⟩ = w1Lo ∧ W g 1 ⟨2 * p.val + 1, by omega⟩ = w1Hi) ∧
      packTableOfTrace W (fun g => T.isSM g 0) pid.toNat =
        (u64OfHalves w0Lo.toNat w0Hi.toNat, u64OfHalves w1Lo.toNat w1Hi.toNat) := by
  let traceBus := (List.finRange (2 ^ (m - 2))).flatMap rowItems
  let bus := traceBus ++ pubItems
  let vals : List Goldilocks := [pid, w0Lo, w0Hi, w1Lo, w1Hi]
  have hsum0 := glBus_sum_zero_at T.hwt T.hbal tagU64Pack (by decide) vals rfl
  let filt := bus.filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals)
  -- Classify every item in `filt` as `+1` (from `isSM`) or `-4` (client, certifying `< 2^32`) or `0`!
  let posIts := filt.filter fun it => decide (it.1 = 1)
  let neg4Its := filt.filter fun it => decide (it.1 = -(Goldilocks.ofNat 4))
  have h1_ne_m4 : (1 : Goldilocks) ≠ -(Goldilocks.ofNat 4) := by decide
  have h0_ne_1 : (0 : Goldilocks) ≠ 1 := by decide
  have h0_ne_m4 : (0 : Goldilocks) ≠ -(Goldilocks.ofNat 4) := by decide
  have hfilt_kind : ∀ it ∈ filt,
      it.1 = 1 ∨ it.1 = 0 ∨
      (it.1 = -(Goldilocks.ofNat 4) ∧
        w0Lo.toNat < 2 ^ 32 ∧ w0Hi.toNat < 2 ^ 32 ∧ w1Lo.toNat < 2 ^ 32 ∧ w1Hi.toNat < 2 ^ 32) := by
    intro it hit
    rcases List.mem_filter.mp hit with ⟨hm, hd⟩
    obtain ⟨htag, hval⟩ := of_decide_eq_true hd
    rcases List.mem_append.mp hm with htr | hpub
    · rcases List.mem_flatMap.mp htr with ⟨g, _, hmg⟩
      rcases T.hU64PackOnly g it hmg htag with ⟨q, hsm⟩ | h0 | ⟨hm4, pid', a0, a1, b0, b1, hv', hlt⟩
      · rw [T.hSMItems g q hsm] at hmg; unfold msgScheduleBusItems at hmg
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmg
        rcases hmg with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
        · dsimp only at htag; exact absurd htag (by decide)
        · dsimp only at htag; exact absurd htag (by decide)
        · exact Or.inl rfl
        · exact Or.inl rfl
      · exact Or.inr (Or.inl h0)
      · rw [hval] at hv'
        rcases List.cons.inj hv' with ⟨_, hv'⟩
        rcases List.cons.inj hv' with ⟨e0, hv'⟩
        rcases List.cons.inj hv' with ⟨e1, hv'⟩
        rcases List.cons.inj hv' with ⟨e2, hv'⟩
        rcases List.cons.inj hv' with ⟨e3, _⟩
        rw [← e0, ← e1, ← e2, ← e3] at hlt
        exact Or.inr (Or.inr ⟨hm4, hlt⟩)
    · exact absurd htag (T.hNoPubInt it hpub).2.2.2.2
  have hsum_eq : (filt.map fun it => it.1.toZMod).sum =
      ((posIts.length : ℤ) - 4 * (neg4Its.length : ℤ) : GoldilocksField) := by
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.1 = 1 ∨ it.1 = 0 ∨ it.1 = -(Goldilocks.ofNat 4)) →
        (l.map fun it => it.1.toZMod).sum =
          (((l.filter fun it => decide (it.1 = 1)).length : ℤ) -
            4 * ((l.filter fun it => decide (it.1 = -(Goldilocks.ofNat 4))).length : ℤ) : GoldilocksField) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl
        have htl := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
        rcases hl a List.mem_cons_self with h1 | h0 | hm4
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, h1, decide_true,
            decide_eq_false h1_ne_m4, ↓reduceIte, List.length_cons, Goldilocks.toZMod_one, htl]
          push_cast; ring
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, h0,
            decide_eq_false h0_ne_1, decide_eq_false h0_ne_m4, Bool.false_eq_true, ↓reduceIte,
            Goldilocks.toZMod_zero, zero_add, htl]
        · have hm4Z : (-(Goldilocks.ofNat 4)).toZMod = (-4 : GoldilocksField) := by
            rw [Goldilocks.toZMod_neg, toZMod_ofNat]; norm_num
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hm4,
            decide_eq_false (Ne.symm h1_ne_m4), decide_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, hm4Z, htl]
          push_cast; ring
    exact haux filt fun it hit => by
      rcases hfilt_kind it hit with h1 | h0 | ⟨hm4, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr hm4)
  rw [hsum_eq] at hsum0
  -- Exact integer balance: `posIts.length = 4 * neg4Its.length`!
  have hposLe : posIts.length ≤ bus.length := le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  have hnegLe : neg4Its.length ≤ bus.length := le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  have h4bus : 4 * bus.length < Goldilocks.order := T.four_mul_bus_length_lt
  have habs : ((posIts.length : ℤ) - 4 * (neg4Its.length : ℤ)).natAbs < Goldilocks.order := by
    omega
  have hsum0' : (((posIts.length : ℤ) - 4 * (neg4Its.length : ℤ) : ℤ) : GoldilocksField) = 0 := by
    push_cast; exact hsum0
  have hdiv : (Goldilocks.order : ℤ) ∣ ((posIts.length : ℤ) - 4 * (neg4Its.length : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ Goldilocks.order).mp hsum0'
  have hint0 : (posIts.length : ℤ) - 4 * (neg4Its.length : ℤ) = 0 :=
    Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdiv) habs)
  have hposEq4Neg : posIts.length = 4 * neg4Its.length := by omega
  -- Non-empty (`hex`) implies BOTH `posIts.length ≥ 1` AND `neg4Its.length ≥ 1`!
  have hbothPos : 1 ≤ posIts.length ∧ 1 ≤ neg4Its.length := by
    rcases hex with hm4 | h1
    · have hne : 1 ≤ neg4Its.length := List.length_pos_iff_exists_mem.mpr
        ⟨_, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_append_left _ hm4, decide_eq_true ⟨rfl, rfl⟩⟩, decide_eq_true rfl⟩⟩
      omega
    · have hne : 1 ≤ posIts.length := List.length_pos_iff_exists_mem.mpr
        ⟨_, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_append_left _ h1, decide_eq_true ⟨rfl, rfl⟩⟩, decide_eq_true rfl⟩⟩
      omega
  -- Extract `< 2^32` bounds from any element of `neg4Its`!
  obtain ⟨itNeg, hitNeg⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < neg4Its.length)
  have hLt32 : w0Lo.toNat < 2 ^ 32 ∧ w0Hi.toNat < 2 ^ 32 ∧ w1Lo.toNat < 2 ^ 32 ∧ w1Hi.toNat < 2 ^ 32 := by
    rcases List.mem_filter.mp hitNeg with ⟨hf, h1eq⟩
    have hm4eq : itNeg.1 = -(Goldilocks.ofNat 4) := of_decide_eq_true h1eq
    rcases hfilt_kind itNeg hf with h1 | h0 | ⟨_, hlt⟩
    · exact absurd (h1.symm.trans hm4eq) h1_ne_m4
    · exact absurd (h0.symm.trans hm4eq) h0_ne_m4
    · exact hlt
  -- Count `+1` items per quarter `q : Fin 4`!
  -- First pick ONE `+1` emitter `(g0, q0, p0)` from `posIts` to define the UNIQUE `(hInit, p)`!
  have hPosEmitter : ∀ (g : Fin (2 ^ (m - 2))),
      ((rowItems g).filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)).length ≤ 1 ∧
      (∀ it ∈ rowItems g, it.2.1 = tagU64Pack → it.2.2 = vals → it.1 = 1 →
        ∃ (q : Fin 4) (p : Fin 8), T.isSM g q ∧
          Goldilocks.ofNat 8 * W g 2 0 + Goldilocks.ofNat p.val = pid ∧
          W g 0 ⟨2 * p.val, by omega⟩ = w0Lo ∧ W g 1 ⟨2 * p.val, by omega⟩ = w0Hi ∧
          W g 0 ⟨2 * p.val + 1, by omega⟩ = w1Lo ∧ W g 1 ⟨2 * p.val + 1, by omega⟩ = w1Hi) := by
    intro g
    have hspec : ∀ it ∈ rowItems g, it.2.1 = tagU64Pack → it.2.2 = vals → it.1 = 1 →
        ∃ (q : Fin 4) (p : Fin 8), T.isSM g q ∧
          Goldilocks.ofNat 8 * W g 2 0 + Goldilocks.ofNat p.val = pid ∧
          W g 0 ⟨2 * p.val, by omega⟩ = w0Lo ∧ W g 1 ⟨2 * p.val, by omega⟩ = w0Hi ∧
          W g 0 ⟨2 * p.val + 1, by omega⟩ = w1Lo ∧ W g 1 ⟨2 * p.val + 1, by omega⟩ = w1Hi := by
      intro it hmg htag hval h1
      rcases T.hU64PackOnly g it hmg htag with ⟨q, hsm⟩ | h0 | ⟨hm4, _⟩
      · rw [T.hSMItems g q hsm] at hmg; unfold msgScheduleBusItems at hmg
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmg
        rcases hmg with ⟨_, _, rfl | rfl⟩ | ⟨k, _, rfl | rfl⟩
        · dsimp only at htag; exact absurd htag (by decide)
        · dsimp only at htag; exact absurd htag (by decide)
        · dsimp only [vals] at hval
          rcases List.cons.inj hval with ⟨e0, hval⟩; rcases List.cons.inj hval with ⟨e1, hval⟩
          rcases List.cons.inj hval with ⟨e2, hval⟩; rcases List.cons.inj hval with ⟨e3, hval⟩
          rcases List.cons.inj hval with ⟨e4, _⟩
          exact ⟨q, ⟨2 * k.val, by omega⟩, hsm, e0, e1, e2, e3, e4⟩
        · dsimp only [vals] at hval
          rcases List.cons.inj hval with ⟨e0, hval⟩; rcases List.cons.inj hval with ⟨e1, hval⟩
          rcases List.cons.inj hval with ⟨e2, hval⟩; rcases List.cons.inj hval with ⟨e3, hval⟩
          rcases List.cons.inj hval with ⟨e4, _⟩
          exact ⟨q, ⟨2 * k.val + 1, by omega⟩, hsm, e0, e1, e2, e3, e4⟩
      · exact absurd (h0.symm.trans h1) h0_ne_1
      · exact absurd (hm4.symm.trans h1) (Ne.symm h1_ne_m4)
    refine ⟨?_, hspec⟩
    by_cases hsmEx : ∃ q : Fin 4, T.isSM g q
    · obtain ⟨q, hsm⟩ := hsmEx
      rw [T.hSMItems g q hsm]
      exact msgScheduleBusItems_pack_filter_le_one q (W g) vals
    · have hnil : (rowItems g).filter (fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)) = [] :=
        List.filter_eq_nil_iff.mpr fun it hm => by
          simp only [decide_eq_true_eq]
          rintro ⟨htag, hv, h1⟩
          obtain ⟨q, _, hsm, _⟩ := hspec it hm htag hv h1
          exact hsmEx ⟨q, hsm⟩
      rw [hnil]; exact Nat.zero_le 1
  -- Pick one witness `(g0, q0, p0)` from `posIts`!
  obtain ⟨itPos, hitPos⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < posIts.length)
  rcases List.mem_filter.mp hitPos with ⟨hfP, h1P⟩
  rcases List.mem_filter.mp hfP with ⟨hmemP, hdvP⟩
  obtain ⟨htagP, hvalP⟩ := of_decide_eq_true hdvP
  have h1eqP : itPos.1 = 1 := of_decide_eq_true h1P
  rcases List.mem_append.mp hmemP with htrP | hpubP
  · rcases List.mem_flatMap.mp htrP with ⟨g0, _, hmg0⟩
    obtain ⟨q0, p0, hsm0, hpid0, _, _, _, _⟩ := (hPosEmitter g0).2 itPos hmg0 htagP hvalP h1eqP
    set hInit := W g0 2 0
    -- Every `+1` item in `posIts` MUST come from some `g` with `isSM g q` and the SAME `(hInit, p0)`!
    -- Therefore total `posIts.length` = sum over `q : Fin 4` of (# matching `g` with `isSM g q`) ≤ 4!
    have hallSame : ∀ (g : Fin (2 ^ (m - 2))) (q : Fin 4) (p : Fin 8),
        T.isSM g q → Goldilocks.ofNat 8 * W g 2 0 + Goldilocks.ofNat p.val = pid →
        W g 2 0 = hInit ∧ p = p0 := fun g q p hsm hpid => by
      obtain ⟨s1, k1, hs1, hk1, heq1⟩ := T.sM_hInit_near hsm
      obtain ⟨s0, k0, hs0, hk0, heq0⟩ := T.sM_hInit_near hsm0
      have ⟨hh, hp⟩ := gl_mul8_add_inj hs1 hs0 ⟨k1, hk1, heq1⟩ ⟨k0, hk0, heq0⟩ p.isLt p0.isLt (hpid.trans hpid0.symm)
      exact ⟨hh, Fin.ext hp⟩
    -- Express `posIts.length` as sum over `g` of `cnt g` (where `cnt g ≤ 1` and `cnt g = 1 → ∃ q, isSM g q ∧ W g 2 0 = hInit`)
    let cnt (g : Fin (2 ^ (m - 2))) : ℕ :=
      ((rowItems g).filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)).length
    have hposEqSum : posIts.length = ((List.finRange (2 ^ (m - 2))).map cnt).sum := by
      have hf2 : posIts = bus.filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1) := by
        dsimp only [posIts, filt]
        rw [List.filter_filter]
        refine List.filter_congr fun it _ => ?_
        by_cases h1 : it.2.1 = tagU64Pack ∧ it.2.2 = vals <;> by_cases h2 : it.1 = 1 <;> simp [h1, h2]
      rw [hf2]
      have hpub0 : pubItems.filter (fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)) = [] :=
        List.filter_eq_nil_iff.mpr fun it hit => by simp [(T.hNoPubInt it hit).2.2.2.2]
      have hflat : ∀ l : List (Fin (2 ^ (m - 2))),
          ((l.flatMap rowItems).filter fun it => decide (it.2.1 = tagU64Pack ∧ it.2.2 = vals ∧ it.1 = 1)).length =
          (l.map cnt).sum := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih => rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
      dsimp only [bus, traceBus]
      rw [List.filter_append, List.length_append, hpub0, List.length_nil, add_zero, hflat]
    -- Each `q : Fin 4` has AT MOST ONE `g` with `cnt g > 0` (by `sM_unique`!), so total `posIts.length ≤ 4`!
    -- Even better: for each `q : Fin 4`, define `hasQ q : Prop := ∃ g, T.isSM g q ∧ W g 2 0 = hInit ∧ ...`
    -- Since `posIts.length = 4 * neg4Its.length ≥ 4`, EVERY `q : Fin 4` MUST have a matching `g`!
    have hactive : ∀ g : Fin (2 ^ (m - 2)), 0 < cnt g →
        ∃ q : Fin 4, T.isSM g q ∧ W g 2 0 = hInit ∧
          W g 0 ⟨2 * p0.val, by omega⟩ = w0Lo ∧ W g 1 ⟨2 * p0.val, by omega⟩ = w0Hi ∧
          W g 0 ⟨2 * p0.val + 1, by omega⟩ = w1Lo ∧ W g 1 ⟨2 * p0.val + 1, by omega⟩ = w1Hi := by
      intro g hpos
      obtain ⟨it, hit⟩ := List.length_pos_iff_exists_mem.mp hpos
      rcases List.mem_filter.mp hit with ⟨hm, hd⟩
      obtain ⟨ht, hv, h1⟩ := of_decide_eq_true hd
      obtain ⟨q, p, hsm, hpid, e0, e1, e2, e3⟩ := (hPosEmitter g).2 it hm ht hv h1
      obtain ⟨hh, rfl⟩ := hallSame g q p hsm hpid
      exact ⟨q, hsm, hh, e0, e1, e2, e3⟩
    have hAllQ : ∀ q : Fin 4, ∃ g : Fin (2 ^ (m - 2)), T.isSM g q ∧ W g 2 0 = hInit ∧
        W g 0 ⟨2 * p0.val, by omega⟩ = w0Lo ∧ W g 1 ⟨2 * p0.val, by omega⟩ = w0Hi ∧
        W g 0 ⟨2 * p0.val + 1, by omega⟩ = w1Lo ∧ W g 1 ⟨2 * p0.val + 1, by omega⟩ = w1Hi := by
      intro qTarget
      by_contra hnoQ
      -- Every `g` with `cnt g > 0` maps injectively to `Fin 4 \ {qTarget}` (size 3!), so `posIts.length ≤ 3`!
      have hle3 : ((List.finRange (2 ^ (m - 2))).map cnt).sum ≤ 3 := by
        let act := (List.finRange (2 ^ (m - 2))).filter fun g => decide (0 < cnt g)
        have hsumAct : ((List.finRange (2 ^ (m - 2))).map cnt).sum ≤ act.length := by
          have haux : ∀ l : List (Fin (2 ^ (m - 2))),
              (∀ g ∈ l, cnt g ≤ 1) → (l.map cnt).sum ≤ (l.filter fun g => decide (0 < cnt g)).length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons x tl ih =>
              intro hl
              have hx := hl x List.mem_cons_self
              have htl := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              by_cases h0 : 0 < cnt x
              · simp only [h0, decide_true, ↓reduceIte, List.length_cons]; omega
              · have : cnt x = 0 := by omega
                simp only [this, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]; exact htl
          exact haux _ fun g _ => (hPosEmitter g).1
        -- Define `qOf g : Fin 4` for `g ∈ act` via `Classical.choose`!
        classical
        let qOf (g : Fin (2 ^ (m - 2))) : Fin 4 :=
          if h : 0 < cnt g then Classical.choose (hactive g h) else qTarget
        have hqInj : ∀ g1 g2 : Fin (2 ^ (m - 2)), g1 ∈ act → g2 ∈ act → qOf g1 = qOf g2 → g1 = g2 := by
          intro g1 g2 h1 h2 heq
          have hp1 : 0 < cnt g1 := of_decide_eq_true (List.mem_filter.mp h1).2
          have hp2 : 0 < cnt g2 := of_decide_eq_true (List.mem_filter.mp h2).2
          have hs1 := Classical.choose_spec (hactive g1 hp1)
          have hs2 := Classical.choose_spec (hactive g2 hp2)
          have hqeq : Classical.choose (hactive g1 hp1) = Classical.choose (hactive g2 hp2) := by
            simpa [qOf, hp1, hp2] using heq
          rw [← hqeq] at hs2
          exact T.sM_unique hs1.1 hs2.1 (hs1.2.1.trans hs2.2.1.symm)
        have hqNe : ∀ g ∈ act, qOf g ≠ qTarget := by
          intro g hg heq
          have hp : 0 < cnt g := of_decide_eq_true (List.mem_filter.mp hg).2
          have hs := Classical.choose_spec (hactive g hp)
          have hq : Classical.choose (hactive g hp) = qTarget := by simpa [qOf, hp] using heq
          rw [hq] at hs
          exact hnoQ ⟨g, hs⟩
        have hndAct : act.Nodup := (List.nodup_finRange _).filter _
        have hndMap : (act.map qOf).Nodup :=
          hndAct.map_on fun a ha b hb hab => hqInj a b ha hb hab
        have hsub : act.map qOf ⊆ (List.finRange 4).erase qTarget := by
          intro q hq
          rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
          exact (List.mem_erase_of_ne (hqNe g hg)).mpr (List.mem_finRange _)
        have hcard : (act.map qOf).length ≤ ((List.finRange 4).erase qTarget).length :=
          (hndMap.subperm hsub).length_le
        have her : ((List.finRange 4).erase qTarget).length = 3 := by
          rw [List.length_erase_of_mem (List.mem_finRange qTarget)]; simp
        rw [List.length_map, her] at hcard
        omega
      omega
    -- Finally prove `packTableOfTrace W (fun g => T.isSM g 0) pid.toNat = (u64OfHalves ..., u64OfHalves ...)`!
    obtain ⟨gM0, hsmM0, hhM0, e0, e1, e2, e3⟩ := hAllQ 0
    have hexPack : ∃ (g : Fin (2 ^ (m - 2))) (p : Fin 8),
        T.isSM g 0 ∧ Goldilocks.ofNat 8 * W g 2 0 + Goldilocks.ofNat p.val = Goldilocks.ofNat pid.toNat :=
      ⟨gM0, p0, hsmM0, by rw [hhM0, gl_toNat_ofNat_self]; exact hpid0⟩
    refine ⟨hInit, p0, hpid0, hLt32.1, hLt32.2.1, hLt32.2.2.1, hLt32.2.2.2, hAllQ, ?_⟩
    classical
    unfold packTableOfTrace
    simp only [hexPack, ↓reduceDIte]
    have hCspec := Classical.choose_spec (Classical.choose_spec hexPack)
    have hCeq : Goldilocks.ofNat 8 * W (Classical.choose hexPack) 2 0 +
        Goldilocks.ofNat (Classical.choose (Classical.choose_spec hexPack)).val = pid :=
      hCspec.2.trans (gl_toNat_ofNat_self pid)
    obtain ⟨hhC, hpC⟩ := hallSame _ 0 _ hCspec.1 hCeq
    have hgEq : Classical.choose hexPack = gM0 := T.sM_unique hCspec.1 hsmM0 (hhC.trans hhM0.symm)
    have hPairEq : ∀ (g' : Fin (2 ^ (m - 2))) (p' : Fin 8),
        g' = gM0 → p' = p0 →
        (u64OfHalves (W g' 0 ⟨2 * p'.val, by omega⟩).toNat (W g' 1 ⟨2 * p'.val, by omega⟩).toNat,
         u64OfHalves (W g' 0 ⟨2 * p'.val + 1, by omega⟩).toNat (W g' 1 ⟨2 * p'.val + 1, by omega⟩).toNat) =
        (u64OfHalves w0Lo.toNat w0Hi.toNat, u64OfHalves w1Lo.toNat w1Hi.toNat) := by
      rintro _ _ rfl rfl; rw [e0, e1, e2, e3]
    exact hPairEq _ _ hgEq hpC
  · exact absurd htagP (T.hNoPubInt itPos hpubP).2.2.2.2

/-- **Unbroken 26-Step Chain Message-Schedule Binding:**
For ANY unbroken 26-step chain at `hInit < 2^(m-4)`, ALL FOUR `s_M_0..3` rows exist at
`Goldilocks.ofNat hInit`, all 16 message words match `packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit`,
and every `s_G(hInit + k, L)` (`1 ≤ k ≤ 24`) receives its exact `sigmaBlock` message words! -/
theorem SharedBlake2bTrace.b2_chain_msg_words {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {hInit : ℕ} (hh : hInit + 25 < 2 ^ (m - 4))
    (hBI : selBInit (traceToNat W (macroIdx hInit 0)) = 1)
    (hG : ∀ (k : ℕ), 1 ≤ k → k ≤ 24 → ∀ L : Fin 4, selG (traceToNat W (macroIdx (hInit + k) L.val)) = 1) :
    let blk := packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit
    ∀ (r : Fin 12) (step : Fin 2) (L : Fin 4),
      let h := hInit + (2 * r.val + 1 + step.val)
      let pm := sigmaBlock r.val blk
      let xw := blockWord pm ⟨8 * step.val + 2 * L.val, by omega⟩
      let yw := blockWord pm ⟨8 * step.val + 2 * L.val + 1, by omega⟩
      gXLo (traceToNat W (macroIdx h L.val)) = Goldilocks.ofNat (u64Lo32 xw) ∧
      gXHi (traceToNat W (macroIdx h L.val)) = Goldilocks.ofNat (u64Hi32 xw) ∧
      gYLo (traceToNat W (macroIdx h L.val)) = Goldilocks.ofNat (u64Lo32 yw) ∧
      gYHi (traceToNat W (macroIdx h L.val)) = Goldilocks.ofNat (u64Hi32 yw) := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hHMaxLt : 2 ^ (m - 4) + 25 < Goldilocks.order := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    unfold Goldilocks.order; omega
  have h1_ne0 : (1 : Goldilocks) ≠ 0 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  -- Step 1: `s_G(hInit + 1, 0)` emits `+1` on `TAG_MSG_PAIR`, which MUST be matched by some `isSM gStar qStar`!
  have hltG1 : macroIdx (hInit + 1) 0 < 2 ^ (m - 2) := by unfold macroIdx; omega
  let g1 : Fin (2 ^ (m - 2)) := ⟨macroIdx (hInit + 1) 0, hltG1⟩
  have hg1SG : selG (W g1) = 1 := by simpa [g1, traceToNat, hltG1] using hG 1 (by decide) (by decide) 0
  have hmemMP : (1, tagMsgPair, [Goldilocks.ofNat (hInit + 1), Goldilocks.ofNat 0,
      gXLo (W g1), gXHi (W g1), gYLo (W g1), gYHi (W g1)]) ∈ rowItems g1 := by
    rw [(T.hGRes g1 hg1SG).1]; unfold gCallBusItems
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g1, laneOfBits_bitsOfNat g1]
    have hd : g1.val / 4 = hInit + 1 := by dsimp [g1, macroIdx]; omega
    have hm' : g1.val % 4 = 0 := by dsimp [g1, macroIdx]; omega
    rw [hd, hm']
    exact List.mem_append_right _ (by simp)
  obtain ⟨it, _, htag, hvals, gS, qS, hsmS, hmemS⟩ :=
    glBus_exists_server_of_const_client T.hwt T.hbal tagMsgPair (by decide)
      [Goldilocks.ofNat (hInit + 1), Goldilocks.ofNat 0, gXLo (W g1), gXHi (W g1), gYLo (W g1), gYHi (W g1)] rfl
      (1 : Goldilocks) h1_ne0
      (fun it => ∃ (gS : Fin (2 ^ (m - 2))) (qS : Fin 4), T.isSM gS qS ∧ it ∈ rowItems gS)
      (Or.inl (by rw [h1_nat, one_mul]; exact T.bus_length_lt))
      ⟨_, List.mem_append_left _ (traceRow_mem_flatMap g1 hmemMP), rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
          rcases T.hMsgPairOnly g' it hm htag with hG' | ⟨q', hsm'⟩
          · rw [(T.hGRes g' hG').1] at hm; unfold gCallBusItems at hm
            simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl)
            all_goals first | (dsimp only at htag; exact absurd htag (by decide)) | exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨g', q', hsm', hm⟩)
        · exact absurd htag (T.hNoPubInt it h2).2.2.2.1)
  -- From `it ∈ msgScheduleBusItems qS (W gS)`, we get `W gS 2 0 + kS = hInit + 1` for some `1 ≤ kS ≤ 24`!
  have hkS_ex : ∃ kS : ℕ, 1 ≤ kS ∧ kS ≤ 24 ∧ W gS 2 0 + Goldilocks.ofNat kS = Goldilocks.ofNat (hInit + 1) := by
    rw [T.hSMItems gS qS hsmS] at hmemS; unfold msgScheduleBusItems at hmemS
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemS
    rcases hmemS with ⟨j, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
    · dsimp only at hvals; rcases List.cons.inj hvals with ⟨eh, _⟩
      exact ⟨2 * (3 * qS.val + j.val / 4) + 1 + j.val % 4 / 2, by omega, by omega, eh⟩
    · dsimp only at hvals; rcases List.cons.inj hvals with ⟨eh, _⟩
      exact ⟨2 * (3 * qS.val + j.val / 4) + 1 + j.val % 4 / 2, by omega, by omega, eh⟩
    · dsimp only at htag; exact absurd htag (by decide)
    · dsimp only at htag; exact absurd htag (by decide)
  obtain ⟨kS, hkS1, hkS24, hWgs⟩ := hkS_ex
  -- Step 2: `gS` emits `+1` on `TAG_U64_PACK` at `8 * W gS 2 0 + 0`, so by `u64Pack_exact`, ALL FOUR `s_M_0..3` exist at `W gS 2 0`!
  have hmemU0 : (1, tagU64Pack, [Goldilocks.ofNat 8 * W gS 2 0 + Goldilocks.ofNat 0,
      W gS 0 0, W gS 1 0, W gS 0 1, W gS 1 1]) ∈ rowItems gS := by
    rw [T.hSMItems gS qS hsmS]; unfold msgScheduleBusItems
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, by simp⟩)
  obtain ⟨hInitS, pS0, hpidS0, _, _, _, _, hAllQS, _⟩ :=
    T.u64Pack_exact (Or.inr (traceRow_mem_flatMap gS hmemU0))
  have hhInitSEq : hInitS = W gS 2 0 := by
    obtain ⟨gQ0, hsmQ0, hhQ0, _, _, _, _⟩ := hAllQS 0
    obtain ⟨s1, k1, hs1, hk1, heq1⟩ := T.sM_hInit_near hsmQ0
    obtain ⟨s2, k2, hs2, hk2, heq2⟩ := T.sM_hInit_near hsmS
    rw [hhQ0] at heq1
    exact (gl_mul8_add_inj hs1 hs2 ⟨k1, hk1, heq1⟩ ⟨k2, hk2, heq2⟩ pS0.isLt (by decide) hpidS0).1
  subst hhInitSEq
  -- Step 3: Prove `kS = 1`, hence `W gS 2 0 = Goldilocks.ofNat hInit`!
  -- Because if `kS ≥ 2`, then `q = 0, dr = 0, step = 0` (`k = 1`) would NOT work? Wait:
  -- For `kS ≥ 2`, `W gS 2 0 + kS = hInit + 1`, so `W gS 2 0 + (kS - 1) = hInit` with `1 ≤ kS - 1 ≤ 23`!
  -- That forces `s_G` at `(hInit, 0)`, contradicting `selBInit` at `(hInit, 0)`!!
  have hkS_eq1 : kS = 1 := by
    by_contra hne1
    have hkm1_1 : 1 ≤ kS - 1 := by omega
    have hkm1_24 : kS - 1 ≤ 24 := by omega
    let q' : Fin 4 := ⟨(kS - 2) / 6, by omega⟩
    let dr' : Fin 3 := ⟨((kS - 2) % 6) / 2, by omega⟩
    let st' : Fin 2 := ⟨(kS - 2) % 2, by omega⟩
    obtain ⟨gQ', hsmQ', hhQ', _, _, _, _⟩ := hAllQS q'
    obtain ⟨hSt', hhSt', heq', hSG', _, _, _, _⟩ := T.sM_pins_sG hsmQ' dr' st' 0
    have hkEq : 2 * (3 * q'.val + dr'.val) + 1 + st'.val = kS - 1 := by
      dsimp [q', dr', st']; omega
    rw [hhQ', hkEq] at heq'
    have hStEq : Goldilocks.ofNat hSt' = Goldilocks.ofNat hInit := by
      apply toZMod_injective
      have h1 := congrArg Goldilocks.toZMod heq'
      have h2 := congrArg Goldilocks.toZMod hWgs
      rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at h1 h2
      rw [toZMod_ofNat, toZMod_ofNat]
      have : (kS : GoldilocksField) = ((kS - 1 : ℕ) : GoldilocksField) + 1 := by
        have hkpos : kS = (kS - 1) + 1 := by omega
        conv_lhs => rw [hkpos]
        push_cast; ring
      rw [this, Nat.cast_add, Nat.cast_one] at h2
      linear_combination h2 - h1
    have hStNat : hSt' = hInit := gl_ofNat_inj_of_lt (by omega) (by omega) hStEq
    have hltI : macroIdx hInit 0 < 2 ^ (m - 2) := by unfold macroIdx; omega
    have hSG0 : selG (W ⟨macroIdx hInit 0, hltI⟩) = 1 := by
      simp only [Fin.val_zero] at hSG'
      have hidxEq : (⟨macroIdx hSt' 0, by unfold macroIdx; omega⟩ : Fin (2 ^ (m - 2))) = ⟨macroIdx hInit 0, hltI⟩ :=
        Fin.ext (by dsimp [macroIdx]; omega)
      rwa [hidxEq] at hSG'
    have hBI' : selBInit (W ⟨macroIdx hInit 0, hltI⟩) = 1 := by simpa [traceToNat, hltI] using hBI
    exact (T.hPart ⟨macroIdx hInit 0, hltI⟩).2.2.2.1 ⟨hSG0, hBI'⟩
  have hWgsEq : W gS 2 0 = Goldilocks.ofNat hInit := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hWgs
    rw [hkS_eq1, Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, Nat.cast_add] at hz
    rw [toZMod_ofNat]; linear_combination hz
  -- Step 4: Every pair `p : Fin 8` of `s_M_0(hInit)` equals `packTableOfTrace W (fun g => T.isSM g 0) (8 * hInit + p)`
  -- AND agrees across all four `q : Fin 4`!
  obtain ⟨gM0, hsmM0, hhM0, _, _, _, _⟩ := hAllQS 0
  rw [hWgsEq] at hhM0 hAllQS
  have hPairMatch : ∀ p : Fin 8,
      let pidNat := 8 * hInit + p.val
      (W gM0 0 ⟨2 * p.val, by omega⟩).toNat < 2 ^ 32 ∧
      (W gM0 1 ⟨2 * p.val, by omega⟩).toNat < 2 ^ 32 ∧
      (W gM0 0 ⟨2 * p.val + 1, by omega⟩).toNat < 2 ^ 32 ∧
      (W gM0 1 ⟨2 * p.val + 1, by omega⟩).toNat < 2 ^ 32 ∧
      (∀ q : Fin 4, ∃ g : Fin (2 ^ (m - 2)), T.isSM g q ∧ W g 2 0 = Goldilocks.ofNat hInit ∧
        W g 0 ⟨2 * p.val, by omega⟩ = W gM0 0 ⟨2 * p.val, by omega⟩ ∧
        W g 1 ⟨2 * p.val, by omega⟩ = W gM0 1 ⟨2 * p.val, by omega⟩ ∧
        W g 0 ⟨2 * p.val + 1, by omega⟩ = W gM0 0 ⟨2 * p.val + 1, by omega⟩ ∧
        W g 1 ⟨2 * p.val + 1, by omega⟩ = W gM0 1 ⟨2 * p.val + 1, by omega⟩) ∧
      packTableOfTrace W (fun g => T.isSM g 0) pidNat =
        (u64OfHalves (W gM0 0 ⟨2 * p.val, by omega⟩).toNat (W gM0 1 ⟨2 * p.val, by omega⟩).toNat,
         u64OfHalves (W gM0 0 ⟨2 * p.val + 1, by omega⟩).toNat (W gM0 1 ⟨2 * p.val + 1, by omega⟩).toNat) := by
    intro p
    have hmemP : (1, tagU64Pack, [Goldilocks.ofNat 8 * Goldilocks.ofNat hInit + Goldilocks.ofNat p.val,
        W gM0 0 ⟨2 * p.val, by omega⟩, W gM0 1 ⟨2 * p.val, by omega⟩,
        W gM0 0 ⟨2 * p.val + 1, by omega⟩, W gM0 1 ⟨2 * p.val + 1, by omega⟩]) ∈ rowItems gM0 := by
      rw [T.hSMItems gM0 0 hsmM0]; unfold msgScheduleBusItems
      rw [hhM0]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨p.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hpar : p.val % 2 = 0
      · left
        have h2 : 2 * (p.val / 2) = p.val := by omega
        simp only [h2]
      · right
        have h2 : 2 * (p.val / 2) + 1 = p.val := by omega
        simp only [h2]
    have hpidEq : Goldilocks.ofNat 8 * Goldilocks.ofNat hInit + Goldilocks.ofNat p.val =
        Goldilocks.ofNat (8 * hInit + p.val) := by
      apply toZMod_injective
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
      push_cast; ring
    have hpidLt : 8 * hInit + p.val < Goldilocks.order := by
      have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
      unfold Goldilocks.order; omega
    obtain ⟨hI', p', hpid', h0, h1, h2, h3, hAll', hPack'⟩ :=
      T.u64Pack_exact (Or.inr (traceRow_mem_flatMap gM0 hmemP))
    have hEqIP' : hI' = Goldilocks.ofNat hInit ∧ p' = p := by
      obtain ⟨gQ', hsmQ', hhQ', _, _, _, _⟩ := hAll' 0
      obtain ⟨s1, k1, hs1, hk1, heq1⟩ := T.sM_hInit_near hsmQ'
      obtain ⟨s2, k2, hs2, hk2, heq2⟩ := T.sM_hInit_near hsmM0
      rw [hhQ'] at heq1; rw [hhM0] at heq2
      have ⟨hhE, hpE⟩ := gl_mul8_add_inj hs1 hs2 ⟨k1, hk1, heq1⟩ ⟨k2, hk2, heq2⟩ p'.isLt p.isLt hpid'
      exact ⟨hhE, Fin.ext hpE⟩
    rcases hEqIP' with ⟨rfl, rfl⟩
    rw [hpidEq, gl_ofNat_toNat_eq_of_lt hpidLt] at hPack'
    exact ⟨h0, h1, h2, h3, hAll', hPack'⟩
  -- Step 5: Every `w : Fin 16` of `packTableBlock` equals `u64OfHalves (W gM0 0 w) (W gM0 1 w)`!
  have hWordMatch : ∀ (idx : Fin 16),
      let w := blockWord (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit) idx
      u64Lo32 w = (W gM0 0 ⟨idx.val, by omega⟩).toNat ∧
      u64Hi32 w = (W gM0 1 ⟨idx.val, by omega⟩).toNat ∧
      ∀ (q : Fin 4) (g : Fin (2 ^ (m - 2))), T.isSM g q → W g 2 0 = Goldilocks.ofNat hInit →
        W g 0 ⟨idx.val, by omega⟩ = W gM0 0 ⟨idx.val, by omega⟩ ∧
        W g 1 ⟨idx.val, by omega⟩ = W gM0 1 ⟨idx.val, by omega⟩ := by
    intro idx
    let p : Fin 8 := ⟨idx.val / 2, by omega⟩
    obtain ⟨h0, h1, h2, h3, hAllP, hPackP⟩ := hPairMatch p
    have hbw : blockWord (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit) idx =
        u64OfHalves (W gM0 0 ⟨idx.val, by omega⟩).toNat (W gM0 1 ⟨idx.val, by omega⟩).toNat := by
      have hp_eq : ∀ (k : Fin 8),
          packTableOfTrace W (fun g => T.isSM g 0) (8 * hInit + k.val) =
          (u64OfHalves (W gM0 0 ⟨2 * k.val, by omega⟩).toNat (W gM0 1 ⟨2 * k.val, by omega⟩).toNat,
           u64OfHalves (W gM0 0 ⟨2 * k.val + 1, by omega⟩).toNat (W gM0 1 ⟨2 * k.val + 1, by omega⟩).toNat) :=
        fun k => (hPairMatch k).2.2.2.2.2
      fin_cases idx <;>
        (dsimp only [blockWord, packTableBlock]
         first
          | (have h := hp_eq ⟨0, by decide⟩; rw [Nat.add_zero] at h; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨0, by decide⟩; rw [Nat.add_zero] at h; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨1, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨1, by decide⟩; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨2, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨2, by decide⟩; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨3, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨3, by decide⟩; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨4, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨4, by decide⟩; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨5, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨5, by decide⟩; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨6, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨6, by decide⟩; simpa using congrArg Prod.snd h)
          | (have h := hp_eq ⟨7, by decide⟩; simpa using congrArg Prod.fst h)
          | (have h := hp_eq ⟨7, by decide⟩; simpa using congrArg Prod.snd h))
    have hltPair : (W gM0 0 ⟨idx.val, by omega⟩).toNat < 2 ^ 32 ∧ (W gM0 1 ⟨idx.val, by omega⟩).toNat < 2 ^ 32 := by
      by_cases hpar : idx.val % 2 = 0
      · have h2e : 2 * p.val = idx.val := by dsimp [p]; omega
        simpa [h2e] using And.intro h0 h1
      · have h2e : 2 * p.val + 1 = idx.val := by dsimp [p]; omega
        simpa [h2e] using And.intro h2 h3
    obtain ⟨hlo, hhi⟩ := u64Lo32_u64OfHalves hltPair.1 hltPair.2
    refine ⟨hbw ▸ hlo, hbw ▸ hhi, fun q g hsm hhh => ?_⟩
    obtain ⟨g', hsm', hh', e0, e1, e2, e3⟩ := hAllP q
    have hgeq : g = g' := T.sM_unique hsm hsm' (hhh.trans hh'.symm)
    subst hgeq
    by_cases hpar : idx.val % 2 = 0
    · have h2e : 2 * p.val = idx.val := by dsimp [p]; omega
      simpa [h2e] using And.intro e0 e1
    · have h2e : 2 * p.val + 1 = idx.val := by dsimp [p]; omega
      simpa [h2e] using And.intro e2 e3
  -- Step 6: Conclude for every `(r, step, L)` via `sM_pins_sG` + `blake2bSigma_eq_sigmaIdx`!
  dsimp only
  intro r step L
  let q : Fin 4 := ⟨r.val / 3, by omega⟩
  let dr : Fin 3 := ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨gQ, hsmQ, hhQ, _, _, _, _⟩ := hAllQS q
  obtain ⟨hSt, hhSt, heq, _, exl, exh, eyl, eyh⟩ := T.sM_pins_sG hsmQ dr step L
  have hrEq : 3 * q.val + dr.val = r.val := by dsimp [q, dr]; omega
  rw [hhQ, hrEq] at heq
  have hStEq : hSt = hInit + (2 * r.val + 1 + step.val) := by
    apply gl_ofNat_inj_of_lt (by omega) (by omega)
    rw [← heq]; apply toZMod_injective
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add]
    push_cast; rfl
  subst hStEq
  have hltG : macroIdx (hInit + (2 * r.val + 1 + step.val)) L.val < 2 ^ (m - 2) := by
    unfold macroIdx; omega
  have htr : traceToNat W (macroIdx (hInit + (2 * r.val + 1 + step.val)) L.val) =
      W ⟨macroIdx (hInit + (2 * r.val + 1 + step.val)) L.val, hltG⟩ := by
    simp [traceToNat, hltG]
  rw [htr, exl, exh, eyl, eyh]
  set idxX : Fin 16 := blake2bSigma r.val (8 * step.val + 2 * L.val)
  set idxY : Fin 16 := blake2bSigma r.val (8 * step.val + 2 * L.val + 1)
  have hSigWord : ∀ (r' : Fin 12) (b : Blake2b.Block) (i : Fin 16),
      blockWord (sigmaBlock r'.val b) i = blockWord b (sigmaIdx r'.val i) := by
    intro r' b i; fin_cases r' <;> fin_cases i <;> rfl
  have hSigX : blockWord (sigmaBlock r.val (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit))
      ⟨8 * step.val + 2 * L.val, by omega⟩ =
      blockWord (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit) idxX := by
    have h1 := blake2bSigma_eq_sigmaIdx r ⟨8 * step.val + 2 * L.val, by omega⟩
    rw [hSigWord r, ← h1]
  have hSigY : blockWord (sigmaBlock r.val (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit))
      ⟨8 * step.val + 2 * L.val + 1, by omega⟩ =
      blockWord (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hInit) idxY := by
    have h1 := blake2bSigma_eq_sigmaIdx r ⟨8 * step.val + 2 * L.val + 1, by omega⟩
    rw [hSigWord r, ← h1]
  rw [hSigX, hSigY]
  have hWX := hWordMatch idxX
  have hWY := hWordMatch idxY
  have hQX := hWX.2.2 q gQ hsmQ hhQ
  have hQY := hWY.2.2 q gQ hsmQ hhQ
  simp only [hrEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQX.1, hWX.1, gl_toNat_ofNat_self]
  · rw [hQX.2, hWX.2.1, gl_toNat_ofNat_self]
  · rw [hQY.1, hWY.1, gl_toNat_ofNat_self]
  · rw [hQY.2, hWY.2.1, gl_toNat_ofNat_self]

/-! ## 5. `TAG_B2_IN` → `ValidBlake2bCompression` → RFC 7693 `Blake2b.compress` Refinement -/

/-- **Master RFC 7693 `BLAKE2b-512` Refinement Theorem from Balanced Bus (`shared_b2In_implies_compress`):**
Whenever ANY caller (`d_merkle`, `whirVerDMerkle`, `d_chain`) emits all 8 `-1` `TAG_B2_IN` items for
`(hCur, hIn : Digest64, tLo, isLast)` into a `SharedBlake2bTrace`, THEN:
1. `hCur.toNat + 25 < 2^(m-4)`, `tLo.toNat < 2^32`, `isLast ∈ {0, 1}`, AND
2. **`b2TableOfTrace W hCur.toNat = Blake2b.compress hIn (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hCur.toNat) tLo.toNat.toUInt64 0 (isLast == 1)`**!! -/
theorem SharedBlake2bTrace.b2In_implies_compress {m : ℕ} {W rowItems pubItems}
    (T : SharedBlake2bTrace m W rowItems pubItems)
    {hCur tLo f0 : Goldilocks} {hIn : Digest64}
    (hf0Bool : f0 = 0 ∨ f0 = 1)
    (hB2In : ∀ (l : Fin 4),
      let w0 := digestWord hIn ⟨l.val, by omega⟩
      let w4 := digestWord hIn ⟨4 + l.val, by omega⟩
      (-1, tagB2In, [hCur, Goldilocks.ofNat l.val, 0,
        Goldilocks.ofNat (w0.toNat % 2 ^ 32), Goldilocks.ofNat (w0.toNat / 2 ^ 32), tLo, f0]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems ∧
      (-1, tagB2In, [hCur, Goldilocks.ofNat l.val, 1,
        Goldilocks.ofNat (w4.toNat % 2 ^ 32), Goldilocks.ofNat (w4.toNat / 2 ^ 32), tLo, f0]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    hCur.toNat + 25 < 2 ^ (m - 4) ∧
    tLo.toNat < 2 ^ 32 ∧
    b2TableOfTrace W hCur.toNat =
      Blake2b.compress hIn
        (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hCur.toNat)
        tLo.toNat.toUInt64 0 (f0 == 1) := by
  have hm4 : 2 ^ (m - 2) = 4 * 2 ^ (m - 4) := by
    have := T.hm_ge; rw [show m - 2 = 2 + (m - 4) by omega, pow_add]; norm_num
  have hHMaxLt : 2 ^ (m - 4) + 25 < Goldilocks.order := by
    have hpow : 2 ^ (m - 4) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by have := T.hm_le; omega)
    unfold Goldilocks.order; omega
  have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
  have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
  have h1_nat : (1 : Goldilocks).toNat = 1 := by decide
  have h01 : (0 : Goldilocks) ≠ (1 : Goldilocks) := by decide
  -- Step 1: Match all 8 `-1` `TAG_B2_IN` items to the 4 physical `B2Init(hInit, L)` rows!
  have hMatchIn : ∀ (l : Fin 4) (half : ℕ) (lo hi : Goldilocks),
      half < 2 →
      (-1, tagB2In, [hCur, Goldilocks.ofNat l.val, Goldilocks.ofNat half, lo, hi, tLo, f0]) ∈
        (List.finRange (2 ^ (m - 2))).flatMap rowItems →
      ∃ (g : Fin (2 ^ (m - 2))),
        selBInit (W g) = 1 ∧
        Goldilocks.ofNat (g.val / 4) = hCur ∧
        b2InitTLo32 (W g) = tLo ∧ b2InitF0 (W g) = f0 ∧
        (half = 0 → g.val % 4 = l.val ∧ lo32 (gA2 (W g)) = lo ∧ hi32 (gA2 (W g)) = hi) ∧
        (half = 1 → (g.val % 4 + 1) % 4 = l.val ∧ lo32 (gB2 (W g)) = lo ∧ hi32 (gB2 (W g)) = hi) := by
    intro l half lo hi hhf hex
    obtain ⟨it, _, htag, hvals, g, hgBI, hmemG⟩ :=
      glBus_exists_server_of_const_client T.hwt T.hbal tagB2In (by decide)
        [hCur, Goldilocks.ofNat l.val, Goldilocks.ofNat half, lo, hi, tLo, f0] rfl
        (-1 : Goldilocks) hm1_ne0
        (fun it => ∃ g : Fin (2 ^ (m - 2)), selBInit (W g) = 1 ∧ it ∈ rowItems g)
        (Or.inr (by rw [hm1_neg, h1_nat, one_mul]; exact T.bus_length_lt))
        ⟨_, List.mem_append_left _ hex, rfl, rfl, rfl⟩
        (fun it hit htag _ => by
          rcases List.mem_append.mp hit with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨g', _, hm⟩
            rcases T.hB2InOnly g' it hm htag with hm1' | h0' | hBI
            · exact Or.inl hm1'
            · exact Or.inr (Or.inl h0')
            · exact Or.inr (Or.inr ⟨g', hBI, hm⟩)
          · exact absurd htag (T.hNoPubInt it h2).2.1)
    rw [(T.hBIRes g hgBI).1] at hmemG
    unfold b2InitBusItems at hmemG
    rw [halfRoundOfBits_bitsOfNat (by have := T.hm_ge; omega) g,
        laneOfBits_bitsOfNat g, laneRotP1OfBits_bitsOfNat g] at hmemG
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmemG
    rcases hmemG with ((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl))
    all_goals try (dsimp only at htag; exact absurd htag (by decide))
    · dsimp only at hvals
      rcases List.cons.inj hvals with ⟨eh, hvals⟩; rcases List.cons.inj hvals with ⟨el, hvals⟩
      rcases List.cons.inj hvals with ⟨ehf, hvals⟩; rcases List.cons.inj hvals with ⟨elo, hvals⟩
      rcases List.cons.inj hvals with ⟨ehi, hvals⟩; rcases List.cons.inj hvals with ⟨et, hvals⟩
      rcases List.cons.inj hvals with ⟨ef, _⟩
      have hhf0 : half = 0 := by
        have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := rfl
        rw [h0eq] at ehf
        exact (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; omega) ehf).symm
      have hlEq : g.val % 4 = l.val :=
        gl_ofNat_inj_of_lt (by have := Nat.mod_lt g.val (by decide : 0 < 4); unfold Goldilocks.order; omega)
          (by unfold Goldilocks.order; omega) el
      exact ⟨g, hgBI, eh, et, ef, fun _ => ⟨hlEq, elo, ehi⟩, fun h1 => by omega⟩
    · dsimp only at hvals
      rcases List.cons.inj hvals with ⟨eh, hvals⟩; rcases List.cons.inj hvals with ⟨el, hvals⟩
      rcases List.cons.inj hvals with ⟨ehf, hvals⟩; rcases List.cons.inj hvals with ⟨elo, hvals⟩
      rcases List.cons.inj hvals with ⟨ehi, hvals⟩; rcases List.cons.inj hvals with ⟨et, hvals⟩
      rcases List.cons.inj hvals with ⟨ef, _⟩
      have hhf1 : half = 1 := by
        have h1eq : (1 : Goldilocks) = Goldilocks.ofNat 1 := rfl
        rw [h1eq] at ehf
        exact (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; decide) (by unfold Goldilocks.order; omega) ehf).symm
      have hlEq : (g.val % 4 + 1) % 4 = l.val :=
        gl_ofNat_inj_of_lt (by have := Nat.mod_lt (g.val % 4 + 1) (by decide : 0 < 4); unfold Goldilocks.order; omega)
          (by unfold Goldilocks.order; omega) el
      exact ⟨g, hgBI, eh, et, ef, fun h0 => by omega, fun _ => ⟨hlEq, elo, ehi⟩⟩
  -- Pin `hInit := hCur.toNat < 2^(m-4)` and invoke `unbroken_chain_of_b2Init`!
  obtain ⟨g0, hg0BI, hg0H, _, _, hg0Info, _⟩ := hMatchIn 0 0 _ _ (by decide) (hB2In 0).1
  have hInit := hCur.toNat
  have hhInitEq : g0.val / 4 = hCur.toNat := by
    rw [← hg0H, gl_ofNat_toNat_eq_of_lt (by have := g0.isLt; omega)]
  have hhLt : hCur.toNat < 2 ^ (m - 4) := by have := g0.isLt; omega
  have hg0Idx : g0.val = macroIdx hCur.toNat 0 := by
    have := (hg0Info rfl).1; unfold macroIdx; omega
  have hBI0Nat : selBInit (traceToNat W (macroIdx hCur.toNat 0)) = 1 := by
    rw [← hg0Idx]; simpa [traceToNat, g0.isLt] using hg0BI
  obtain ⟨h25, heven, hAllBI, hAllG, hAllBF⟩ := T.unbroken_chain_of_b2Init hhLt 0 hBI0Nat
  -- Helper to index into `W` for any `(k : Fin 26, L : Fin 4)`!
  have hIdxLt : ∀ (k : ℕ) (hk : k ≤ 25) (L : Fin 4), macroIdx (hCur.toNat + k) L.val < 2 ^ (m - 2) :=
    fun k hk L => by unfold macroIdx; omega
  have hTraceW : ∀ (k : ℕ) (hk : k ≤ 25) (L : Fin 4),
      traceToNat W (macroIdx (hCur.toNat + k) L.val) = W ⟨macroIdx (hCur.toNat + k) L.val, hIdxLt k hk L⟩ :=
    fun k hk L => by simp [traceToNat, hIdxLt k hk L]
  -- Extract per-lane `B2Init` `lo32`/`hi32` + `tLo` + `f0` equality!
  have hBI_props : ∀ L : Fin 4,
      let gI : Fin (2 ^ (m - 2)) := ⟨macroIdx hCur.toNat L.val, by simpa using hIdxLt 0 (by decide) L⟩
      selBInit (W gI) = 1 ∧ b2InitTLo32 (W gI) = tLo ∧ b2InitF0 (W gI) = f0 ∧
      lo32 (gA2 (W gI)) = Goldilocks.ofNat ((digestWord hIn ⟨L.val, by omega⟩).toNat % 2 ^ 32) ∧
      hi32 (gA2 (W gI)) = Goldilocks.ofNat ((digestWord hIn ⟨L.val, by omega⟩).toNat / 2 ^ 32) ∧
      lo32 (gB2 (W gI)) = Goldilocks.ofNat ((digestWord hIn ⟨4 + (L.val + 1) % 4, by omega⟩).toNat % 2 ^ 32) ∧
      hi32 (gB2 (W gI)) = Goldilocks.ofNat ((digestWord hIn ⟨4 + (L.val + 1) % 4, by omega⟩).toNat / 2 ^ 32) := by
    intro L
    obtain ⟨gA, hgABI, hgAH, htA, hfA, hA0, _⟩ := hMatchIn L 0 _ _ (by decide) (hB2In L).1
    let Lp1 : Fin 4 := ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    obtain ⟨gB, hgBBI, hgBH, _, _, _, hB1⟩ := hMatchIn Lp1 1 _ _ (by decide) (hB2In Lp1).2
    have hgAEq : gA = ⟨macroIdx hCur.toNat L.val, by simpa using hIdxLt 0 (by decide) L⟩ := by
      have hdiv : gA.val / 4 = hCur.toNat := by
        rw [← hgAH, gl_ofNat_toNat_eq_of_lt (by have := gA.isLt; omega)]
      have hmod := (hA0 rfl).1
      ext; dsimp [macroIdx]; omega
    have hgBEq : gB = ⟨macroIdx hCur.toNat L.val, by simpa using hIdxLt 0 (by decide) L⟩ := by
      have hdiv : gB.val / 4 = hCur.toNat := by
        rw [← hgBH, gl_ofNat_toNat_eq_of_lt (by have := gB.isLt; omega)]
      have hmod : (gB.val % 4 + 1) % 4 = (L.val + 1) % 4 := (hB1 rfl).1
      ext; dsimp [macroIdx]; omega
    subst hgAEq
    rw [hgBEq] at hB1
    exact ⟨hgABI, htA, hfA, (hA0 rfl).2.1, (hA0 rfl).2.2, (hB1 rfl).2.1, (hB1 rfl).2.2⟩
  -- Extract `tLo < 2^32` and `tLoBytes` from `B2Init(hCur, L = 1)` `iv4s` `TAG_XOR`!
  let gI1 : Fin (2 ^ (m - 2)) := ⟨macroIdx hCur.toNat 1, by simpa using hIdxLt 0 (by decide) 1⟩
  have hTLoXor : ∀ k : Fin 4,
      (b2InitTLoByte (W gI1) k).toNat < 256 ∧
      (gD2 (W gI1) ⟨k.val, by omega⟩).toNat < 256 ∧
      (gD2 (W gI1) ⟨k.val, by omega⟩).toNat = ivByteNat 4 ⟨k.val, by omega⟩ ^^^ (b2InitTLoByte (W gI1) k).toNat := by
    intro k
    have hgI1BI := (hBI_props 1).1
    have hmem : (1, tagXor, [ivByteBase 4 ⟨k.val, by omega⟩, b2InitTLoByte (W gI1) k,
        gD2 (W gI1) ⟨k.val, by omega⟩]) ∈ rowItems gI1 := by
      rw [(T.hBIRes gI1 hgI1BI).1]; unfold b2InitBusItems
      have heq1 : eqLane ⟨1, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) gI1.val)).getD 0 0)
          ((xHiOfBool (bitsOfNat (m - 2) gI1.val)).getD 1 0) = 1 := by
        rw [xHiOfBool_bitsOfNat_getD gI1 0, xHiOfBool_bitsOfNat_getD gI1 1]
        have h0 : (gI1.val >>> 0) % 2 = 1 := by dsimp [gI1, macroIdx]; omega
        have h1 : (gI1.val >>> 1) % 2 = 0 := by dsimp [gI1, macroIdx]; rw [Nat.shiftRight_eq_div_pow]; omega
        rw [h0, h1]; decide
      rw [heq1]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩))
    have hx := T.hXorSound (traceRow_mem_flatMap gI1 hmem)
    have hivEqAll : ∀ j : Fin 8, (ivByteBase 4 j).toNat = ivByteNat 4 j := fun j => by
      fin_cases j <;> decide
    have hivEq := hivEqAll ⟨k.val, by omega⟩
    rw [hivEq] at hx
    exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩
  let tLoBytes : Fin 4 → ℕ := fun k => (b2InitTLoByte (W gI1) k).toNat
  let tLoNat : ℕ := tLoBytes 0 + 256 * tLoBytes 1 + 65536 * tLoBytes 2 + 16777216 * tLoBytes 3
  have htLoNatLt : tLoNat < 2 ^ 32 := by
    have h0 := (hTLoXor 0).1; have h1 := (hTLoXor 1).1
    have h2 := (hTLoXor 2).1; have h3 := (hTLoXor 3).1
    dsimp [tLoNat, tLoBytes]; omega
  have htLoEq : tLo = Goldilocks.ofNat tLoNat := by
    rw [← (hBI_props 1).2.1]
    have hgI1eq : (⟨macroIdx hCur.toNat (1 : Fin 4).val, by simpa using hIdxLt 0 (by decide) 1⟩ : Fin (2 ^ (m - 2))) = gI1 := rfl
    rw [hgI1eq]
    have hb2t : b2InitTLo32 (W gI1) =
        W gI1 0 0 + fieldOfNat 256 * W gI1 0 1 + fieldOfNat 65536 * W gI1 0 2 + fieldOfNat 16777216 * W gI1 0 3 := by
      have hpoly : ∀ {EF : Type} [FieldOps EF] (w : MacroRow EF),
          b2InitTLo32 w = w 0 0 + fieldOfNat 256 * w 0 1 + fieldOfNat 65536 * w 0 2 + fieldOfNat 16777216 * w 0 3 :=
        fun _ => rfl
      exact hpoly (W gI1)
    rw [hb2t]
    apply toZMod_injective
    have hcast : ∀ k : Fin 4, Goldilocks.toZMod (W gI1 0 ⟨k.val, by omega⟩) = (tLoBytes k : GoldilocksField) :=
      fun k => by dsimp only [tLoBytes, b2InitTLoByte]; rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]
    have hc0 : Goldilocks.toZMod (W gI1 0 0) = (tLoBytes 0 : GoldilocksField) := hcast 0
    have hc1 : Goldilocks.toZMod (W gI1 0 1) = (tLoBytes 1 : GoldilocksField) := hcast 1
    have hc2 : Goldilocks.toZMod (W gI1 0 2) = (tLoBytes 2 : GoldilocksField) := hcast 2
    have hc3 : Goldilocks.toZMod (W gI1 0 3) = (tLoBytes 3 : GoldilocksField) := hcast 3
    simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_fieldOfNat, toZMod_ofNat]
    rw [hc0, hc1, hc2, hc3]
    dsimp [tLoNat]; push_cast; ring
  have htLoToNat : tLo.toNat = tLoNat := by
    rw [htLoEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  -- Step 2: Certify byte bounds `< 256` for ALL `(k : Fin 25, L : Fin 4)` `(a2, b2, c2, d2)` AND
  -- all `s_G` intermediates `(a1, b1, c1, d1)` + `B2Fin` `(t0, t1, hInLo, hInHi, hOutLo, hOutHi)`!
  -- Helper: byte-word view `IsByteWord u (fun j => (u j).toNat)` whenever `∀ j, (u j).toNat < 256`!
  have hIsBW : ∀ (u : Fin 8 → Goldilocks), (∀ j, (u j).toNat < 256) → IsByteWord u (fun j => (u j).toNat) :=
    fun u hu j => ⟨hu j, by dsimp only; rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]⟩
  -- For any `s_G` row at `(k : ℕ)` (`1 ≤ k ≤ 24`) and `L : Fin 4`, extract ALL 32 `TAG_XOR` + `TAG_CARRY4`!
  have hG_xors : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk24 : k ≤ 24) (L : Fin 4),
      let gG : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + k) L.val, hIdxLt k (by omega) L⟩
      let sIn := shiftInAt (traceToNat W) (hCur.toNat + k) L.val
      (∀ j : Fin 8, (sIn.dIn j).toNat < 256 ∧ (gA1 (W gG) j).toNat < 256 ∧
        (gD1 (W gG) ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩).toNat < 256 ∧
        (gD1 (W gG) ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩).toNat = (sIn.dIn j).toNat ^^^ (gA1 (W gG) j).toNat) ∧
      (∀ j : Fin 8, (sIn.bIn j).toNat < 256 ∧ (gC1 (W gG) j).toNat < 256 ∧
        (gB1 (W gG) ⟨(j.val + 5) % 8, Nat.mod_lt _ (by decide)⟩).toNat < 256 ∧
        (gB1 (W gG) ⟨(j.val + 5) % 8, Nat.mod_lt _ (by decide)⟩).toNat = (sIn.bIn j).toNat ^^^ (gC1 (W gG) j).toNat) ∧
      (∀ j : Fin 8, (gD1 (W gG) j).toNat < 256 ∧ (gA2 (W gG) j).toNat < 256 ∧
        (gD2 (W gG) ⟨(j.val + 6) % 8, Nat.mod_lt _ (by decide)⟩).toNat < 256 ∧
        (gD2 (W gG) ⟨(j.val + 6) % 8, Nat.mod_lt _ (by decide)⟩).toNat = (gD1 (W gG) j).toNat ^^^ (gA2 (W gG) j).toNat) ∧
      (∀ j : Fin 8, (gB1 (W gG) j).toNat < 256 ∧ (gC2 (W gG) j).toNat < 256 ∧
        ((gB2 (W gG) j - gSplitT (W gG) ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩) * inv2Base +
          Goldilocks.ofNat 128 * gSplitT (W gG) j).toNat = (gB1 (W gG) j).toNat ^^^ (gC2 (W gG) j).toNat) ∧
      (∃ cLo1 cHi1 cLo3 cHi3 : ℕ, cLo1 ≤ 2 ∧ cHi1 ≤ 2 ∧ cLo3 ≤ 2 ∧ cHi3 ≤ 2 ∧
        (computeGCarries inv2_32Base (W gG) sIn).cLo1 = Goldilocks.ofNat cLo1 ∧
        (computeGCarries inv2_32Base (W gG) sIn).cHi1 = Goldilocks.ofNat cHi1 ∧
        (computeGCarries inv2_32Base (W gG) sIn).cLo3 = Goldilocks.ofNat cLo3 ∧
        (computeGCarries inv2_32Base (W gG) sIn).cHi3 = Goldilocks.ofNat cHi3) := by
    intro k hk1 hk24 L
    let gG : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + k) L.val, hIdxLt k (by omega) L⟩
    have hsg : selG (W gG) = 1 := by rw [← hTraceW k (by omega) L]; exact hAllG k hk1 hk24 L
    have hsInEq : traceShiftIn W gG = shiftInAt (traceToNat W) (hCur.toNat + k) L.val := by
      unfold traceShiftIn
      have hd : gG.val / 4 = hCur.toNat + k := by dsimp [gG, macroIdx]; omega
      have hm' : gG.val % 4 = L.val := by dsimp [gG, macroIdx]; omega
      rw [hd, hm']
    have hitems := (T.hGRes gG hsg).1
    rw [hsInEq] at hitems
    refine ⟨fun j => T.hXorSound (traceRow_mem_flatMap gG (by rw [hitems]; unfold gCallBusItems; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))),
            fun j => T.hXorSound (traceRow_mem_flatMap gG (by rw [hitems]; unfold gCallBusItems; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))),
            fun j => T.hXorSound (traceRow_mem_flatMap gG (by rw [hitems]; unfold gCallBusItems; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))),
            fun j => by
              have hx := T.hXorSound (traceRow_mem_flatMap gG (by rw [hitems]; unfold gCallBusItems; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))
              exact ⟨hx.1, hx.2.1, hx.2.2.2⟩,
            T.hCarry4 (traceRow_mem_flatMap gG (by rw [hitems]; unfold gCallBusItems; exact List.mem_append_right _ List.mem_cons_self))⟩
  -- For `B2Fin(hCur + 25, L)`, extract ALL 32 `TAG_XOR` lookups!
  have hBF_xors : ∀ (L : Fin 4),
      let gF : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩
      let sIn := shiftInAt (traceToNat W) (hCur.toNat + 25) L.val
      (∀ j : Fin 8, (sIn.aIn j).toNat < 256 ∧ (sIn.cIn j).toNat < 256 ∧ (b2FinT0 (W gF) j).toNat < 256 ∧
        (b2FinT0 (W gF) j).toNat = (sIn.aIn j).toNat ^^^ (sIn.cIn j).toNat) ∧
      (∀ j : Fin 8, (sIn.bIn j).toNat < 256 ∧ (sIn.dIn j).toNat < 256 ∧ (b2FinT1 (W gF) j).toNat < 256 ∧
        (b2FinT1 (W gF) j).toNat = (sIn.bIn j).toNat ^^^ (sIn.dIn j).toNat) ∧
      (∀ j : Fin 8, (b2FinHInLo (W gF) j).toNat < 256 ∧ (b2FinHOutLo (W gF) j).toNat < 256 ∧
        (b2FinHOutLo (W gF) j).toNat = (b2FinHInLo (W gF) j).toNat ^^^ (b2FinT0 (W gF) j).toNat) ∧
      (∀ j : Fin 8, (b2FinHInHi (W gF) j).toNat < 256 ∧ (b2FinHOutHi (W gF) j).toNat < 256 ∧
        (b2FinHOutHi (W gF) j).toNat = (b2FinHInHi (W gF) j).toNat ^^^ (b2FinT1 (W gF) j).toNat) := by
    intro L
    let gF : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩
    have hbf : selBFin (W gF) = 1 := by rw [← hTraceW 25 (le_refl 25) L]; exact hAllBF L
    have hsInEq : traceShiftIn W gF = shiftInAt (traceToNat W) (hCur.toNat + 25) L.val := by
      unfold traceShiftIn
      have hd : gF.val / 4 = hCur.toNat + 25 := by dsimp [gF, macroIdx]; omega
      have hm' : gF.val % 4 = L.val := by dsimp [gF, macroIdx]; omega
      rw [hd, hm']
    have hitems := (T.hBFRes gF hbf).1
    rw [hsInEq] at hitems
    refine ⟨fun j => T.hXorSound (traceRow_mem_flatMap gF (by rw [hitems]; unfold b2FinBusItems; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))),
            fun j => T.hXorSound (traceRow_mem_flatMap gF (by rw [hitems]; unfold b2FinBusItems; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))),
            fun j => by
              have hx := T.hXorSound (traceRow_mem_flatMap gF (by rw [hitems]; unfold b2FinBusItems; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))
              exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩,
            fun j => by
              have hx := T.hXorSound (traceRow_mem_flatMap gF (by rw [hitems]; unfold b2FinBusItems; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))
              exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩⟩
  -- Helper: `shiftInAt` routing identities for odd (`hInit + 2*r + 1`, `hInit + 25`) & even (`hInit + 2*r + 2`)!
  have hShiftOdd : ∀ (h : ℕ) (L : Fin 4), h % 2 = 1 →
      shiftInAt (traceToNat W) h L.val =
      { aIn := gA2 (traceToNat W (macroIdx (h - 1) L.val))
        bIn := gB2 (traceToNat W (macroIdx (h - 1) ((L.val + 3) % 4)))
        cIn := gC2 (traceToNat W (macroIdx (h - 1) (L.val ^^^ 2)))
        dIn := gD2 (traceToNat W (macroIdx (h - 1) ((L.val + 1) % 4)))
        sGPrev := (shiftInAt (traceToNat W) h L.val).sGPrev
        sBInitPrev := (shiftInAt (traceToNat W) h L.val).sBInitPrev } := fun h L hodd => by
    have hne0 : (h == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hmod0 : (h % 2 == 0) = false := by rw [hodd]; decide
    unfold shiftInAt piA piB piC piD
    simp only [hne0, hmod0, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hShiftEven : ∀ (h : ℕ) (L : Fin 4), h ≠ 0 → h % 2 = 0 →
      shiftInAt (traceToNat W) h L.val =
      { aIn := gA2 (traceToNat W (macroIdx (h - 1) L.val))
        bIn := gB2 (traceToNat W (macroIdx (h - 1) ((L.val + 1) % 4)))
        cIn := gC2 (traceToNat W (macroIdx (h - 1) (L.val ^^^ 2)))
        dIn := gD2 (traceToNat W (macroIdx (h - 1) ((L.val + 3) % 4)))
        sGPrev := (shiftInAt (traceToNat W) h L.val).sGPrev
        sBInitPrev := (shiftInAt (traceToNat W) h L.val).sBInitPrev } := fun h L hne0 hev => by
    have hbeq0 : (h == 0) = false := beq_eq_false_iff_ne.mpr hne0
    have hmod0 : (h % 2 == 0) = true := by rw [hev]; decide
    unfold shiftInAt piA piB piC piD
    simp only [hbeq0, hmod0, Bool.false_eq_true, ↓reduceIte]
    rfl
  -- Now prove `< 256` for ALL `(k : Fin 25, L : Fin 4)` `(a2, b2, c2, d2)`!
  have ha2_lt : ∀ (k : Fin 25) (L : Fin 4) (j : Fin 8),
      (gA2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat < 256 := by
    intro k L j
    by_cases hk0 : k.val = 0
    · rw [hk0, hTraceW 0 (by decide) L]
      let gI : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + 0) L.val, hIdxLt 0 (by decide) L⟩
      have hgIBI : selBInit (W gI) = 1 := by simpa [gI, Nat.add_zero] using (hBI_props L).1
      have hmem : (1, tagXor, [gA2 (W gI) j, 0, gA2 (W gI) j]) ∈ rowItems gI := by
        rw [(T.hBIRes gI hgIBI).1]; unfold b2InitBusItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨j.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : j.val % 2 = 0
        · left
          have h2 : 2 * (j.val / 2) = j.val := by omega
          simp only [h2]
        · right
          have h2 : 2 * (j.val / 2) + 1 = j.val := by omega
          simp only [h2]
      exact (T.hXorSound (traceRow_mem_flatMap gI hmem)).1
    · rw [hTraceW k.val (by omega) L]
      exact ((hG_xors k.val (by omega) (by omega) L).2.2.1 j).2.1
  have hb2_lt : ∀ (k : Fin 25) (L : Fin 4) (j : Fin 8),
      (gB2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat < 256 := by
    intro k L j
    -- Always appears as `sIn.bIn` on the NEXT half-round `hCur + (k + 1)` (`1 ≤ k+1 ≤ 25`)!
    by_cases hk24 : k.val = 24
    · -- Read by `B2Fin(hCur + 25, (L + 1) % 4)` since `hCur + 25` is ODD!
      let L' : Fin 4 := ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      have hs := (hBF_xors L').2.1 j
      rw [hShiftOdd (hCur.toNat + 25) L' (by omega)] at hs
      have h1 : hCur.toNat + 25 - 1 = hCur.toNat + k.val := by omega
      have h2 : (L'.val + 3) % 4 = L.val := by dsimp [L']; omega
      simpa [h1, h2] using hs.1
    · -- Read by `s_G(hCur + k + 1, ...)`!
      by_cases hpar : (hCur.toNat + (k.val + 1)) % 2 = 1
      · let L' : Fin 4 := ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
        have hs := (hG_xors (k.val + 1) (by omega) (by omega) L').2.1 j
        rw [hShiftOdd (hCur.toNat + (k.val + 1)) L' hpar] at hs
        have h1 : hCur.toNat + (k.val + 1) - 1 = hCur.toNat + k.val := by omega
        have h2 : (L'.val + 3) % 4 = L.val := by dsimp [L']; omega
        simpa [h1, h2] using hs.1
      · let L' : Fin 4 := ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
        have hs := (hG_xors (k.val + 1) (by omega) (by omega) L').2.1 j
        rw [hShiftEven (hCur.toNat + (k.val + 1)) L' (by omega) (by omega)] at hs
        have h1 : hCur.toNat + (k.val + 1) - 1 = hCur.toNat + k.val := by omega
        have h2 : (L'.val + 1) % 4 = L.val := by dsimp [L']; omega
        simpa [h1, h2] using hs.1
  have hd2_lt : ∀ (k : Fin 25) (L : Fin 4) (j : Fin 8),
      (gD2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat < 256 := by
    intro k L j
    by_cases hk0 : k.val = 0
    · -- Read by `s_G(hCur + 1, (L + 3) % 4)` as `sIn.dIn`!
      let L' : Fin 4 := ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
      have hs := (hG_xors 1 (by decide) (by decide) L').1 j
      rw [hShiftOdd (hCur.toNat + 1) L' (by omega)] at hs
      have h1 : hCur.toNat + 1 - 1 = hCur.toNat + k.val := by omega
      have h2 : (L'.val + 1) % 4 = L.val := by dsimp [L']; omega
      simpa [h1, h2] using hs.1
    · rw [hTraceW k.val (by omega) L]
      let jPrev : Fin 8 := ⟨(j.val + 2) % 8, Nat.mod_lt _ (by decide)⟩
      have hs := ((hG_xors k.val (by omega) (by omega) L).2.2.1 jPrev).2.2.1
      have hjEq : (⟨(jPrev.val + 6) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = j := by
        ext; dsimp [jPrev]; omega
      simpa [hjEq] using hs
  have hc2_lt : ∀ (k : Fin 25) (L : Fin 4) (j : Fin 8),
      (gC2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat < 256 := by
    intro k L j
    by_cases hk0 : k.val = 0
    · -- `b2BoundaryResiduals` pins `gC2(hCur, L) j = fieldOfNat (ivByteNat (L ^ 2) j)`!
      rw [hk0, hTraceW 0 (by decide) L]
      let gI : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + 0) L.val, hIdxLt 0 (by decide) L⟩
      have hgIBI : selBInit (W gI) = 1 := by simpa [gI, Nat.add_zero] using (hBI_props L).1
      have hres := (T.hBIRes gI hgIBI).2
      have hmemC : selBInit (W gI) * (gC2 (W gI) j -
          (eqLane ⟨0, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 0 0) ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 1 0) * fieldOfNat (ivByteNat 2 j) +
           eqLane ⟨1, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 0 0) ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 1 0) * fieldOfNat (ivByteNat 3 j) +
           eqLane ⟨2, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 0 0) ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 1 0) * fieldOfNat (ivByteNat 0 j) +
           eqLane ⟨3, by decide⟩ ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 0 0) ((xHiOfBool (bitsOfNat (m - 2) gI.val)).getD 1 0) * fieldOfNat (ivByteNat 1 j))) =
          Goldilocks.zero := by
        refine hres _ ?_
        unfold b2BoundaryResiduals
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      have hsub0 := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hgIBI hmemC)
      rw [hsub0, xHiOfBool_bitsOfNat_getD gI 0, xHiOfBool_bitsOfNat_getD gI 1]
      have h0 : (gI.val >>> 0) % 2 = L.val % 2 := by dsimp [gI, macroIdx]; omega
      have h1 : (gI.val >>> 1) % 2 = (L.val / 2) % 2 := by dsimp [gI, macroIdx]; rw [Nat.shiftRight_eq_div_pow]; omega
      rw [h0, h1]
      have hiv : ∀ i : Fin 8, (fieldOfNat (ivByteNat i j) : Goldilocks).toNat < 256 := fun i => by
        have hlt : ivByteNat i j < 256 := by
          unfold ivByteNat
          rw [UInt64.toNat_and]
          exact Nat.and_lt_two_pow (n := 8) _ (by decide)
        rw [gl_toNat_eq_toZMod_val, toZMod_fieldOfNat, ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega)]
        exact hlt
      have hsimp : ∀ a b c d : Goldilocks,
          (1 * 1 * a + 0 * 1 * b + 1 * 0 * c + 0 * 0 * d = a) ∧
          (0 * 1 * a + 1 * 1 * b + 0 * 0 * c + 1 * 0 * d = b) ∧
          (1 * 0 * a + 0 * 0 * b + 1 * 1 * c + 0 * 1 * d = c) ∧
          (0 * 0 * a + 1 * 0 * b + 0 * 1 * c + 1 * 1 * d = d) := fun a b c d => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply toZMod_injective; simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, Goldilocks.toZMod_one])
      have h10 : (1 : Goldilocks) - 0 = 1 := by decide
      have h11 : (1 : Goldilocks) - 1 = 0 := by decide
      fin_cases L
      · simp only [Nat.reduceMod, Nat.reduceDiv, eqLane, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [h10, (hsimp _ _ _ _).1]; exact hiv _
      · simp only [Nat.reduceMod, Nat.reduceDiv, eqLane, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [h10, h11, (hsimp _ _ _ _).2.1]; exact hiv _
      · simp only [Nat.reduceMod, Nat.reduceDiv, eqLane, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [h10, h11, (hsimp _ _ _ _).2.2.1]; exact hiv _
      · simp only [Nat.reduceMod, Nat.reduceDiv, eqLane, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [h11, (hsimp _ _ _ _).2.2.2]; exact hiv _
    · rw [hTraceW k.val (by omega) L]
      exact ((hG_xors k.val (by omega) (by omega) L).2.2.2.1 j).2.1
  -- Step 3: Build `ValidBlake2bCompression` and invoke `blake2b512Air_refines_compress`!
  let f0Nat : ℕ := if f0 = 1 then 1 else 0
  have hf0Eq : f0Nat ≤ 1 ∧ Goldilocks.toZMod f0 = (f0Nat : GoldilocksField) := by
    rcases hf0Bool with rfl | rfl
    · simp [f0Nat, h01, Goldilocks.toZMod_zero]
    · simp [f0Nat, Goldilocks.toZMod_one]
  have hf0BoolEq : (f0 == 1) = decide (f0Nat = 1) := by
    rcases hf0Bool with rfl | rfl <;> simp [f0Nat, h01]
  have hInitIv : ∀ L : Fin 4,
      u64OfBytes (fun j => (gC2 (traceToNat W (macroIdx hCur.toNat L.val)) j).toNat) =
        ivWord ⟨L.val ^^^ 2, by fin_cases L <;> decide⟩ ∧
      (L.val = 0 → u64OfBytes (fun j => (gD2 (traceToNat W (macroIdx hCur.toNat L.val)) j).toNat) = iv.w7) ∧
      (L.val = 1 → u64OfBytes (fun j => (gD2 (traceToNat W (macroIdx hCur.toNat L.val)) j).toNat) = iv.w4 ^^^ tLoNat.toUInt64) ∧
      (L.val = 2 → u64OfBytes (fun j => (gD2 (traceToNat W (macroIdx hCur.toNat L.val)) j).toNat) = iv.w5) ∧
      (L.val = 3 → u64OfBytes (fun j => (gD2 (traceToNat W (macroIdx hCur.toNat L.val)) j).toNat) =
        iv.w6 ^^^ (if f0Nat = 1 then 0xffffffffffffffff else 0)) := by
    intro L
    let gI : Fin (2 ^ (m - 2)) := ⟨macroIdx hCur.toNat L.val, by simpa using hIdxLt 0 (by decide) L⟩
    have hLmod : gI.val % 4 = L.val := by dsimp [gI, macroIdx]; omega
    have hW0 : traceToNat W (macroIdx hCur.toNat L.val) = W gI := by
      have := hTraceW 0 (by decide) L; simpa [gI, Nat.add_zero] using this
    have hRes := b2Init_boundary_implies_iv gI.val (xHiOfBool (bitsOfNat (m - 2) gI.val)) (W gI)
      tLoBytes f0Nat
      (fun j => (gC2 (W gI) j).toNat) (fun j => (gD2 (W gI) j).toNat)
      (by simpa [Nat.shiftRight_zero] using xHiOfBool_bitsOfNat_toZMod gI 0)
      (by simpa [Nat.shiftRight_eq_div_pow] using xHiOfBool_bitsOfNat_toZMod gI 1)
      (hBI_props L).1 (T.hBIRes gI (hBI_props L).1).2
      (hIsBW _ fun j => by rw [← hW0]; simpa using hc2_lt 0 L j)
      (hIsBW _ fun j => by rw [← hW0]; simpa using hd2_lt 0 L j)
      (fun k => (hTLoXor k).1)
      ⟨hf0Eq.1, by rw [(hBI_props L).2.2.1]; exact hf0Eq.2⟩
      (fun h1 => by
        have hL1 : L = 1 := Fin.ext (by omega)
        subst hL1
        intro k; exact (hTLoXor k).2.2)
    have hLfin : (⟨gI.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = L := Fin.ext hLmod
    rw [hLfin] at hRes
    simpa [hW0, tLoNat] using hRes
  -- Helper: match `lo32`/`hi32` of a byte word to `digestWord hIn idx`!
  have hBytesOfDigest : ∀ (u : Fin 8 → Goldilocks) (w : UInt64),
      (∀ j, (u j).toNat < 256) →
      lo32 u = Goldilocks.ofNat (w.toNat % 2 ^ 32) →
      hi32 u = Goldilocks.ofNat (w.toNat / 2 ^ 32) →
      u64OfBytes (fun j => (u j).toNat) = w := fun u w hu hlo hhi => by
    have hloEq : lo32Nat (fun j => (u j).toNat) = w.toNat % 2 ^ 32 := by
      apply gl_ofNat_inj_of_lt (lt_trans (lo32Nat_lt _ hu) (by unfold Goldilocks.order; decide))
        (lt_trans (Nat.mod_lt _ (by decide)) (by unfold Goldilocks.order; decide))
      apply toZMod_injective
      rw [← hlo, toZMod_lo32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]),
          toZMod_ofNat]
    have hhiEq : hi32Nat (fun j => (u j).toNat) = w.toNat / 2 ^ 32 := by
      apply gl_ofNat_inj_of_lt (lt_trans (hi32Nat_lt _ hu) (by unfold Goldilocks.order; decide))
        (lt_trans (by have : w.toNat < 2 ^ 64 := w.toNat_lt; omega : w.toNat / 2 ^ 32 < 2 ^ 32)
          (by unfold Goldilocks.order; decide))
      apply toZMod_injective
      rw [← hhi, toZMod_hi32 u (fun j => (u j).toNat) (fun j => by rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]),
          toZMod_ofNat]
    rw [← u64OfHalves_eq_u64OfBytes hu, hloEq, hhiEq]
    exact u64OfHalves_lo_hi w
  -- Helper: `B2Fin` `hInLo`/`hInHi` match `digestWord hIn` via `b2HCarry_sound`!
  have hFinCarry : ∀ L : Fin 4,
      u64OfBytes (fun j => (b2FinHInLo (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat) =
        digestWord hIn ⟨L.val, by omega⟩ ∧
      u64OfBytes (fun j => (b2FinHInHi (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat) =
        digestWord hIn ⟨4 + L.val, by omega⟩ := by
    intro L
    have hhcL := (T.b2HCarry_sound hCur.toNat hhLt L).1 (hAllBI L)
    obtain ⟨_, _, _, hLo0, hHi0, _, _⟩ := hhcL
    let Lm1 : Fin 4 := ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
    have hhcLm1 := (T.b2HCarry_sound hCur.toNat hhLt Lm1).1 (hAllBI Lm1)
    obtain ⟨_, _, _, _, _, hLo1, hHi1⟩ := hhcLm1
    have hrot : (Lm1.val + 1) % 4 = L.val := by dsimp [Lm1]; omega
    constructor
    · exact hBytesOfDigest _ _ (fun j => (hBF_xors L).2.2.1 j |>.1)
        (hLo0.trans (hBI_props L).2.2.2.1) (hHi0.trans (hBI_props L).2.2.2.2.1)
    · have hp1 := (hBI_props Lm1).2.2.2.2.2
      simp only [hrot] at hLo1 hHi1 hp1
      exact hBytesOfDigest _ _ (fun j => (hBF_xors L).2.2.2 j |>.1)
        (hLo1.trans hp1.1) (hHi1.trans hp1.2)
  -- Helper: `ValidGCallRow` builder for both Col (`step = 0`) and Diag (`step = 1`)!
  have hMsg := T.b2_chain_msg_words h25 (hAllBI 0) hAllG
  have hMkGCall : ∀ (r : Fin 12) (step : Fin 2) (L : Fin 4),
      let k := 2 * r.val + 1 + step.val
      let gG : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + k) L.val, hIdxLt k (by omega) L⟩
      let sIn := shiftInAt (traceToNat W) (hCur.toNat + k) L.val
      let pm := sigmaBlock r.val (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hCur.toNat)
      let xw := blockWord pm ⟨8 * step.val + 2 * L.val, by omega⟩
      let yw := blockWord pm ⟨8 * step.val + 2 * L.val + 1, by omega⟩
      (∀ j, (sIn.aIn j).toNat < 256) → (∀ j, (sIn.bIn j).toNat < 256) →
      (∀ j, (sIn.cIn j).toNat < 256) → (∀ j, (sIn.dIn j).toNat < 256) →
      ValidGCallRow (W gG) sIn
        (fun j => (sIn.aIn j).toNat) (fun j => (sIn.bIn j).toNat)
        (fun j => (sIn.cIn j).toNat) (fun j => (sIn.dIn j).toNat)
        (fun j => (gA2 (W gG) j).toNat) (fun j => (gB2 (W gG) j).toNat)
        (fun j => (gC2 (W gG) j).toNat) (fun j => (gD2 (W gG) j).toNat)
        (u64Lo32 xw) (u64Hi32 xw) (u64Lo32 yw) (u64Hi32 yw) := by
    intro r step L
    dsimp only
    intro haI hbI hcI hdI
    let k := 2 * r.val + 1 + step.val
    let gG : Fin (2 ^ (m - 2)) := ⟨macroIdx (hCur.toNat + k) L.val, hIdxLt k (by omega) L⟩
    have hsg : selG (W gG) = 1 := by rw [← hTraceW k (by omega) L]; exact hAllG k (by omega) (by omega) L
    have hsInEq : traceShiftIn W gG = shiftInAt (traceToNat W) (hCur.toNat + k) L.val := by
      unfold traceShiftIn
      have hd : gG.val / 4 = hCur.toNat + k := by dsimp [gG, macroIdx]; omega
      have hm' : gG.val % 4 = L.val := by dsimp [gG, macroIdx]; omega
      rw [hd, hm']
    have hgx := hG_xors k (by omega) (by omega) L
    have hms := hMsg r step L
    dsimp only at hms
    rw [show 2 * r.val + 1 + step.val = k from rfl, hTraceW k (by omega) L] at hms
    classical
    let hC := hgx.2.2.2.2
    let cLo1 := Classical.choose hC
    let hC1 := Classical.choose_spec hC
    let cHi1 := Classical.choose hC1
    let hC2 := Classical.choose_spec hC1
    let cLo3 := Classical.choose hC2
    let hC3 := Classical.choose_spec hC2
    let cHi3 := Classical.choose hC3
    have ⟨hc1, hc2, hc3, hc4, he1, he2, he3, he4⟩ := Classical.choose_spec hC3
    have huHi : ∀ u : UInt64, u64Hi32 u < 2 ^ 32 := fun u => by
      unfold u64Hi32; have h := u.toNat_lt; change u.toNat < 2 ^ 64 at h; omega
    exact
      { sel_g := hsg
        air_zero := by rw [← hsInEq]; exact (T.hGRes gG hsg).2
        h_aIn := hIsBW _ haI
        h_bIn := hIsBW _ hbI
        h_cIn := hIsBW _ hcI
        h_dIn := hIsBW _ hdI
        h_a2 := hIsBW _ fun j => by rw [← hTraceW k (by omega) L]; exact ha2_lt ⟨k, by omega⟩ L j
        h_b2 := hIsBW _ fun j => by rw [← hTraceW k (by omega) L]; exact hb2_lt ⟨k, by omega⟩ L j
        h_c2 := hIsBW _ fun j => by rw [← hTraceW k (by omega) L]; exact hc2_lt ⟨k, by omega⟩ L j
        h_d2 := hIsBW _ fun j => by rw [← hTraceW k (by omega) L]; exact hd2_lt ⟨k, by omega⟩ L j
        h_xLo := ⟨Nat.mod_lt _ (by decide), by rw [hms.1, toZMod_ofNat]⟩
        h_xHi := ⟨huHi _, by rw [hms.2.1, toZMod_ofNat]⟩
        h_yLo := ⟨Nat.mod_lt _ (by decide), by rw [hms.2.2.1, toZMod_ofNat]⟩
        h_yHi := ⟨huHi _, by rw [hms.2.2.2, toZMod_ofNat]⟩
        a1 := fun j => (gA1 (W gG) j).toNat
        d1 := fun j => (gD1 (W gG) j).toNat
        c1 := fun j => (gC1 (W gG) j).toNat
        b1 := fun j => (gB1 (W gG) j).toNat
        h_a1 := hIsBW _ fun j => (hgx.1 j).2.1
        h_d1 := hIsBW _ fun j => (hgx.2.2.1 j).1
        h_c1 := hIsBW _ fun j => (hgx.2.1 j).2.1
        h_b1 := hIsBW _ fun j => (hgx.2.2.2.1 j).1
        h_xor1 := fun j => (hgx.1 j).2.2.2
        h_xor2 := fun j => (hgx.2.1 j).2.2.2
        h_xor3 := fun j => (hgx.2.2.1 j).2.2.2
        h_xor4 := fun j => by
          have h4 := (hgx.2.2.2.1 j).2.2
          have hz := congrArg (fun n : ℕ => (n : GoldilocksField)) h4
          rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val,
              Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_sub,
              Goldilocks.toZMod_mul, toZMod_ofNat] at hz
          simpa using hz
        cLo1 := cLo1, cHi1 := cHi1, cLo3 := cLo3, cHi3 := cHi3
        h_cLo1 := ⟨hc1, by rw [he1, toZMod_ofNat]⟩
        h_cHi1 := ⟨hc2, by rw [he2, toZMod_ofNat]⟩
        h_cLo3 := ⟨hc3, by rw [he3, toZMod_ofNat]⟩
        h_cHi3 := ⟨hc4, by rw [he4, toZMod_ofNat]⟩ }
  -- Assemble `ValidBlake2bCompression`!
  let hv : ValidBlake2bCompression (traceToNat W) hCur.toNat hIn
      (packTableBlock (packTableOfTrace W (fun g => T.isSM g 0)) hCur.toNat)
      tLoNat (decide (f0Nat = 1)) (b2TableOfTrace W hCur.toNat) :=
    { hInit_even := heven
      tLo_lt := htLoNatLt
      a2Bytes := fun k L j => (gA2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat
      b2Bytes := fun k L j => (gB2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat
      c2Bytes := fun k L j => (gC2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat
      d2Bytes := fun k L j => (gD2 (traceToNat W (macroIdx (hCur.toNat + k.val) L.val)) j).toNat
      h_a2_bind := fun k L => hIsBW _ (ha2_lt k L)
      h_b2_bind := fun k L => hIsBW _ (hb2_lt k L)
      h_c2_bind := fun k L => hIsBW _ (hc2_lt k L)
      h_d2_bind := fun k L => hIsBW _ (hd2_lt k L)
      h_init_a2 := fun L => by
        rw [Fin.val_zero, hTraceW 0 (by decide) L]
        have hW0 := hTraceW 0 (by decide) L
        exact hBytesOfDigest _ _ (fun j => by rw [← hW0]; exact ha2_lt 0 L j)
          (by simpa [Nat.add_zero] using (hBI_props L).2.2.2.1)
          (by simpa [Nat.add_zero] using (hBI_props L).2.2.2.2.1)
      h_init_b2 := fun L => by
        rw [Fin.val_zero, hTraceW 0 (by decide) L]
        have hW0 := hTraceW 0 (by decide) L
        exact hBytesOfDigest _ _ (fun j => by rw [← hW0]; exact hb2_lt 0 L j)
          (by simpa [Nat.add_zero] using (hBI_props L).2.2.2.2.2.1)
          (by simpa [Nat.add_zero] using (hBI_props L).2.2.2.2.2.2)
      h_init_c2 := fun L => by simpa using (hInitIv L).1
      h_init_d2_0 := by simpa using (hInitIv 0).2.1 rfl
      h_init_d2_1 := by simpa using (hInitIv 1).2.2.1 rfl
      h_init_d2_2 := by simpa using (hInitIv 2).2.2.2.1 rfl
      h_init_d2_3 := by
        have h3 := (hInitIv 3).2.2.2.2 rfl
        simpa [decide_eq_true_eq] using h3
      h_col_step := fun r L => by
        have hodd : (hCur.toNat + (2 * r.val + 1)) % 2 = 1 := by omega
        have hsh := hShiftOdd (hCur.toNat + (2 * r.val + 1)) L hodd
        have hsub : hCur.toNat + (2 * r.val + 1) - 1 = hCur.toNat + 2 * r.val := by omega
        have hxor4 : L.val ^^^ 2 < 4 := by fin_cases L <;> decide
        have hg := hMkGCall r 0 L
          (by simp only [Fin.val_zero, Nat.add_zero]; rw [hsh, hsub]; exact ha2_lt ⟨2 * r.val, by omega⟩ L)
          (by simp only [Fin.val_zero, Nat.add_zero]; rw [hsh, hsub]; exact hb2_lt ⟨2 * r.val, by omega⟩ ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
          (by simp only [Fin.val_zero, Nat.add_zero]; rw [hsh, hsub]; exact hc2_lt ⟨2 * r.val, by omega⟩ ⟨L.val ^^^ 2, hxor4⟩)
          (by simp only [Fin.val_zero, Nat.add_zero]; rw [hsh, hsub]; exact hd2_lt ⟨2 * r.val, by omega⟩ ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
        dsimp only at hg ⊢
        simp only [Fin.val_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hg
        rw [hTraceW (2 * r.val + 1) (by omega) L]
        have haE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 1)) L.val).aIn j).toNat) =
            (fun j => (gA2 (traceToNat W (macroIdx (hCur.toNat + 2 * r.val) L.val)) j).toNat) := by
          rw [hsh, hsub]
        have hbE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 1)) L.val).bIn j).toNat) =
            (fun j => (gB2 (traceToNat W (macroIdx (hCur.toNat + 2 * r.val) ((L.val + 3) % 4))) j).toNat) := by
          rw [hsh, hsub]
        have hcE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 1)) L.val).cIn j).toNat) =
            (fun j => (gC2 (traceToNat W (macroIdx (hCur.toNat + 2 * r.val) (L.val ^^^ 2))) j).toNat) := by
          rw [hsh, hsub]
        have hdE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 1)) L.val).dIn j).toNat) =
            (fun j => (gD2 (traceToNat W (macroIdx (hCur.toNat + 2 * r.val) ((L.val + 1) % 4))) j).toNat) := by
          rw [hsh, hsub]
        rw [haE, hbE, hcE, hdE] at hg
        exact hg
      h_diag_step := fun r L => by
        have hev : (hCur.toNat + (2 * r.val + 2)) % 2 = 0 := by omega
        have hsh := hShiftEven (hCur.toNat + (2 * r.val + 2)) L (by omega) hev
        have hsub : hCur.toNat + (2 * r.val + 2) - 1 = hCur.toNat + (2 * r.val + 1) := by omega
        have h2e : 2 * r.val + 1 + 1 = 2 * r.val + 2 := by omega
        have hxor4 : L.val ^^^ 2 < 4 := by fin_cases L <;> decide
        have hg := hMkGCall r 1 L
          (by simp only [Fin.val_one, h2e]; rw [hsh, hsub]; exact ha2_lt ⟨2 * r.val + 1, by omega⟩ L)
          (by simp only [Fin.val_one, h2e]; rw [hsh, hsub]; exact hb2_lt ⟨2 * r.val + 1, by omega⟩ ⟨(L.val + 1) % 4, Nat.mod_lt _ (by decide)⟩)
          (by simp only [Fin.val_one, h2e]; rw [hsh, hsub]; exact hc2_lt ⟨2 * r.val + 1, by omega⟩ ⟨L.val ^^^ 2, hxor4⟩)
          (by simp only [Fin.val_one, h2e]; rw [hsh, hsub]; exact hd2_lt ⟨2 * r.val + 1, by omega⟩ ⟨(L.val + 3) % 4, Nat.mod_lt _ (by decide)⟩)
        dsimp only at hg ⊢
        simp only [Fin.val_one, h2e, Nat.mul_one] at hg
        rw [hTraceW (2 * r.val + 2) (by omega) L]
        have haE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 2)) L.val).aIn j).toNat) =
            (fun j => (gA2 (traceToNat W (macroIdx (hCur.toNat + (2 * r.val + 1)) L.val)) j).toNat) := by
          rw [hsh, hsub]
        have hbE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 2)) L.val).bIn j).toNat) =
            (fun j => (gB2 (traceToNat W (macroIdx (hCur.toNat + (2 * r.val + 1)) ((L.val + 1) % 4))) j).toNat) := by
          rw [hsh, hsub]
        have hcE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 2)) L.val).cIn j).toNat) =
            (fun j => (gC2 (traceToNat W (macroIdx (hCur.toNat + (2 * r.val + 1)) (L.val ^^^ 2))) j).toNat) := by
          rw [hsh, hsub]
        have hdE : (fun j => ((shiftInAt (traceToNat W) (hCur.toNat + (2 * r.val + 2)) L.val).dIn j).toNat) =
            (fun j => (gD2 (traceToNat W (macroIdx (hCur.toNat + (2 * r.val + 1)) ((L.val + 3) % 4))) j).toNat) := by
          rw [hsh, hsub]
        rw [haE, hbE, hcE, hdE] at hg
        exact hg
      t0Bytes := fun L j => (b2FinT0 (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat
      t1Bytes := fun L j => (b2FinT1 (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat
      hInLoBytes := fun L j => (b2FinHInLo (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat
      hInHiBytes := fun L j => (b2FinHInHi (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat
      hOutLoBytes := fun L j => (b2FinHOutLo (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat
      hOutHiBytes := fun L j => (b2FinHOutHi (W ⟨macroIdx (hCur.toNat + 25) L.val, hIdxLt 25 (le_refl 25) L⟩) j).toNat
      h_fin_bytes := fun L =>
        ⟨fun j => (hBF_xors L).1 j |>.2.2.1, fun j => (hBF_xors L).2.1 j |>.2.2.1,
         fun j => (hBF_xors L).2.2.1 j |>.1, fun j => (hBF_xors L).2.2.2 j |>.1,
         fun j => (hBF_xors L).2.2.1 j |>.2.1, fun j => (hBF_xors L).2.2.2 j |>.2.1⟩
      h_fin_carry := hFinCarry
      h_fin_xor := fun L j => by
        have hodd : (hCur.toNat + 25) % 2 = 1 := by omega
        have hsh := hShiftOdd (hCur.toNat + 25) L hodd
        have hsub : hCur.toNat + 25 - 1 = hCur.toNat + 24 := by omega
        have h1 := (hBF_xors L).1 j |>.2.2.2
        have h2 := (hBF_xors L).2.1 j |>.2.2.2
        have h3 := (hBF_xors L).2.2.1 j |>.2.2
        have h4 := (hBF_xors L).2.2.2 j |>.2.2
        rw [hsh, hsub] at h1 h2
        exact ⟨h1, h2, h3, h4⟩
      h_fin_out := fun L => by
        have hmodP : hCur.toNat % Goldilocks.order = hCur.toNat := Nat.mod_eq_of_lt (by omega)
        have h0 : macroIdx (hCur.toNat + 25) 0 < 2 ^ (m - 2) := hIdxLt 25 (le_refl 25) 0
        have h1 : macroIdx (hCur.toNat + 25) 1 < 2 ^ (m - 2) := hIdxLt 25 (le_refl 25) 1
        have h2 : macroIdx (hCur.toNat + 25) 2 < 2 ^ (m - 2) := hIdxLt 25 (le_refl 25) 2
        have h3 : macroIdx (hCur.toNat + 25) 3 < 2 ^ (m - 2) := hIdxLt 25 (le_refl 25) 3
        fin_cases L
        · dsimp only [b2TableOfTrace, digestWord]; simp only [hmodP, h0, ↓reduceDIte, and_self]
        · dsimp only [b2TableOfTrace, digestWord]; simp only [hmodP, h1, ↓reduceDIte, and_self]
        · dsimp only [b2TableOfTrace, digestWord]; simp only [hmodP, h2, ↓reduceDIte, and_self]
        · dsimp only [b2TableOfTrace, digestWord]; simp only [hmodP, h3, ↓reduceDIte, and_self] }
  have hcomp := blake2b512Air_refines_compress hv
  rw [htLoToNat, hf0BoolEq]
  exact ⟨h25, htLoNatLt, hcomp⟩

/-! ## Axiom Audit Fences -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.SharedBlake2bTrace.u64Pack_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SharedBlake2bTrace.u64Pack_exact

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.SharedBlake2bTrace.b2In_implies_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SharedBlake2bTrace.b2In_implies_compress

end Cryptix.CertiWHIR.Exec.TraceExtract
