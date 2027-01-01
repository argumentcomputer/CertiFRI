import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusRpc
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag.ChainBytes

/-!
# Boundary 1, Stage 1F-c (Part 2): `SharedAuthTrace` — Zero-Circularity ROM/DAG Chain & `TAG_PUB_IO` Isolation
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open BusAuthDagInternal
open Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 2. `SharedAuthTrace`: Zero-Circularity ROM/DAG Chain & `TAG_PUB_IO` Isolation -/

/-- Shared ROM/DAG hash-chain & `TAG_PUB_IO` authentication bundle instantiated by BOTH
`CoreChipAir` v2 (`s_Rom`) and `WhirVerAir` (`s_DagAuth`). -/
structure SharedAuthTrace (m : ℕ) (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem) (pubItems : List GlBusItem)
    (pubIo : PubIoMap) (targetBytes : ByteArray) (targetDigest : Digest64) (K : ℕ) where
  b2 : SharedBlake2bTrace m W rowItems pubItems
  hK_ge : 1 ≤ K
  hK_lt : 8 * K < pcHaltSentinel
  htargetSz : targetBytes.size = 128 * K
  htargetDig : targetDigest =
    Blake2b.hashWithInit Blake2bDomain.whirTranscriptInit.initState targetBytes
  isAuthRow : Fin (2 ^ (m - 2)) → Prop
  isDChain  : Fin (2 ^ (m - 2)) → Prop
  isDPub    : Fin (2 ^ (m - 2)) → Prop
  hAuthRow  : ∀ g, isAuthRow g →
    (W g 0 0).toNat < 65536 ∧ (W g 0 5).toNat < 8 ∧
    W g 0 0 = Goldilocks.ofNat 8 * W g 0 4 + W g 0 5 ∧
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomChain)) =
      [(-1, tagRomChain, [W g 0 0]), (1, tagRomChain, [W g 0 0 + 1])] ∧
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) =
      [(1, tagRomBlkAuth, [W g 0 3, W g 0 4])]
  hDChain   : ∀ g, isDChain g →
    rowItems g = dChainBusItems (W g) ∧
    ∃ selDc, selDc = 1 ∧ ∀ r ∈ dChainResidualsWith selDc (W g), r = Goldilocks.zero
  hDPub     : ∀ g, isDPub g → rowItems g = dPubBusItems (W g)
  hDisjAuthChain : ∀ g, ¬ (isAuthRow g ∧ isDChain g)
  hDisjAuthPub   : ∀ g, ¬ (isAuthRow g ∧ isDPub g)
  hDisjChainPub  : ∀ g, ¬ (isDChain g ∧ isDPub g)
  -- Exact per-row tag filters outside their owning modes
  hRomChainOther : ∀ g, ¬ isAuthRow g →
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomChain)) = []
  hRomBlkOther : ∀ g, ¬ isAuthRow g → ¬ isDChain g →
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) = []
  hRomHashOther : ∀ g, ¬ isDChain g → ¬ isDPub g →
    (rowItems g).filter (fun it => decide (it.2.1 = tagRomHashChain)) = []
  hPubIoOther : ∀ g, ¬ isDPub g → ∀ it ∈ rowItems g, it.2.1 = tagPubIo → it.1 = 0 ∨ it.1 = 1
  -- Exact `pubItems` projections on `tagRomChain`, `tagRomBlkAuth`, `tagRomHashChain`, `tagPubIo`
  hPubRomChain : pubItems.filter (fun it => decide (it.2.1 = tagRomChain)) =
    [(1, tagRomChain, [0]), (-1, tagRomChain, [Goldilocks.ofNat (8 * K)])]
  hPubNoRomBlk : ∀ it ∈ pubItems, it.2.1 ≠ tagRomBlkAuth
  hPubNoRomHash : ∀ it ∈ pubItems, it.2.1 ≠ tagRomHashChain
  hPubIoItems :
    (∀ it ∈ pubItems, it.2.1 = tagPubIo → it.1 = -1) ∧
    (∀ k : Fin 4,
      let (lo0, hi0, lo1, hi1) := digest64PairLimbs targetDigest k.val
      pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) =
        [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val), lo0, hi0, lo1, hi1])]) ∧
    (pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) =
      [(-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0])]) ∧
    (∀ idx v0 v1 v2 v3 : Goldilocks,
      (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ pubItems →
      (∀ k : Fin 5, idx ≠ Goldilocks.ofNat (romIoBaseFixed + k.val)) →
      pubIo idx.toNat = some (v0, v1, v2, v3))

namespace SharedAuthTrace

variable {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
  {rowItems : Fin (2 ^ (m - 2)) → List GlBusItem} {pubItems : List GlBusItem}
  {pubIo : PubIoMap} {targetBytes : ByteArray} {targetDigest : Digest64} {K : ℕ}

private theorem eight_mul_bus_lt (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K) :
    8 * ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length < Goldilocks.order := by
  have hlen : ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).length ≤
      35 * 2 ^ (m - 2) + 64 := by
    rw [List.length_append]
    have h1 : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.flatMap rowItems).length ≤ 35 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := A.b2.hlenRow a; omega
    have htr := h1 (List.finRange (2 ^ (m - 2)))
    rw [List.length_finRange] at htr
    have hp := A.b2.hlenPub; omega
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
  unfold Goldilocks.order; omega

private theorem dChain_romBlk_flags (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {g : Fin (2 ^ (m - 2))} (hg : A.isDChain g) :
    (W g 2 1 = 0 ∨ W g 2 1 = 1) ∧ (W g 2 4 = 0 ∨ W g 2 4 = 1) ∧
    (W g 2 5 = 0 ∨ W g 2 5 = 1) ∧ (W g 2 6 = 0 ∨ W g 2 6 = 1) ∧
    (W g 2 7 = 0 ∨ W g 2 7 = 1) ∧ (W g 2 13 = 0 ∨ W g 2 13 = 1) ∧
    (W g 2 14 = 0 ∨ W g 2 14 = 1) ∧
    (W g 2 6 = 0 → W g 2 14 = 0) := by
  obtain ⟨_, selDc, hsDc, hres⟩ := A.hDChain g hg
  have hfl := CoreAirBusCtx.dChain_flags_bool hsDc hres
  refine ⟨hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2.1, hfl.2.2.2.2.2.2, ?_⟩
  intro h60
  have hr : selDc * W g 2 14 * ((1 : Goldilocks) - W g 2 6) = Goldilocks.zero :=
    hres _ (by
      unfold dChainResidualsWith
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hmul : W g 2 14 * ((1 : Goldilocks) - W g 2 6) = Goldilocks.zero :=
    gl_mul_eq_zero_of_one hsDc (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hr
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))
  rw [h60] at hmul
  have h10 : (1 : Goldilocks) - 0 = 1 := by decide
  rw [h10] at hmul
  exact toZMod_injective (by
    have hz := congrArg Goldilocks.toZMod hmul
    simpa [Goldilocks.toZMod_mul, Goldilocks.toZMod_one, Goldilocks.toZMod_zero, gl_toZMod_zero] using hz)

/-- **Step 1 (`TAG_ROM_CHAIN`):** Every `idx < 8 * K` has a UNIQUE `isAuthRow` row `g` with
`(W g 0 0).toNat = idx`, and ZERO `isAuthRow` rows have `(W g 0 0).toNat ≥ 8 * K`. -/
theorem authRow_unique_per_idx (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K) :
    ∀ idx : ℕ,
      let authRows := (List.finRange (2 ^ (m - 2))).filter fun g =>
        by classical exact decide (A.isAuthRow g ∧ (W g 0 0).toNat = idx)
      authRows.length = if idx < 8 * K then 1 else 0 := by
  classical
  let gs := (List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g)
  let edges : List (ℕ × ℕ) := gs.map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)
  have hstep : ∀ e ∈ edges, e.2 = e.1 + 1 := by
    intro e he; rcases List.mem_map.mp he with ⟨g, _, rfl⟩; rfl
  have hnet : ∀ x : ℕ, x < Goldilocks.order →
      edgeNetFlow edges x =
        if x = 0 then (1 : ℤ) else if x = 8 * K then -1 else 0 := fun x hxLt => by
    have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems),
        it.2.1 = tagRomChain → it.2.2 = [Goldilocks.ofNat x] →
        it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
      intro it hit htag _
      rcases List.mem_append.mp hit with htr | hpub
      · rcases List.mem_flatMap.mp htr with ⟨g, _, hg⟩
        have hmemF : it ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomChain)) :=
          List.mem_filter.mpr ⟨hg, decide_eq_true htag⟩
        by_cases ha : A.isAuthRow g
        · rw [(A.hAuthRow g ha).2.2.2.1] at hmemF
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemF
          rcases hmemF with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · rw [A.hRomChainOther g ha] at hmemF; cases hmemF
      · have hmemF : it ∈ pubItems.filter (fun i => decide (i.2.1 = tagRomChain)) :=
          List.mem_filter.mpr ⟨hpub, decide_eq_true htag⟩
        rw [A.hPubRomChain] at hmemF
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemF
        rcases hmemF with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
      tagRomChain (by decide) [Goldilocks.ofNat x] rfl hunit
    rw [glNetFlowInt_append] at h0
    -- Compute `glNetFlowInt pubItems` at `x`:
    have hpubVal : glNetFlowInt pubItems tagRomChain [Goldilocks.ofNat x] =
        if x = 0 then (1 : ℤ) else if x = 8 * K then -1 else 0 := by
      rw [glNetFlowInt_filter_tag, A.hPubRomChain]
      have hKltOrd : 8 * K < Goldilocks.order := by
        have := A.hK_lt; unfold pcHaltSentinel Goldilocks.order at *; omega
      have h0ltOrd : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
      have h8Kne0 : (8 * K : ℕ) ≠ 0 := by have := A.hK_ge; omega
      have hx0 : (0 : Goldilocks) = Goldilocks.ofNat x ↔ x = 0 := by
        constructor
        · intro h; exact (gl_ofNat_inj_of_lt h0ltOrd hxLt h).symm
        · intro h; subst h; rfl
      have hxK : Goldilocks.ofNat (8 * K) = Goldilocks.ofNat x ↔ x = 8 * K := by
        constructor
        · intro h; exact (gl_ofNat_inj_of_lt hKltOrd hxLt h).symm
        · intro h; subst h; rfl
      have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := rfl
      unfold glNetFlowInt
      by_cases h1 : x = 0
      · subst h1
        have hne : Goldilocks.ofNat (8 * K) ≠ Goldilocks.ofNat 0 := fun h =>
          h8Kne0 (gl_ofNat_inj_of_lt hKltOrd h0ltOrd h)
        simp [h0eq, hne, glSignInt_one]
      · by_cases h2 : x = 8 * K
        · subst h2
          have hne : (0 : Goldilocks) ≠ Goldilocks.ofNat (8 * K) := fun h =>
            h8Kne0 (gl_ofNat_inj_of_lt h0ltOrd hKltOrd h).symm
          simp [h1, hne, glSignInt_neg_one]
        · have hne1 : (0 : Goldilocks) ≠ Goldilocks.ofNat x := fun h => h1 (hx0.mp h)
          have hne2 : Goldilocks.ofNat (8 * K) ≠ Goldilocks.ofNat x := fun h => h2 (hxK.mp h)
          simp [h1, h2, hne1, hne2]
    -- Compute `glNetFlowInt traceBus` = `- edgeNetFlow edges x`:
    have htrVal : glNetFlowInt ((List.finRange (2 ^ (m - 2))).flatMap rowItems) tagRomChain [Goldilocks.ofNat x] =
        - edgeNetFlow edges x := by
      rw [glNetFlowInt_flatMap]
      have hrow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (rowItems g) tagRomChain [Goldilocks.ofNat x] =
          if A.isAuthRow g then
            (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
            (if (W g 0 0).toNat = x then (1 : ℤ) else 0)
          else 0 := fun g => by
        rw [glNetFlowInt_filter_tag]
        by_cases ha : A.isAuthRow g
        · have hA := A.hAuthRow g ha
          rw [hA.2.2.2.1]
          simp only [ha, ↓reduceIte]
          have hlt65 : (W g 0 0).toNat < 65536 := hA.1
          have hltOrd1 : (W g 0 0).toNat < Goldilocks.order := by unfold Goldilocks.order; omega
          have hltOrd2 : (W g 0 0).toNat + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
          have h1eq : W g 0 0 = Goldilocks.ofNat x ↔ (W g 0 0).toNat = x := by
            constructor
            · intro h; rw [← gl_toNat_ofNat_self (W g 0 0)] at h; exact gl_ofNat_inj_of_lt hltOrd1 hxLt h
            · intro h; rw [← h, gl_toNat_ofNat_self]
          have h2eq : W g 0 0 + 1 = Goldilocks.ofNat x ↔ (W g 0 0).toNat + 1 = x := by
            have hadd : W g 0 0 + 1 = Goldilocks.ofNat ((W g 0 0).toNat + 1) := toZMod_injective (by
              rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat,
                  gl_toNat_eq_toZMod_val, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val])
            rw [hadd]
            exact ⟨fun h => gl_ofNat_inj_of_lt hltOrd2 hxLt h, fun h => by rw [h]⟩
          unfold glNetFlowInt
          by_cases c1 : (W g 0 0).toNat = x <;> by_cases c2 : (W g 0 0).toNat + 1 = x
          · omega
          · have e1 := h1eq.mpr c1
            have e2 : Goldilocks.ofNat x + 1 ≠ Goldilocks.ofNat x := fun h => c2 (h2eq.mp (by rwa [e1]))
            have hto : (Goldilocks.ofNat x).toNat = x := gl_ofNat_toNat_eq_of_lt hxLt
            simp [e1, e2, hto, glSignInt_neg_one]
          · have e1 : W g 0 0 ≠ Goldilocks.ofNat x := fun h => c1 (h1eq.mp h)
            have e2 := h2eq.mpr c2
            simp [c1, c2, e1, e2, glSignInt_one]
          · have e1 : W g 0 0 ≠ Goldilocks.ofNat x := fun h => c1 (h1eq.mp h)
            have e2 : W g 0 0 + 1 ≠ Goldilocks.ofNat x := fun h => c2 (h2eq.mp h)
            simp [c1, c2, e1, e2]
        · rw [A.hRomChainOther g ha]; simp [ha, glNetFlowInt]
      have hmap : ((List.finRange (2 ^ (m - 2))).map fun g =>
            glNetFlowInt (rowItems g) tagRomChain [Goldilocks.ofNat x]).sum =
          (gs.map fun g =>
            (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
            (if (W g 0 0).toNat = x then (1 : ℤ) else 0)).sum := by
        have haux : ∀ l : List (Fin (2 ^ (m - 2))),
            (l.map fun g => glNetFlowInt (rowItems g) tagRomChain [Goldilocks.ofNat x]).sum =
            ((l.filter fun g => decide (A.isAuthRow g)).map fun g =>
              (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
              (if (W g 0 0).toNat = x then (1 : ℤ) else 0)).sum := fun l => by
          induction l with
          | nil => simp
          | cons g tl ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, hrow g]
            by_cases ha : A.isAuthRow g <;> simp [ha, ih]
        exact haux (List.finRange (2 ^ (m - 2)))
      rw [hmap]
      unfold edgeNetFlow
      have hsum_sub : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.map fun g =>
            (if (W g 0 0).toNat + 1 = x then (1 : ℤ) else 0) -
            (if (W g 0 0).toNat = x then (1 : ℤ) else 0)).sum =
          ((l.map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)).filter fun e => decide (e.2 = x)).length -
          ((l.map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)).filter fun e => decide (e.1 = x)).length := by
        intro l
        induction l with
        | nil => simp
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases c1 : (W g 0 0).toNat + 1 = x <;> by_cases c2 : (W g 0 0).toNat = x
          · omega
          · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
                decide_eq_true c1, decide_eq_false c2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2),
                decide_eq_false c1, decide_eq_true c2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2),
                decide_eq_false c1, decide_eq_false c2]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
      rw [hsum_sub gs]; dsimp only [edges]; omega
    rw [htrVal, hpubVal] at h0
    omega
  have hnetAll : ∀ x : ℕ,
      edgeNetFlow edges x = if x = 0 then (1 : ℤ) else if x = 8 * K then -1 else 0 := fun x => by
    by_cases hlt : x < Goldilocks.order
    · exact hnet x hlt
    · have hge : 65537 ≤ x := by unfold Goldilocks.order at hlt; omega
      have hne0 : x ≠ 0 := by omega
      have hneK : x ≠ 8 * K := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
      simp only [hne0, hneK, ↓reduceIte]
      unfold edgeNetFlow
      have h1 : (edges.filter fun e => decide (e.1 = x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have hlt65 := (A.hAuthRow g (of_decide_eq_true (List.mem_filter.mp hg).2)).1
        simp; omega
      have h2 : (edges.filter fun e => decide (e.2 = x)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have hlt65 := (A.hAuthRow g (of_decide_eq_true (List.mem_filter.mp hg).2)).1
        simp; omega
      rw [h1, h2]; rfl
  have hchain := dag_flow_unique_chain (edges := edges) (N := 8 * K)
    (by have := A.hK_ge; omega) hstep
    (by simpa using hnetAll 0)
    (by have hne : (8 * K : ℕ) ≠ 0 := by have := A.hK_ge; omega
        simpa [hne] using hnetAll (8 * K))
    (fun x hx0 hxK => by simpa [hx0, hxK] using hnetAll x)
  intro idx
  have hlenEq :
      ((List.finRange (2 ^ (m - 2))).filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = idx)).length =
      (edges.filter fun e => decide (e.1 = idx)).length := by
    have h1 : (edges.filter fun e => decide (e.1 = idx)).length =
        (gs.filter fun g => decide ((W g 0 0).toNat = idx)).length := by
      simp only [edges, List.filter_map, List.length_map]; rfl
    rw [h1]
    simp only [gs, List.filter_filter]
    congr 1
    refine List.filter_congr fun g _ => ?_
    by_cases ha : A.isAuthRow g <;> by_cases hi : (W g 0 0).toNat = idx <;> simp [ha, hi]
  dsimp only
  rw [hlenEq, hchain idx]

theorem authRow_idx_lt (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {g : Fin (2 ^ (m - 2))} (hg : A.isAuthRow g) :
    (W g 0 0).toNat < 8 * K := by
  classical
  have h := A.authRow_unique_per_idx (W g 0 0).toNat
  dsimp only at h
  have hmem : g ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
      decide (A.isAuthRow g' ∧ (W g' 0 0).toNat = (W g 0 0).toNat) :=
    List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨hg, rfl⟩⟩
  have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
      decide (A.isAuthRow g' ∧ (W g' 0 0).toNat = (W g 0 0).toNat)).length :=
    List.length_pos_of_mem hmem
  by_contra hge
  simp only [hge, ↓reduceIte] at h
  omega

/-- Exact `TAG_ROM_BLK_AUTH` count identity: at EVERY `(hBlk, blk)`, the number of matching
`isAuthRow` rows equals `8` times the number of matching `isDChain(isRomBlk = 1)` rows! -/
theorem romBlkAuth_count_eq (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    (hBlk blk : Goldilocks) :
    let authCnt := ((List.finRange (2 ^ (m - 2))).filter fun g =>
      by classical exact decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length
    let chainCnt := ((List.finRange (2 ^ (m - 2))).filter fun g =>
      by classical exact decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length
    authCnt = 8 * chainCnt := by
  classical
  let bus := (List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems
  have hsum0 := glBus_sum_zero_at A.b2.hwt A.b2.hbal tagRomBlkAuth (by decide) [hBlk, blk] rfl
  let filt := bus.filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])
  have hfilt_eq : filt = (List.finRange (2 ^ (m - 2))).flatMap fun g =>
      (rowItems g).filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk]) := by
    simp only [filt, bus, List.filter_append, filter_flatMap_eq]
    have hpub0 : pubItems.filter (fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])) = [] := by
      rw [List.filter_eq_nil_iff]
      intro it hit; simp [A.hPubNoRomBlk it hit]
    rw [hpub0, List.append_nil]
  have hrowF : ∀ g : Fin (2 ^ (m - 2)),
      (((rowItems g).filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])).map
        fun it => it.1.toZMod).sum =
      (if A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk then (1 : GoldilocksField) else 0) -
      (if A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk then (8 : GoldilocksField) else 0) := fun g => by
    have hft : (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])) =
        ((rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth))).filter
          (fun it => decide (it.2.2 = [hBlk, blk])) := by
      rw [List.filter_filter]
      refine List.filter_congr fun it _ => by
        by_cases h1 : it.2.1 = tagRomBlkAuth <;> by_cases h2 : it.2.2 = [hBlk, blk] <;> simp [h1, h2]
    rw [hft]
    by_cases ha : A.isAuthRow g
    · have hndc : ¬ A.isDChain g := fun hc => A.hDisjAuthChain g ⟨ha, hc⟩
      rw [(A.hAuthRow g ha).2.2.2.2]
      simp only [ha, hndc, false_and, ↓reduceIte, sub_zero, true_and]
      by_cases hm : W g 0 3 = hBlk ∧ W g 0 4 = blk
      · simp [hm, Goldilocks.toZMod_one]
      · have hne : [W g 0 3, W g 0 4] ≠ [hBlk, blk] := by
          intro heq; rcases List.cons.inj heq with ⟨e1, heq⟩; rcases List.cons.inj heq with ⟨e2, _⟩
          exact hm ⟨e1, e2⟩
        simp [hm, hne]
    · by_cases hc : A.isDChain g
      · have hrowDC := (A.hDChain g hc).1
        have hfl6 := (A.dChain_romBlk_flags hc).2.2.2.1
        have hdcFilt : (rowItems g).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) =
            [(-(Goldilocks.ofNat 8) * W g 2 6, tagRomBlkAuth, [W g 2 2, W g 2 12])] := by
          rw [hrowDC]; unfold dChainBusItems; dsimp only
          simp only [List.filter_append, List.filter_cons, List.filter_nil]
          have hfm : ∀ {α : Type} (l : List α) (f : α → List GlBusItem),
              (∀ a ∈ l, ∀ it ∈ f a, it.2.1 ≠ tagRomBlkAuth) →
              (l.flatMap f).filter (fun it => decide (it.2.1 = tagRomBlkAuth)) = [] := by
            intro α l f hf; rw [List.filter_eq_nil_iff]
            intro it hit; rcases List.mem_flatMap.mp hit with ⟨a, ha, hm⟩
            simp [hf a ha it hm]
          rw [hfm (List.finRange 4) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl | rfl <;> (dsimp only; decide)),
              hfm (List.finRange 2) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl | rfl <;> (dsimp only; decide)),
              hfm (List.finRange 2) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl | rfl <;> (dsimp only; decide)),
              hfm (List.finRange 4) _ (fun _ _ it hit => by simp at hit; rcases hit with rfl; dsimp only; decide)]
          simp [tagV7Circ, tagRomHashChain, tagB2Call, tagPackCall, tagRomBlkAuth]
        rw [hdcFilt]
        simp only [ha, hc, false_and, ↓reduceIte, zero_sub, true_and]
        rcases hfl6 with h60 | h61
        · have hne : W g 2 6 ≠ 1 := by rw [h60]; decide
          simp only [hne, false_and, ↓reduceIte, neg_zero]
          by_cases hm : [W g 2 2, W g 2 12] = [hBlk, blk]
          · simp [hm, h60, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero]
          · simp [hm]
        · simp only [h61, true_and]
          by_cases hm : W g 2 2 = hBlk ∧ W g 2 12 = blk
          · simp [hm, Goldilocks.toZMod_mul, Goldilocks.toZMod_neg, Goldilocks.toZMod_one, toZMod_ofNat]
          · have hne : [W g 2 2, W g 2 12] ≠ [hBlk, blk] := by
              intro heq; rcases List.cons.inj heq with ⟨e1, heq⟩; rcases List.cons.inj heq with ⟨e2, _⟩
              exact hm ⟨e1, e2⟩
            simp [hm, hne]
      · rw [A.hRomBlkOther g ha hc]; simp [ha, hc]
  have hsumEq : (filt.map fun it => it.1.toZMod).sum =
      ((((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length : ℕ) : GoldilocksField) -
      (8 : GoldilocksField) *
        ((((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length : ℕ) : GoldilocksField) := by
    rw [hfilt_eq, List.map_flatMap, list_sum_flatMap_zmod]
    have haux : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.map fun g => (((rowItems g).filter fun it => decide (it.2.1 = tagRomBlkAuth ∧ it.2.2 = [hBlk, blk])).map
          fun it => it.1.toZMod).sum).sum =
        (((l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length : ℕ) : GoldilocksField) -
        (8 : GoldilocksField) *
          (((l.filter fun g => decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length : ℕ) : GoldilocksField) := by
      intro l
      induction l with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hrowF g, ih]
        by_cases c1 : A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk <;>
          by_cases c2 : A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk
        · exact absurd ⟨c1.1, c2.1⟩ (A.hDisjAuthChain g)
        · simp [c1, c2]; ring
        · simp [c1, c2]; ring
        · simp [c1, c2]
    exact haux (List.finRange (2 ^ (m - 2)))
  change (filt.map fun it => it.1.toZMod).sum = 0 at hsum0
  rw [hsumEq, sub_eq_zero] at hsum0
  have hcast : (((((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length : ℕ) : GoldilocksField)) =
      (((8 * ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length : ℕ) : GoldilocksField)) := by
    push_cast; exact hsum0
  have hlt1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk)).length < Goldilocks.order := by
    have hle := List.length_filter_le (l := List.finRange (2 ^ (m - 2)))
      (p := fun g => decide (A.isAuthRow g ∧ W g 0 3 = hBlk ∧ W g 0 4 = blk))
    rw [List.length_finRange] at hle
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
    unfold Goldilocks.order; omega
  have hlt2 : 8 * ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk)).length < Goldilocks.order := by
    have hle := List.length_filter_le (l := List.finRange (2 ^ (m - 2)))
      (p := fun g => decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = hBlk ∧ W g 2 12 = blk))
    rw [List.length_finRange] at hle
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
    unfold Goldilocks.order; omega
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv

/-- Helper: every `tagPubIo` bucket has exact count equality `traceBus (+1) = pubItems (-1)`. -/
theorem tagPubIo_count_eq (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    (vals : List Goldilocks) (hlen : vals.length = 5) :
    (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length =
    (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
  have htrKind : ∀ it ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems,
      it.2.1 = tagPubIo → it.1 = 0 ∨ it.1 = 1 := by
    intro it hit htag
    rcases List.mem_flatMap.mp hit with ⟨g, _, hmem⟩
    by_cases hp : A.isDPub g
    · rw [A.hDPub g hp] at hmem; unfold dPubBusItems at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    · exact A.hPubIoOther g hp it hmem htag
  have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
    tagPubIo (by decide) vals hlen (fun it hit htag _ => by
      rcases List.mem_append.mp hit with h1 | h2
      · rcases htrKind it h1 htag with h0 | h1; exact Or.inl h0; exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (A.hPubIoItems.1 it h2 htag)))
  rw [glNetFlowInt_append] at h0
  have htrEq : glNetFlowInt ((List.finRange (2 ^ (m - 2))).flatMap rowItems) tagPubIo vals =
      (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagPubIo → it.1 = 0 ∨ it.1 = 1) →
        glNetFlowInt l tagPubIo vals =
          (l.filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
      intro l
      induction l with
      | nil => intro _; simp [glNetFlowInt]
      | cons a tl ih =>
        intro hall
        have iht := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        unfold glNetFlowInt at iht ⊢
        simp only [List.filter_cons]
        by_cases hm : a.2.1 = tagPubIo ∧ a.2.2 = vals
        · rcases hall a List.mem_cons_self hm.1 with ha0 | ha1
          · have hne : a.1 ≠ 1 := by rw [ha0]; decide
            have hnot1 : ¬ (a.1 = 1 ∧ a.2.1 = tagPubIo ∧ a.2.2 = vals) := fun h => hne h.1
            rw [decide_eq_true hm, decide_eq_false hnot1]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
              ha0, glSignInt_zero, zero_add, iht]
          · have h1 : a.1 = 1 ∧ a.2.1 = tagPubIo ∧ a.2.2 = vals := ⟨ha1, hm.1, hm.2⟩
            rw [decide_eq_true hm, decide_eq_true h1]
            simp only [↓reduceIte, List.map_cons, List.sum_cons, ha1, glSignInt_one,
              List.length_cons, Nat.cast_add, Nat.cast_one, iht]; omega
        · have hnot : ¬ (a.1 = 1 ∧ a.2.1 = tagPubIo ∧ a.2.2 = vals) := fun h => hm ⟨h.2.1, h.2.2⟩
          rw [decide_eq_false hm, decide_eq_false hnot]
          simp only [Bool.false_eq_true, ↓reduceIte, iht]
    exact haux _ htrKind
  have hpubEq : glNetFlowInt pubItems tagPubIo vals =
      - ((pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length : ℤ) := by
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagPubIo → it.1 = -1) →
        glNetFlowInt l tagPubIo vals =
          - ((l.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length : ℤ) := by
      intro l
      induction l with
      | nil => intro _; simp [glNetFlowInt]
      | cons a tl ih =>
        intro hall
        have iht := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        unfold glNetFlowInt at iht ⊢
        simp only [List.filter_cons]
        by_cases hm : a.2.1 = tagPubIo ∧ a.2.2 = vals
        · have ham1 := hall a List.mem_cons_self hm.1
          simp only [hm, and_self, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
            ham1, glSignInt_neg_one, List.length_cons, Nat.cast_add, Nat.cast_one, iht]; omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, iht]
    exact haux pubItems A.hPubIoItems.1
  rw [htrEq, hpubEq] at h0
  omega

/-- Helper: every `d_pub` row is pinned to `W gP 2 2 = K - 1` and `b2Table (W gP 2 1) = targetDigest`! -/
theorem dPub_row_pinned (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {gP : Fin (2 ^ (m - 2))} (hgP : A.isDPub gP) :
    W gP 2 2 = Goldilocks.ofNat (K - 1) ∧
    (∀ k : Fin 4,
      (W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
       W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩) =
      digest64PairLimbs targetDigest k.val) ∧
    b2TableOfTrace W (W gP 2 1).toNat = targetDigest := by
  have hrowP := A.hDPub gP hgP
  have hmemPub : ∀ (vals : List Goldilocks), vals.length = 5 →
      (1, tagPubIo, vals) ∈ dPubBusItems (W gP) →
      (-1, tagPubIo, vals) ∈ pubItems := fun vals hlen hmem => by
    have htrMem : (1, tagPubIo, vals) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
      List.mem_flatMap.mpr ⟨gP, List.mem_finRange gP, hrowP ▸ hmem⟩
    have hpos : 0 < (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨htrMem, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
    rw [A.tagPubIo_count_eq vals hlen] at hpos
    obtain ⟨it, hit⟩ := List.length_pos_iff_exists_mem.mp hpos
    rcases List.mem_filter.mp hit with ⟨hm, hd⟩
    obtain ⟨ht, hv⟩ := of_decide_eq_true hd
    have h1 := A.hPubIoItems.1 it hm ht
    cases it with | mk c rest => cases rest with | mk t vs =>
      dsimp only at h1 ht hv; subst h1; subst ht; subst hv; exact hm
  have hrom4 : Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat 4 =
      Goldilocks.ofNat (romIoBaseFixed + 4) := toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  have hromK : ∀ k : Fin 4, Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat k.val =
      Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k => toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  have hblkLast : W gP 2 2 = Goldilocks.ofNat (K - 1) := by
    have hm := hmemPub [Goldilocks.ofNat (romIoBaseFixed + 4), W gP 2 2, 0, 0, 0] rfl (by
      unfold dPubBusItems; dsimp only; rw [hrom4]
      exact List.mem_append_right _ List.mem_cons_self)
    have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), W gP 2 2, 0, 0, 0]) ∈
        pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨rfl, rfl⟩⟩
    rw [A.hPubIoItems.2.2.1] at hf
    simp only [List.mem_singleton, Prod.mk.injEq] at hf
    rcases List.cons.inj hf.2.2 with ⟨_, hrest⟩
    exact (List.cons.inj hrest).1
  have hpair : ∀ k : Fin 4,
      (W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
       W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩) =
      digest64PairLimbs targetDigest k.val := fun k => by
    have hmemK : (1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val),
        W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
        W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩]) ∈ dPubBusItems (W gP) := by
      unfold dPubBusItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨⟨k.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hp : k.val % 2 = 0
      · left
        have h2 : 2 * (k.val / 2) = k.val := by omega
        simp only [h2, hromK k]
      · right
        have h2 : 2 * (k.val / 2) + 1 = k.val := by omega
        simp only [h2, hromK k]
    have hm := hmemPub _ rfl hmemK
    have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + k.val),
        W gP 0 ⟨4 * k.val, by omega⟩, W gP 0 ⟨4 * k.val + 1, by omega⟩,
        W gP 0 ⟨4 * k.val + 2, by omega⟩, W gP 0 ⟨4 * k.val + 3, by omega⟩]) ∈
        pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧ it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + k.val)))) :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨rfl, rfl⟩⟩
    have hfk := A.hPubIoItems.2.1 k
    dsimp only at hfk
    rw [hfk] at hf
    simp only [List.mem_singleton, Prod.mk.injEq] at hf
    rcases List.cons.inj hf.2.2 with ⟨_, hrest⟩
    rcases List.cons.inj hrest with ⟨e0, hrest⟩
    rcases List.cons.inj hrest with ⟨e1, hrest⟩
    rcases List.cons.inj hrest with ⟨e2, hrest⟩
    rcases List.cons.inj hrest with ⟨e3, _⟩
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  have hdig : b2TableOfTrace W (W gP 2 1).toNat = targetDigest := by
    apply digest64_ext_of_laneLimbs
    intro l
    have hOut := (A.b2.tagB2Out_sound (h := W gP 2 1) (l := Goldilocks.ofNat l.val)
      (lo0 := W gP 0 ⟨2 * l.val, by omega⟩) (hi0 := W gP 0 ⟨2 * l.val + 1, by omega⟩)
      (lo4 := W gP 0 ⟨2 * (4 + l.val), by omega⟩) (hi4 := W gP 0 ⟨2 * (4 + l.val) + 1, by omega⟩)
      (List.mem_flatMap.mpr
      ⟨gP, List.mem_finRange gP, by
        rw [hrowP]; unfold dPubBusItems; dsimp only
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : l.val % 2 = 0
        · left; have h2 : 2 * (l.val / 2) = l.val := by omega
          simp only [h2]
        · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
          simp only [h2]⟩)).2.2.2.2.2.2.2
    rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega)] at hOut
    rw [hOut]
    have hp0 := hpair ⟨0, by decide⟩; have hp1 := hpair ⟨1, by decide⟩
    have hp2 := hpair ⟨2, by decide⟩; have hp3 := hpair ⟨3, by decide⟩
    unfold digest64PairLimbs at hp0 hp1 hp2 hp3
    unfold digest64LaneLimbs
    unfold digest64Words at hp0 hp1 hp2 hp3 ⊢
    change (W gP 0 0, W gP 0 1, W gP 0 2, W gP 0 3) =
      (Goldilocks.ofNat (targetDigest.w0.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w0.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w1.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w1.toNat / 2 ^ 32)) at hp0
    change (W gP 0 4, W gP 0 5, W gP 0 6, W gP 0 7) =
      (Goldilocks.ofNat (targetDigest.w2.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w2.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w3.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w3.toNat / 2 ^ 32)) at hp1
    change (W gP 0 8, W gP 0 9, W gP 0 10, W gP 0 11) =
      (Goldilocks.ofNat (targetDigest.w4.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w4.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w5.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w5.toNat / 2 ^ 32)) at hp2
    change (W gP 0 12, W gP 0 13, W gP 0 14, W gP 0 15) =
      (Goldilocks.ofNat (targetDigest.w6.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w6.toNat / 2 ^ 32),
       Goldilocks.ofNat (targetDigest.w7.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w7.toNat / 2 ^ 32)) at hp3
    simp only [Prod.mk.injEq] at hp0 hp1 hp2 hp3
    fin_cases l
    · change (W gP 0 0, W gP 0 1, W gP 0 8, W gP 0 9) =
        (Goldilocks.ofNat (targetDigest.w0.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w0.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w4.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w4.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp0.1, hp0.2.1, hp2.1, hp2.2.1⟩
    · change (W gP 0 2, W gP 0 3, W gP 0 10, W gP 0 11) =
        (Goldilocks.ofNat (targetDigest.w1.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w1.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w5.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w5.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp0.2.2.1, hp0.2.2.2, hp2.2.2.1, hp2.2.2.2⟩
    · change (W gP 0 4, W gP 0 5, W gP 0 12, W gP 0 13) =
        (Goldilocks.ofNat (targetDigest.w2.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w2.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w6.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w6.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp1.1, hp1.2.1, hp3.1, hp3.2.1⟩
    · change (W gP 0 6, W gP 0 7, W gP 0 14, W gP 0 15) =
        (Goldilocks.ofNat (targetDigest.w3.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w3.toNat / 2 ^ 32),
         Goldilocks.ofNat (targetDigest.w7.toNat % 2 ^ 32), Goldilocks.ofNat (targetDigest.w7.toNat / 2 ^ 32))
      simp only [Prod.mk.injEq]; exact ⟨hp1.2.2.1, hp1.2.2.2, hp3.2.2.1, hp3.2.2.2⟩
  exact ⟨hblkLast, hpair, hdig⟩

/-- Helper: `TAG_ROM_HASH_CHAIN` step lemmas (`f0 = 0` → successor `d_chain`; `f0 = 1` → `d_pub`;
`isFirst = 0` → predecessor `d_chain`). -/
private theorem romHashChain_pos_of_neg
    (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {hCur blk f0 : Goldilocks}
    (hneg : (-1, tagRomHashChain, [hCur, blk, f0]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    (f0 = 0 → ∃ g' : Fin (2 ^ (m - 2)), A.isDChain g' ∧ W g' 2 6 = 1 ∧ W g' 2 4 = 0 ∧
      W g' 2 3 = hCur ∧ W g' 2 12 = blk + 1) ∧
    (f0 = 1 → ∃ gP : Fin (2 ^ (m - 2)), A.isDPub gP ∧ W gP 2 1 = hCur ∧ W gP 2 2 = blk) := by
  have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems),
      it.2.1 = tagRomHashChain → it.2.2 = [hCur, blk, f0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag _
    rcases List.mem_append.mp hit with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
      by_cases hc : A.isDChain g
      · rw [(A.hDChain g hc).1] at hm; unfold dChainBusItems at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hfl := A.dChain_romBlk_flags hc
        rcases hm with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases hfl.2.2.2.1 with h6 | h6
          · exact Or.inl (by dsimp only; rw [h6]; decide)
          · exact Or.inr (Or.inr (by dsimp only; rw [h6]))
        · rcases hfl.2.2.2.1 with h6 | h6
          · have h14 := hfl.2.2.2.2.2.2.2 h6
            exact Or.inl (by dsimp only; rw [h6, h14]; decide)
          · rcases hfl.2.2.2.2.2.2.1 with h14 | h14
            · exact Or.inr (Or.inl (by dsimp only; rw [h6, h14]; decide))
            · exact Or.inl (by dsimp only; rw [h6, h14]; decide)
      · by_cases hp : A.isDPub g
        · rw [A.hDPub g hp] at hm; unfold dPubBusItems at hm
          simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · exact Or.inr (Or.inl rfl)
        · have hf : it ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
            List.mem_filter.mpr ⟨hm, decide_eq_true htag⟩
          rw [A.hRomHashOther g hc hp] at hf; cases hf
    · exact absurd htag (A.hPubNoRomHash it h2)
  have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
    tagRomHashChain (by decide) [hCur, blk, f0] rfl hunit
  have hexPos : ∃ g : Fin (2 ^ (m - 2)), (1, tagRomHashChain, [hCur, blk, f0]) ∈ rowItems g := by
    by_contra hnone
    push Not at hnone
    have hle : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hCur, blk, f0] → it.1 ≠ 1) →
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hCur, blk, f0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1) →
        glNetFlowInt l tagRomHashChain [hCur, blk, f0] ≤ 0 ∧
        ((-1, tagRomHashChain, [hCur, blk, f0]) ∈ l → glNetFlowInt l tagRomHashChain [hCur, blk, f0] ≤ -1) := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨by simp [glNetFlowInt], fun h => by cases h⟩
      | cons a tl ih =>
        intro hno1 hall
        have iht := ih (fun x hx => hno1 x (List.mem_cons_of_mem a hx))
          (fun x hx => hall x (List.mem_cons_of_mem a hx))
        have hstep : glNetFlowInt (a :: tl) tagRomHashChain [hCur, blk, f0] =
            (if a.2.1 = tagRomHashChain ∧ a.2.2 = [hCur, blk, f0] then glSignInt a.1 else 0) +
            glNetFlowInt tl tagRomHashChain [hCur, blk, f0] := by
          unfold glNetFlowInt; simp only [List.filter_cons]
          by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hCur, blk, f0] <;> simp [hm]
        rw [hstep]
        by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hCur, blk, f0]
        · rcases hall a List.mem_cons_self hm.1 hm.2 with ha0 | ha1 | ham1
          · refine ⟨by simp [hm, ha0, glSignInt_zero]; omega, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only at ha0; exact absurd ha0 (by decide)
            · simp [hm, ha0, glSignInt_zero]; have := iht.2 htl; omega
          · exact absurd ha1 (hno1 a List.mem_cons_self hm.1 hm.2)
          · refine ⟨by simp [hm, ham1, glSignInt_neg_one]; omega, fun _ => ?_⟩
            simp [hm, ham1, glSignInt_neg_one]; omega
        · refine ⟨by simp [hm]; exact iht.1, fun hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd ⟨rfl, rfl⟩ hm
          · simp [hm]; exact iht.2 htl
    have hlt0 := (hle _ (fun it hit htag hvals => by
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
        intro h1eq; cases it with | mk c rest => cases rest with | mk t vs =>
          dsimp only at h1eq htag hvals; subst h1eq; subst htag; subst hvals
          exact hnone g hm
      · exact absurd htag (A.hPubNoRomHash it h2)) hunit).2 (List.mem_append_left _ hneg)
    omega
  obtain ⟨g, hmem⟩ := hexPos
  have hcase : (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 4 = 0 ∧ W g 2 3 = hCur ∧ W g 2 12 - 1 = blk ∧ f0 = 0) ∨
      (A.isDPub g ∧ W g 2 1 = hCur ∧ W g 2 2 = blk ∧ f0 = 1) := by
    by_cases hc : A.isDChain g
    · rw [(A.hDChain g hc).1] at hmem; unfold dChainBusItems at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hfl := A.dChain_romBlk_flags hc
      rcases hmem with ((((⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h | h)) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) | (h | h | h)
      all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
      · have hm1 := congrArg Prod.fst h; dsimp only at hm1
        rcases hfl.2.2.2.1 with h6 | h6 <;> (rw [h6] at hm1; exact absurd hm1 (by decide))
      · have hm1 := congrArg Prod.fst h; have hvs := congrArg (fun x : GlBusItem => x.2.2) h
        dsimp only at hm1 hvs
        rcases List.cons.inj hvs with ⟨e1, hvs⟩
        rcases List.cons.inj hvs with ⟨e2, hvs⟩
        rcases List.cons.inj hvs with ⟨e3, _⟩
        have h61 : W g 2 6 = 1 := by
          rcases hfl.2.2.2.1 with h6 | h6
          · have h14 := hfl.2.2.2.2.2.2.2 h6; rw [h6, h14] at hm1; exact absurd hm1 (by decide)
          · exact h6
        have h14_0 : W g 2 14 = 0 := by
          rcases hfl.2.2.2.2.2.2.1 with h14 | h14
          · exact h14
          · rw [h61, h14] at hm1; exact absurd hm1 (by decide)
        obtain ⟨_, selDc, hsDc, hres⟩ := A.hDChain g hc
        have h14eq4 := (dChainResidualsWith_rom_blk_sound (W g) hsDc hres h61).2.2.2.2.2.1
        exact Or.inl ⟨hc, h61, h14eq4 ▸ h14_0, e1.symm, e2.symm, e3⟩
    · by_cases hp : A.isDPub g
      · rw [A.hDPub g hp] at hmem; unfold dPubBusItems at hmem
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h)
        all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
        have hvs := congrArg (fun x : GlBusItem => x.2.2) h; dsimp only at hvs
        rcases List.cons.inj hvs with ⟨e1, hvs⟩
        rcases List.cons.inj hvs with ⟨e2, hvs⟩
        rcases List.cons.inj hvs with ⟨e3, _⟩
        exact Or.inr ⟨hp, e1.symm, e2.symm, e3⟩
      · have hf : (1, tagRomHashChain, [hCur, blk, f0]) ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
          List.mem_filter.mpr ⟨hmem, decide_eq_true rfl⟩
        rw [A.hRomHashOther g hc hp] at hf; cases hf
  constructor
  · intro hf0
    rcases hcase with ⟨hc, h61, h40, eh, eb, _⟩ | ⟨_, _, _, h1⟩
    · refine ⟨g, hc, h61, h40, eh, toZMod_injective ?_⟩
      have hz := congrArg Goldilocks.toZMod eb
      rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_one] at hz
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one]; linear_combination hz
    · rw [hf0] at h1; exact absurd h1 (by decide)
  · intro hf1
    rcases hcase with ⟨_, _, _, _, _, h0⟩ | ⟨hp, eh, eb, _⟩
    · rw [hf1] at h0; exact absurd h0 (by decide)
    · exact ⟨g, hp, eh, eb⟩

private theorem romHashChain_neg_of_pos0
    (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {hPrev blkPrev : Goldilocks}
    (hpos : (1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    ∃ g' : Fin (2 ^ (m - 2)), A.isDChain g' ∧ W g' 2 6 = 1 ∧ W g' 2 1 = 0 ∧
      W g' 2 2 = hPrev ∧ W g' 2 12 = blkPrev := by
  have hunit : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems),
      it.2.1 = tagRomHashChain → it.2.2 = [hPrev, blkPrev, 0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag _
    rcases List.mem_append.mp hit with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
      by_cases hc : A.isDChain g
      · rw [(A.hDChain g hc).1] at hm; unfold dChainBusItems at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hfl := A.dChain_romBlk_flags hc
        rcases hm with ((((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)
        all_goals try (dsimp only at htag; exact absurd htag (by decide))
        · rcases hfl.2.2.2.1 with h6 | h6
          · exact Or.inl (by dsimp only; rw [h6]; decide)
          · exact Or.inr (Or.inr (by dsimp only; rw [h6]))
        · rcases hfl.2.2.2.1 with h6 | h6
          · have h14 := hfl.2.2.2.2.2.2.2 h6
            exact Or.inl (by dsimp only; rw [h6, h14]; decide)
          · rcases hfl.2.2.2.2.2.2.1 with h14 | h14
            · exact Or.inr (Or.inl (by dsimp only; rw [h6, h14]; decide))
            · exact Or.inl (by dsimp only; rw [h6, h14]; decide)
      · by_cases hp : A.isDPub g
        · rw [A.hDPub g hp] at hm; unfold dPubBusItems at hm
          simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · dsimp only at htag; exact absurd htag (by decide)
          · exact Or.inr (Or.inl rfl)
        · have hf : it ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
            List.mem_filter.mpr ⟨hm, decide_eq_true htag⟩
          rw [A.hRomHashOther g hc hp] at hf; cases hf
    · exact absurd htag (A.hPubNoRomHash it h2)
  have h0 := glBus_netFlowInt_eq_zero A.b2.hwt A.b2.hbal A.b2.bus_length_lt
    tagRomHashChain (by decide) [hPrev, blkPrev, 0] rfl hunit
  have hexNeg : ∃ g : Fin (2 ^ (m - 2)), (-1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ rowItems g := by
    by_contra hnone
    push Not at hnone
    have hge : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hPrev, blkPrev, 0] → it.1 ≠ -1) →
        (∀ it ∈ l, it.2.1 = tagRomHashChain → it.2.2 = [hPrev, blkPrev, 0] → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1) →
        0 ≤ glNetFlowInt l tagRomHashChain [hPrev, blkPrev, 0] ∧
        ((1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ l → 1 ≤ glNetFlowInt l tagRomHashChain [hPrev, blkPrev, 0]) := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨by simp [glNetFlowInt], fun h => by cases h⟩
      | cons a tl ih =>
        intro hnom1 hall
        have iht := ih (fun x hx => hnom1 x (List.mem_cons_of_mem a hx))
          (fun x hx => hall x (List.mem_cons_of_mem a hx))
        have hstep : glNetFlowInt (a :: tl) tagRomHashChain [hPrev, blkPrev, 0] =
            (if a.2.1 = tagRomHashChain ∧ a.2.2 = [hPrev, blkPrev, 0] then glSignInt a.1 else 0) +
            glNetFlowInt tl tagRomHashChain [hPrev, blkPrev, 0] := by
          unfold glNetFlowInt; simp only [List.filter_cons]
          by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hPrev, blkPrev, 0] <;> simp [hm]
        rw [hstep]
        by_cases hm : a.2.1 = tagRomHashChain ∧ a.2.2 = [hPrev, blkPrev, 0]
        · rcases hall a List.mem_cons_self hm.1 hm.2 with ha0 | ha1 | ham1
          · refine ⟨by simp [hm, ha0, glSignInt_zero]; omega, fun hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · dsimp only at ha0; exact absurd ha0 (by decide)
            · simp [hm, ha0, glSignInt_zero]; have := iht.2 htl; omega
          · refine ⟨by simp [hm, ha1, glSignInt_one]; omega, fun _ => ?_⟩
            simp [hm, ha1, glSignInt_one]; omega
          · exact absurd ham1 (hnom1 a List.mem_cons_self hm.1 hm.2)
        · refine ⟨by simp [hm]; exact iht.1, fun hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd ⟨rfl, rfl⟩ hm
          · simp [hm]; exact iht.2 htl
    have hgt0 := (hge _ (fun it hit htag hvals => by
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨g, _, hm⟩
        intro hm1; cases it with | mk c rest => cases rest with | mk t vs =>
          dsimp only at hm1 htag hvals; subst hm1; subst htag; subst hvals
          exact hnone g hm
      · exact absurd htag (A.hPubNoRomHash it h2)) hunit).2 (List.mem_append_left _ hpos)
    omega
  obtain ⟨g, hmem⟩ := hexNeg
  by_cases hc : A.isDChain g
  · rw [(A.hDChain g hc).1] at hmem; unfold dChainBusItems at hmem
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hfl := A.dChain_romBlk_flags hc
    rcases hmem with ((((⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h | h)) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) | (h | h | h)
    all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
    · have hm1 := congrArg Prod.fst h; have hvs := congrArg (fun x : GlBusItem => x.2.2) h
      dsimp only at hm1 hvs
      rcases List.cons.inj hvs with ⟨e1, hvs⟩
      rcases List.cons.inj hvs with ⟨e2, hvs⟩
      rcases List.cons.inj hvs with ⟨e3, _⟩
      have h61 : W g 2 6 = 1 := by
        rcases hfl.2.2.2.1 with h6 | h6
        · rw [h6] at hm1; exact absurd hm1 (by decide)
        · exact h6
      exact ⟨g, hc, h61, e3.symm, e1.symm, e2.symm⟩
    · have hm1 := congrArg Prod.fst h; dsimp only at hm1
      rcases hfl.2.2.2.1 with h6 | h6
      · have h14 := hfl.2.2.2.2.2.2.2 h6; rw [h6, h14] at hm1; exact absurd hm1 (by decide)
      · rcases hfl.2.2.2.2.2.2.1 with h14 | h14 <;> (rw [h6, h14] at hm1; exact absurd hm1 (by decide))
  · by_cases hp : A.isDPub g
    · rw [A.hDPub g hp] at hmem; unfold dPubBusItems at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (⟨_, _, h | h⟩ | ⟨_, _, h | h⟩) | (h | h)
      all_goals try (have htag := congrArg (fun x : GlBusItem => x.2.1) h; dsimp only at htag; exact absurd htag (by decide))
      have hm1 := congrArg Prod.fst h; dsimp only at hm1; exact absurd hm1 (by decide)
    · have hf : (-1, tagRomHashChain, [hPrev, blkPrev, 0]) ∈ (rowItems g).filter (fun i => decide (i.2.1 = tagRomHashChain)) :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true rfl⟩
      rw [A.hRomHashOther g hc hp] at hf; cases hf

/-- **Step 2 & Step 3 (Zero Mod-`p` Cycles + Exact `blk < K`):**
Every `d_chain(isRomBlk = 1)` row has `(W g 2 12).toNat < K`, and there exists a `d_pub` row! -/
theorem dChain_romBlk_lt_K (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {g0 : Fin (2 ^ (m - 2))} (hg0 : A.isDChain g0) (h60 : W g0 2 6 = 1) :
    (W g0 2 12).toNat < K ∧ ∃ gP : Fin (2 ^ (m - 2)), A.isDPub gP := by
  classical
  -- Step 2: Follow `f0 = 0` forward; by Pigeonhole on `Fin (2^(m-2))`, must hit `f0 = 1` in `d ≤ 2^(m-2)` steps!
  have hStep : ∀ g : Fin (2 ^ (m - 2)), A.isDChain g → W g 2 6 = 1 → W g 2 1 = 0 →
      ∃ g' : Fin (2 ^ (m - 2)), A.isDChain g' ∧ W g' 2 6 = 1 ∧ W g' 2 12 = W g 2 12 + 1 := by
    intro g hc h6 hf0
    have hneg : (-1, tagRomHashChain, [W g 2 2, W g 2 12, 0]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rw [(A.hDChain g hc).1]; unfold dChainBusItems; dsimp only; rw [h6, hf0]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
    obtain ⟨g', hc', h6', _, _, hb'⟩ := (A.romHashChain_pos_of_neg hneg).1 rfl
    exact ⟨g', hc', h6', hb'⟩
  -- Build a sequence `seq k` staying in `isDChain ∧ isRomBlk = 1`; if it hits `f0 = 1`, hold it.
  let stepFn : Fin (2 ^ (m - 2)) → Fin (2 ^ (m - 2)) := fun g =>
    if h : A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 1 = 0 then
      Classical.choose (hStep g h.1 h.2.1 h.2.2)
    else g
  let seq : ℕ → Fin (2 ^ (m - 2)) := fun k => Nat.rec g0 (fun _ acc => stepFn acc) k
  have hSeqInv : ∀ k, A.isDChain (seq k) ∧ W (seq k) 2 6 = 1 := fun k => by
    induction k with
    | zero => exact ⟨hg0, h60⟩
    | succ k ih =>
      change A.isDChain (stepFn (seq k)) ∧ W (stepFn (seq k)) 2 6 = 1
      dsimp only [stepFn]
      split_ifs with h
      · have hs := Classical.choose_spec (hStep (seq k) h.1 h.2.1 h.2.2)
        exact ⟨hs.1, hs.2.1⟩
      · exact ih
  have hexHit : ∃ d ≤ 2 ^ (m - 2),
      W (seq d) 2 1 = 1 ∧ W (seq d) 2 12 = W g0 2 12 + Goldilocks.ofNat d := by
    by_contra hno
    have hall0 : ∀ k ≤ 2 ^ (m - 2), W (seq k) 2 1 = 0 ∧
        W (seq k) 2 12 = W g0 2 12 + Goldilocks.ofNat k := by
      intro k
      induction k with
      | zero =>
        intro _
        have hfl1 := (A.dChain_romBlk_flags hg0).1
        have h0eq : W g0 2 12 = W g0 2 12 + Goldilocks.ofNat 0 := toZMod_injective (by
          rw [Goldilocks.toZMod_add, toZMod_ofNat, Nat.cast_zero, add_zero])
        rcases hfl1 with h0 | h1
        · exact ⟨h0, h0eq⟩
        · exfalso; exact hno ⟨0, Nat.zero_le _, h1, h0eq⟩
      | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hInv := hSeqInv k
        have hcond : A.isDChain (seq k) ∧ W (seq k) 2 6 = 1 ∧ W (seq k) 2 1 = 0 :=
          ⟨hInv.1, hInv.2, ihk.1⟩
        have hnext : seq (k + 1) = Classical.choose (hStep (seq k) hcond.1 hcond.2.1 hcond.2.2) := by
          change stepFn (seq k) = _; simp [stepFn, hcond]
        have hs := Classical.choose_spec (hStep (seq k) hcond.1 hcond.2.1 hcond.2.2)
        have hblk : W (seq (k + 1)) 2 12 = W g0 2 12 + Goldilocks.ofNat (k + 1) := by
          rw [hnext, hs.2.2, ihk.2]
          apply toZMod_injective
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_add,
              Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
          ring
        have hfl1 := (A.dChain_romBlk_flags (hSeqInv (k + 1)).1).1
        rcases hfl1 with h0 | h1
        · exact ⟨h0, hblk⟩
        · exfalso; exact hno ⟨k + 1, hk, h1, hblk⟩
    -- Pigeonhole on `Fin (2^(m-2) + 1) → Fin (2^(m-2))`!
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun t : Fin (2 ^ (m - 2) + 1) => seq t.val) (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm heq.symm (by have := Fin.val_ne_of_ne hij; omega)
    have hi := (hall0 i.val (by omega)).2
    have hj := (hall0 j.val (by omega)).2
    rw [heq] at hi
    have hdiff0 : Goldilocks.ofNat (j.val - i.val) = Goldilocks.ofNat 0 := by
      apply toZMod_injective
      have hz := congrArg Goldilocks.toZMod (hi.symm.trans hj)
      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
      rw [toZMod_ofNat, toZMod_ofNat, Nat.cast_zero, Nat.cast_sub (by omega)]
      linear_combination -hz
    have hdLt : j.val - i.val < Goldilocks.order := by
      have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
      unfold Goldilocks.order; omega
    have h0 := gl_ofNat_inj_of_lt hdLt (by unfold Goldilocks.order; decide) hdiff0
    omega
  obtain ⟨d, hdLe, hf1, hblkD⟩ := hexHit
  have hInvD := hSeqInv d
  have hnegD : (-1, tagRomHashChain, [W (seq d) 2 2, W (seq d) 2 12, 1]) ∈
      (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
    List.mem_flatMap.mpr ⟨seq d, List.mem_finRange _, by
      rw [(A.hDChain _ hInvD.1).1]; unfold dChainBusItems; dsimp only; rw [hInvD.2, hf1]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  obtain ⟨gP, hgP, _, hbP⟩ := (A.romHashChain_pos_of_neg hnegD).2 rfl
  have hK1eq : W g0 2 12 + Goldilocks.ofNat d = Goldilocks.ofNat (K - 1) := by
    rw [← hblkD, ← hbP, (A.dPub_row_pinned hgP).1]
  -- Step 3: Match `g0` to an `isAuthRow` row `gR` via `TAG_ROM_BLK_AUTH`, eliminating mod-`p` wraparound!
  have hcnt := A.romBlkAuth_count_eq (W g0 2 2) (W g0 2 12)
  dsimp only at hcnt
  have hcPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W g0 2 2 ∧ W g 2 12 = W g0 2 12)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange g0, decide_eq_true ⟨hg0, h60, rfl, rfl⟩⟩)
  have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W g0 2 2 ∧ W g 0 4 = W g0 2 12)).length := by omega
  obtain ⟨gR, hgR⟩ := List.length_pos_iff_exists_mem.mp haPos
  obtain ⟨hAuthR, _, hBlkR⟩ := of_decide_eq_true (List.mem_filter.mp hgR).2
  have hRspec := A.hAuthRow gR hAuthR
  have hIdxLt : (W gR 0 0).toNat < 8 * K := A.authRow_idx_lt hAuthR
  have hSlotLt : (W gR 0 5).toNat < 8 := hRspec.2.1
  have hEqZ : (((W gR 0 0).toNat + 8 * d : ℕ) : GoldilocksField) =
      (((8 * (K - 1) + (W gR 0 5).toNat : ℕ) : GoldilocksField)) := by
    have hz1 := congrArg Goldilocks.toZMod hRspec.2.2.1
    rw [hBlkR, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (W gR 0 0), gl_toZMod_eq_natCast_toNat (W gR 0 5)] at hz1
    have hz2 := congrArg Goldilocks.toZMod hK1eq
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz2
    push_cast at hz1 ⊢
    linear_combination hz1 + 8 * hz2
  have hpow : 2 ^ (m - 2) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by have := A.b2.hm_le; omega)
  have hKlt : 8 * K < 65536 := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
  have hLtL : (W gR 0 0).toNat + 8 * d < Goldilocks.order := by unfold Goldilocks.order; omega
  have hLtR : 8 * (K - 1) + (W gR 0 5).toNat < Goldilocks.order := by unfold Goldilocks.order; omega
  have hEqNat : (W gR 0 0).toNat + 8 * d = 8 * (K - 1) + (W gR 0 5).toNat := by
    have hv := congrArg ZMod.val hEqZ
    rwa [ZMod.val_natCast_of_lt hLtL, ZMod.val_natCast_of_lt hLtR] at hv
  have hdLtK : d ≤ K - 1 := by omega
  have hW12 : W g0 2 12 = Goldilocks.ofNat (K - 1 - d) := by
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod hK1eq
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat] at hz
    rw [toZMod_ofNat, Nat.cast_sub hdLtK]
    linear_combination hz
  rw [hW12, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
  exact ⟨by have := A.hK_ge; omega, gP, hgP⟩

/-- Every `isAuthRow` row has exact `blk = idx / 8 < K` and `slot = idx % 8`! -/
theorem authRow_blk_slot_exact (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    {gR : Fin (2 ^ (m - 2))} (hgR : A.isAuthRow gR) :
    (W gR 0 4).toNat = (W gR 0 0).toNat / 8 ∧
    (W gR 0 5).toNat = (W gR 0 0).toNat % 8 ∧
    (W gR 0 4).toNat < K := by
  classical
  have hcnt := A.romBlkAuth_count_eq (W gR 0 3) (W gR 0 4)
  dsimp only at hcnt
  have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W gR 0 3 ∧ W g 0 4 = W gR 0 4)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨hgR, rfl, rfl⟩⟩)
  have hcPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR 0 3 ∧ W g 2 12 = W gR 0 4)).length := by omega
  obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp hcPos
  obtain ⟨hcC, h6C, _, hbC⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
  have hblkLt : (W gR 0 4).toNat < K := by rw [← hbC]; exact (A.dChain_romBlk_lt_K hcC h6C).1
  have hRspec := A.hAuthRow gR hgR
  have hSlotLt : (W gR 0 5).toNat < 8 := hRspec.2.1
  have hIdxLt : (W gR 0 0).toNat < 8 * K := A.authRow_idx_lt hgR
  have hEqNat : (W gR 0 0).toNat = 8 * (W gR 0 4).toNat + (W gR 0 5).toNat := by
    have hz := congrArg Goldilocks.toZMod hRspec.2.2.1
    rw [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, toZMod_ofNat,
        gl_toZMod_eq_natCast_toNat (W gR 0 0), gl_toZMod_eq_natCast_toNat (W gR 0 4),
        gl_toZMod_eq_natCast_toNat (W gR 0 5)] at hz
    have hcast : ((W gR 0 0).toNat : GoldilocksField) =
        (((8 * (W gR 0 4).toNat + (W gR 0 5).toNat : ℕ) : GoldilocksField)) := by
      push_cast; exact hz
    have hKlt : 8 * K < 65536 := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega),
         ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega)] at hv
  exact ⟨by omega, by omega, hblkLt⟩

/-- **Step 4 (`d_pub` Uniqueness & Client `TAG_PUB_IO` Isolation):**
1. There exists a UNIQUE `d_pub` row `gPub`, pinned to `(targetDigest, K - 1)`.
2. EVERY non-`d_pub` client row (`s_CpuIo`/`s_FsmCh`) emitting `(1, tagPubIo, [idx, v0, v1, v2, v3])`
   avoids `romIoBaseFixed + 0..4` and satisfies `pubIo idx.toNat = some (v0, v1, v2, v3)`! -/
theorem dPub_unique_and_client_pubIo_sound
    (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K) :
    (∃ gPub : Fin (2 ^ (m - 2)), A.isDPub gPub ∧
      (∀ g', A.isDPub g' → g' = gPub) ∧
      W gPub 2 2 = Goldilocks.ofNat (K - 1) ∧
      b2TableOfTrace W (W gPub 2 1).toNat = targetDigest) ∧
    (∀ g : Fin (2 ^ (m - 2)), ¬ A.isDPub g → ∀ idx v0 v1 v2 v3 : Goldilocks,
      (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ rowItems g →
      pubIo idx.toNat = some (v0, v1, v2, v3)) := by
  classical
  -- First, obtain `gPub` via `idx = 0` → `isAuthRow` → `isDChain` → `isDPub`!
  have h0Cnt := A.authRow_unique_per_idx 0
  have h0Lt : 0 < 8 * K := by have := A.hK_ge; omega
  simp only [h0Lt, ↓reduceIte] at h0Cnt
  obtain ⟨gR0, hgR0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ (W g 0 0).toNat = 0)).length)
  have hAuth0 := (of_decide_eq_true (List.mem_filter.mp hgR0).2).1
  have hcnt0 := A.romBlkAuth_count_eq (W gR0 0 3) (W gR0 0 4)
  dsimp only at hcnt0
  have haPos0 : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = W gR0 0 4)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true ⟨hAuth0, rfl, rfl⟩⟩)
  obtain ⟨gC0, hgC0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
      decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = W gR0 0 4)).length)
  obtain ⟨hc0, h60, _, _⟩ := of_decide_eq_true (List.mem_filter.mp hgC0).2
  obtain ⟨_, gPub, hgPub⟩ := A.dChain_romBlk_lt_K hc0 h60
  have hPin := A.dPub_row_pinned hgPub
  have hrom4 : Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat 4 =
      Goldilocks.ofNat (romIoBaseFixed + 4) := toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  have hromK : ∀ k : Fin 4, Goldilocks.ofNat romIoBaseFixed + Goldilocks.ofNat k.val =
      Goldilocks.ofNat (romIoBaseFixed + k.val) := fun k => toZMod_injective (by
    rw [Goldilocks.toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, Nat.cast_add])
  -- Helper: if `gPub` emits `(1, tagPubIo, vals)` AND `pubItems` has ONLY 1 item in that bucket,
  -- then ZERO other rows `g ≠ gPub` can emit `(1, tagPubIo, vals)`!
  have hNoOtherRow : ∀ (vals : List Goldilocks), vals.length = 5 →
      (1, tagPubIo, vals) ∈ rowItems gPub →
      (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = vals)).length = 1 →
      ∀ g : Fin (2 ^ (m - 2)), g ≠ gPub → (1, tagPubIo, vals) ∉ rowItems g := by
    intro vals hlen hmemP hcnt1 g hne hmemG
    have htrCnt := A.tagPubIo_count_eq vals hlen
    rw [hcnt1] at htrCnt
    -- Count of matching items across `finRange` is `≥ 2` (1 from `gPub` + 1 from `g`)!
    have hge2 : 2 ≤ (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
        fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length := by
      rw [filter_flatMap_eq]
      have hlenFlat : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.flatMap fun x => (rowItems x).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length =
          (l.map fun x => ((rowItems x).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length).sum := by
        intro l; simp [List.length_flatMap]
      rw [hlenFlat]
      have hNodup : (List.finRange (2 ^ (m - 2))).Nodup := List.nodup_finRange _
      have h1 : 1 ≤ ((rowItems gPub).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmemP, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
      have h2 : 1 ≤ ((rowItems g).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmemG, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
      have hsum2 : ∀ {α : Type} (l : List α) (f : α → ℕ) (a b : α),
          l.Nodup → a ∈ l → b ∈ l → a ≠ b → f a + f b ≤ (l.map f).sum := by
        intro α l f a b hnd ha hb hab
        induction l with
        | nil => cases ha
        | cons x tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨hxNot, hndTl⟩
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hxb | hb'
          · exact absurd hxb.symm hab
          · have : f b ≤ (tl.map f).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb', rfl⟩)
            omega
          · subst hxb
            have : f a ≤ (tl.map f).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha', rfl⟩)
            omega
          · have := ih hndTl ha' hb'; omega
      have := hsum2 (List.finRange (2 ^ (m - 2)))
        (fun x => ((rowItems x).filter fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = vals)).length)
        gPub g hNodup (List.mem_finRange gPub) (List.mem_finRange g) hne.symm
      omega
    omega
  have hPubMeta1 : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
      it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0])).length = 1 := by
    have hft : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
        it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0])) =
        (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
          it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))).filter
          fun it => decide (it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]) := by
      rw [List.filter_filter]
      refine List.filter_congr fun it _ => by
        by_cases h1 : it.2.1 = tagPubIo <;> by_cases h2 : it.2.2 = [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
    rw [hft, A.hPubIoItems.2.2.1]; simp
  have hmemPubMeta : (1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]) ∈
      rowItems gPub := by
    rw [A.hDPub gPub hgPub]; unfold dPubBusItems; dsimp only
    rw [hrom4, hPin.1]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨⟨gPub, hgPub, fun g' hg' => ?_, hPin.1, hPin.2.2⟩, fun g hng idx v0 v1 v2 v3 hmem => ?_⟩
  · by_contra hne
    have hPin' := A.dPub_row_pinned hg'
    have hmem' : (1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), Goldilocks.ofNat (K - 1), 0, 0, 0]) ∈
        rowItems g' := by
      rw [A.hDPub g' hg']; unfold dPubBusItems; dsimp only
      rw [hrom4, hPin'.1]
      exact List.mem_append_right _ List.mem_cons_self
    exact hNoOtherRow _ rfl hmemPubMeta hPubMeta1 g' hne hmem'
  · have hne : g ≠ gPub := fun heq => hng (heq ▸ hgPub)
    -- First, `(-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ pubItems`!
    have hmemPub : (-1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ pubItems := by
      have htrMem : (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
        List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hmem⟩
      have hpos : 0 < (((List.finRange (2 ^ (m - 2))).flatMap rowItems).filter
          fun it => decide (it.1 = 1 ∧ it.2.1 = tagPubIo ∧ it.2.2 = [idx, v0, v1, v2, v3])).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨htrMem, decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
      rw [A.tagPubIo_count_eq _ rfl] at hpos
      obtain ⟨it, hit⟩ := List.length_pos_iff_exists_mem.mp hpos
      rcases List.mem_filter.mp hit with ⟨hm, hd⟩
      obtain ⟨ht, hv⟩ := of_decide_eq_true hd
      have h1 := A.hPubIoItems.1 it hm ht
      cases it with | mk c rest => cases rest with | mk t vs =>
        dsimp only at h1 ht hv; subst h1; subst ht; subst hv; exact hm
    -- Second, `idx ≠ romIoBaseFixed + k` for every `k : Fin 5`!
    refine A.hPubIoItems.2.2.2 idx v0 v1 v2 v3 hmemPub fun k heqIdx => ?_
    by_cases hk4 : k.val = 4
    · rw [hk4] at heqIdx; subst heqIdx
      have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + 4), v0, v1, v2, v3]) ∈
          pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧
            it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + 4)))) :=
        List.mem_filter.mpr ⟨hmemPub, decide_eq_true ⟨rfl, rfl⟩⟩
      rw [A.hPubIoItems.2.2.1] at hf
      simp only [List.mem_singleton, Prod.mk.injEq] at hf
      rw [hf.2.2] at hmem
      exact hNoOtherRow _ rfl hmemPubMeta hPubMeta1 g hne hmem
    · let kf : Fin 4 := ⟨k.val, by omega⟩
      have hf : (-1, tagPubIo, [Goldilocks.ofNat (romIoBaseFixed + kf.val), v0, v1, v2, v3]) ∈
          pubItems.filter (fun it => decide (it.2.1 = tagPubIo ∧
            it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))) :=
        List.mem_filter.mpr ⟨heqIdx ▸ hmemPub, decide_eq_true ⟨rfl, rfl⟩⟩
      have hfk := A.hPubIoItems.2.1 kf
      dsimp only at hfk
      rw [hfk] at hf
      simp only [List.mem_singleton, Prod.mk.injEq] at hf
      have hvalsEq : [idx, v0, v1, v2, v3] =
          [Goldilocks.ofNat (romIoBaseFixed + kf.val),
           (digest64PairLimbs targetDigest kf.val).1,
           (digest64PairLimbs targetDigest kf.val).2.1,
           (digest64PairLimbs targetDigest kf.val).2.2.1,
           (digest64PairLimbs targetDigest kf.val).2.2.2] := by
        rw [heqIdx]; exact hf.2.2
      have hcntK1 : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = [idx, v0, v1, v2, v3])).length = 1 := by
        have hft : (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧ it.2.2 = [idx, v0, v1, v2, v3])) =
            (pubItems.filter fun it => decide (it.2.1 = tagPubIo ∧
              it.2.2.head? = some (Goldilocks.ofNat (romIoBaseFixed + kf.val)))).filter
              fun it => decide (it.2.2 = [idx, v0, v1, v2, v3]) := by
          rw [List.filter_filter]
          refine List.filter_congr fun it _ => by
            by_cases h1 : it.2.1 = tagPubIo <;> by_cases h2 : it.2.2 = [idx, v0, v1, v2, v3]
            · simp [h1, h2, hvalsEq]
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
        rw [hft, hfk, hvalsEq]; simp
      have hmemPK : (1, tagPubIo, [idx, v0, v1, v2, v3]) ∈ rowItems gPub := by
        rw [hvalsEq, A.hDPub gPub hgPub]; unfold dPubBusItems
        have hpK := hPin.2.1 kf
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨⟨kf.val / 2, by omega⟩, List.mem_finRange _, ?_⟩))
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases hp : kf.val % 2 = 0
        · left; have h2 : 2 * (kf.val / 2) = kf.val := by omega
          simp only [h2, hromK kf, ← hpK]
        · right; have h2 : 2 * (kf.val / 2) + 1 = kf.val := by omega
          simp only [h2, hromK kf, ← hpK]
      exact hNoOtherRow _ rfl hmemPK hcntK1 g hne hmem

/-- **Step 5 (Master Per-Block ROM/DAG Authentication Theorem):**
Under `¬ BadRomDagHash`, EVERY `isAuthRow` row `gR` at index `idx = (W gR 0 0).toNat < 8 * K`
has its packed 16-byte word-pair `packTableOfTrace W isSM0 (8 * (W gR 0 3).toNat + (W gR 0 5).toNat)`
equal to `(word64 targetBytes (16 * idx), word64 targetBytes (16 * idx + 8))`! -/
theorem authRow_pack_eq_target (A : SharedAuthTrace m W rowItems pubItems pubIo targetBytes targetDigest K)
    (hNoColl : ¬ BadRomDagHash W A.isDChain (fun g => A.b2.isSM g 0) targetBytes K) :
    ∀ gR : Fin (2 ^ (m - 2)), A.isAuthRow gR →
      let idx := (W gR 0 0).toNat
      idx < 8 * K ∧ (W gR 0 4).toNat = idx / 8 ∧ (W gR 0 5).toNat = idx % 8 ∧
      packTableOfTrace W (fun g => A.b2.isSM g 0) (8 * (W gR 0 3).toNat + (W gR 0 5).toNat) =
        (LittleEndian.word64 targetBytes (16 * idx),
         LittleEndian.word64 targetBytes (16 * idx + 8)) := by
  classical
  have hKlt : 8 * K < 65536 := by have := A.hK_lt; unfold pcHaltSentinel at this; omega
  have hKord : ∀ j < K, j < Goldilocks.order := fun j hj => by unfold Goldilocks.order; omega
  obtain ⟨⟨gPub, hgPub, hPubUniq, _, hPubDig⟩, _⟩ := A.dPub_unique_and_client_pubIo_sound
  -- Step 5a: For EVERY `j < K`, there are EXACTLY 8 `isAuthRow` rows at block `j`,
  -- a UNIQUE `d_chain(isRomBlk = 1)` row `gC j`, and all 8 `isAuthRow` rows at block `j` share `W (gC j) 2 2`!
  have hAuthBlk8 : ∀ j < K,
      ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length = 8 := fun j hj => by
    have hsub : ∀ g : Fin (2 ^ (m - 2)),
        (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j) ↔
        (A.isAuthRow g ∧ (W g 0 0).toNat / 8 = j) := fun g => by
      constructor
      · rintro ⟨ha, hb⟩
        have he := (A.authRow_blk_slot_exact ha).1
        rw [hb, gl_ofNat_toNat_eq_of_lt (hKord j hj)] at he
        exact ⟨ha, he.symm⟩
      · rintro ⟨ha, hd⟩
        have he := (A.authRow_blk_slot_exact ha).1
        rw [hd] at he
        exact ⟨ha, by rw [← he, gl_toNat_ofNat_self]⟩
    have hpart : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length =
        ((List.finRange 8).map fun s =>
          ((List.finRange (2 ^ (m - 2))).filter fun g =>
            decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val)).length).sum := by
      have haux : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length =
          ((List.finRange 8).map fun s =>
            (l.filter fun g => decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val)).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons g tl ih =>
          simp only [List.filter_cons]
          by_cases hm : A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j
          · have ⟨ha, hdiv⟩ := (hsub g).mp hm
            let s0 : Fin 8 := ⟨(W g 0 0).toNat % 8, Nat.mod_lt _ (by decide)⟩
            have hs0 : (W g 0 0).toNat = 8 * j + s0.val := by dsimp [s0]; omega
            rw [decide_eq_true hm]
            simp only [↓reduceIte, List.length_cons, ih]
            have hstep : ∀ fs : List (Fin 8), fs.Nodup →
                (fs.map fun s =>
                  ((if decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val) then g :: tl.filter (fun x => decide (A.isAuthRow x ∧ (W x 0 0).toNat = 8 * j + s.val))
                    else tl.filter (fun x => decide (A.isAuthRow x ∧ (W x 0 0).toNat = 8 * j + s.val)))).length).sum =
                (if s0 ∈ fs then 1 else 0) +
                (fs.map fun s => (tl.filter fun x => decide (A.isAuthRow x ∧ (W x 0 0).toNat = 8 * j + s.val)).length).sum := by
              intro fs hnd
              induction fs with
              | nil => simp
              | cons s rest ihr =>
                rcases List.nodup_cons.mp hnd with ⟨hsNot, hndR⟩
                simp only [List.map_cons, List.sum_cons, ihr hndR]
                by_cases hseq : s = s0
                · subst hseq
                  simp only [ha, hs0, and_self, decide_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or, hsNot]
                  omega
                · have hne : (W g 0 0).toNat ≠ 8 * j + s.val := by
                    intro heq; apply hseq; apply Fin.ext; dsimp [s0]; omega
                  simp only [hne, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Ne.symm hseq, false_or]
                  omega
            have := hstep (List.finRange 8) (List.nodup_finRange 8)
            simp only [List.mem_finRange, ↓reduceIte] at this
            rw [this]; omega
          · have hnoS : ∀ s : Fin 8, ¬ (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val) := by
              intro s ⟨ha, heq⟩; apply hm; exact (hsub g).mpr ⟨ha, by have := s.isLt; omega⟩
            simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte, ih]
            congr 1; apply List.map_congr_left; intro s _
            simp [hnoS s]
      exact haux (List.finRange (2 ^ (m - 2)))
    rw [hpart]
    have h1s : ∀ s ∈ List.finRange 8,
        ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ (W g 0 0).toNat = 8 * j + s.val)).length = 1 := fun s _ => by
      have h := A.authRow_unique_per_idx (8 * j + s.val)
      have hlt : 8 * j + s.val < 8 * K := by have := s.isLt; omega
      simpa [hlt] using h
    rw [List.map_congr_left h1s]; decide
  have hBlkUniq : ∀ j < K,
      ∃ gC : Fin (2 ^ (m - 2)), A.isDChain gC ∧ W gC 2 6 = 1 ∧ W gC 2 12 = Goldilocks.ofNat j ∧
        (∀ gC', A.isDChain gC' → W gC' 2 6 = 1 → W gC' 2 12 = Goldilocks.ofNat j → gC' = gC) ∧
        (∀ gR, A.isAuthRow gR → W gR 0 4 = Goldilocks.ofNat j → W gR 0 3 = W gC 2 2) := fun j hj => by
    have h8 := hAuthBlk8 j hj
    obtain ⟨gR0, hgR0⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length)
    obtain ⟨hAuth0, hBlk0⟩ := of_decide_eq_true (List.mem_filter.mp hgR0).2
    have hcnt0 := A.romBlkAuth_count_eq (W gR0 0 3) (Goldilocks.ofNat j)
    dsimp only at hcnt0
    have haPos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR0, decide_eq_true ⟨hAuth0, rfl, hBlk0⟩⟩)
    have hle8 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length ≤ 8 := by
      rw [← h8]
      have hsub : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length ≤
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.filter_cons]
          by_cases c1 : A.isAuthRow x ∧ W x 0 3 = W gR0 0 3 ∧ W x 0 4 = Goldilocks.ofNat j
          · have c2 : A.isAuthRow x ∧ W x 0 4 = Goldilocks.ofNat j := ⟨c1.1, c1.2.2⟩
            simp only [decide_eq_true c1, decide_eq_true c2, ↓reduceIte, List.length_cons]; omega
          · by_cases c2 : A.isAuthRow x ∧ W x 0 4 = Goldilocks.ofNat j
            · simp only [decide_eq_false c1, decide_eq_true c2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            · simp only [decide_eq_false c1, decide_eq_false c2, Bool.false_eq_true, ↓reduceIte]; omega
      exact hsub (List.finRange (2 ^ (m - 2)))
    have hcEq1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j)).length = 1 := by omega
    have haEq8 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length = 8 := by omega
    obtain ⟨gC, hgC⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j)).length)
    obtain ⟨hcC, h6C, hhC, hbC⟩ := of_decide_eq_true (List.mem_filter.mp hgC).2
    -- Every `isAuthRow` with `W gR 0 4 = j` MUST have `W gR 0 3 = W gR0 0 3 = W gC 2 2`!
    have hallR : ∀ gR, A.isAuthRow gR → W gR 0 4 = Goldilocks.ofNat j → W gR 0 3 = W gC 2 2 := by
      intro gR haR hbR
      rw [hhC]
      by_contra hneH
      -- Count of `isAuthRow` at `j` with `h ≠ W gR0 0 3` is `≥ 1`, making total `≥ 9 > 8`!
      have hdisj : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 = W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length +
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 3 ≠ W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length =
          (l.filter fun g => decide (A.isAuthRow g ∧ W g 0 4 = Goldilocks.ofNat j)).length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.filter_cons]
          by_cases ha : A.isAuthRow x
          · by_cases hb : W x 0 4 = Goldilocks.ofNat j
            · by_cases hh : W x 0 3 = W gR0 0 3
              · rw [decide_eq_true ⟨ha, hh, hb⟩, decide_eq_false (fun h => h.2.1 hh), decide_eq_true ⟨ha, hb⟩]
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · rw [decide_eq_false (fun h => hh h.2.1), decide_eq_true ⟨ha, hh, hb⟩, decide_eq_true ⟨ha, hb⟩]
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
            · rw [decide_eq_false (fun h => hb h.2.2), decide_eq_false (fun h => hb h.2.2), decide_eq_false (fun h => hb h.2)]
              simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · rw [decide_eq_false (fun h => ha h.1), decide_eq_false (fun h => ha h.1), decide_eq_false (fun h => ha h.1)]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      have hnePos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (A.isAuthRow g ∧ W g 0 3 ≠ W gR0 0 3 ∧ W g 0 4 = Goldilocks.ofNat j)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gR, decide_eq_true ⟨haR, hneH, hbR⟩⟩)
      have htot := hdisj (List.finRange (2 ^ (m - 2)))
      omega
    -- Every `d_chain(isRomBlk = 1)` at `j` has `gC' = gC`!
    refine ⟨gC, hcC, h6C, hbC, fun gC' hc' h6' hb' => ?_, hallR⟩
    have hcnt' := A.romBlkAuth_count_eq (W gC' 2 2) (Goldilocks.ofNat j)
    dsimp only at hcnt'
    have hcPos' : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gC' 2 2 ∧ W g 2 12 = Goldilocks.ofNat j)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange gC', decide_eq_true ⟨hc', h6', rfl, hb'⟩⟩)
    obtain ⟨gR', hgR'⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isAuthRow g ∧ W g 0 3 = W gC' 2 2 ∧ W g 0 4 = Goldilocks.ofNat j)).length)
    obtain ⟨haR', hhR', hbR'⟩ := of_decide_eq_true (List.mem_filter.mp hgR').2
    have hSameH : W gC' 2 2 = W gR0 0 3 := by rw [← hhR', hallR gR' haR' hbR', hhC]
    -- Both `gC` and `gC'` are in the length-1 nodup filter list!
    have hnd : ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j)).Nodup :=
      (List.nodup_finRange _).filter _
    have hm1 : gC ∈ (List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j) :=
      List.mem_filter.mpr ⟨List.mem_finRange gC, decide_eq_true ⟨hcC, h6C, hhC, hbC⟩⟩
    have hm2 : gC' ∈ (List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (A.isDChain g ∧ W g 2 6 = 1 ∧ W g 2 2 = W gR0 0 3 ∧ W g 2 12 = Goldilocks.ofNat j) :=
      List.mem_filter.mpr ⟨List.mem_finRange gC', decide_eq_true ⟨hc', h6', hSameH, hb'⟩⟩
    rcases List.length_eq_one_iff.mp hcEq1 with ⟨x, hx⟩
    rw [hx, List.mem_singleton] at hm1 hm2
    exact hm2.trans hm1.symm
  -- Step 5b: Every `d_chain(isRomBlk = 1)` row `gC` at `j < K` satisfies exact RFC 7693 `Blake2b.compress`!
  let h0 := Blake2bDomain.whirTranscriptInit.initState
  let refBlock : ℕ → Blake2b.Block := fun j => Blake2b.bytesBlock targetBytes (128 * j)
  let refPre : ℕ → Digest64 := blake2bChainDigest h0 refBlock
  have hdChainCompress : ∀ (j : ℕ) (hj : j < K) (gC : Fin (2 ^ (m - 2))),
      A.isDChain gC → W gC 2 6 = 1 → W gC 2 12 = Goldilocks.ofNat j →
      (W gC 2 4 = 1 ↔ j = 0) ∧
      (W gC 2 1 = 1 ↔ j + 1 = K) ∧
      (j + 1 = K → W gC 2 2 = W gPub 2 1) ∧
      (0 < j → ∀ gPrev, A.isDChain gPrev → W gPrev 2 6 = 1 → W gPrev 2 12 = Goldilocks.ofNat (j - 1) →
        W gC 2 3 = W gPrev 2 2) ∧
      b2TableOfTrace W (W gC 2 2).toNat =
        Blake2b.compress
          (if W gC 2 4 = 1 then h0 else b2TableOfTrace W (W gC 2 3).toNat)
          (packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat)
          (128 * (j + 1)).toUInt64 0 (decide (j + 1 = K)) := by
    intro j hj gC hcC h6C hbC
    obtain ⟨hrowDC, selDc, hsDc, hresDC⟩ := A.hDChain gC hcC
    have hRS := dChainResidualsWith_rom_blk_sound (W gC) hsDc hresDC h6C
    have h7 : W gC 2 7 = 1 := hRS.1
    have h8 : W gC 2 8 = 0 := hRS.2.2.1
    have hfl1 : W gC 2 1 = 0 ∨ W gC 2 1 = 1 := hRS.2.2.2.1
    have hfl4 : W gC 2 4 = 0 ∨ W gC 2 4 = 1 := hRS.2.2.2.2.1
    have h14eq4 : W gC 2 14 = W gC 2 4 := hRS.2.2.2.2.2.1
    have htLoEq : W gC 2 0 = Goldilocks.ofNat (128 * (j + 1)) := by
      rw [hRS.2.2.2.2.2.2.1, hbC]
      apply toZMod_injective
      change Goldilocks.toZMod (Goldilocks.ofNat 128 * (Goldilocks.ofNat j + 1)) = _
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_add, Goldilocks.toZMod_one,
          toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
      push_cast; ring
    have htLoToNat : (W gC 2 0).toNat = 128 * (j + 1) := by
      rw [htLoEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    -- `W gC 2 4 = 1 ↔ j = 0` AND predecessor handle match when `0 < j`:
    have hPrevMatch : W gC 2 4 = 0 →
        0 < j ∧ ∀ gPrev, A.isDChain gPrev → W gPrev 2 6 = 1 → W gPrev 2 12 = Goldilocks.ofNat (j - 1) →
          W gC 2 3 = W gPrev 2 2 := fun h40 => by
      have hpos0 : (1, tagRomHashChain, [W gC 2 3, W gC 2 12 - 1, 0]) ∈
          (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
        List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
          rw [hrowDC]; unfold dChainBusItems; dsimp only
          have hsub1 : W gC 2 6 - W gC 2 14 = 1 := by rw [h6C, h14eq4, h40]; decide
          rw [hsub1]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
      obtain ⟨gP0, hcP0, h6P0, _, hhP0, hbP0⟩ := A.romHashChain_neg_of_pos0 hpos0
      have hpLt := (A.dChain_romBlk_lt_K hcP0 h6P0).1
      have hjEq : (W gP0 2 12).toNat + 1 = j := by
        have hz := congrArg Goldilocks.toZMod hbP0
        rw [hbC, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, toZMod_ofNat,
            gl_toZMod_eq_natCast_toNat (W gP0 2 12)] at hz
        have hcast : (((W gP0 2 12).toNat + 1 : ℕ) : GoldilocksField) = (j : GoldilocksField) := by
          push_cast; linear_combination hz
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega),
             ZMod.val_natCast_of_lt (hKord j hj)] at hv
      have hjPos : 0 < j := by omega
      refine ⟨hjPos, fun gPrev hcPrev h6Prev hbPrev => ?_⟩
      obtain ⟨gU, _, _, _, hUniqPrev, _⟩ := hBlkUniq (j - 1) (by omega)
      have hbP0' : W gP0 2 12 = Goldilocks.ofNat (j - 1) := by
        rw [show j - 1 = (W gP0 2 12).toNat by omega, gl_toNat_ofNat_self]
      have heq1 := hUniqPrev gP0 hcP0 h6P0 hbP0'
      have heq2 := hUniqPrev gPrev hcPrev h6Prev hbPrev
      rw [← hhP0, heq1, heq2]
    have hFirstIff : W gC 2 4 = 1 ↔ j = 0 := by
      constructor
      · intro h41
        have h12_0 := (hRS.2.2.2.2.2.2.2.2 h41).1
        rw [hbC] at h12_0
        exact gl_ofNat_inj_of_lt (hKord j hj) (by unfold Goldilocks.order; decide) h12_0
      · intro hj0
        rcases hfl4 with h40 | h41
        · exact absurd hj0 (by have := (hPrevMatch h40).1; omega)
        · exact h41
    -- `W gC 2 1 = 1 ↔ j + 1 = K` AND last-block handle equals `W gPub 2 1`:
    have hLastAndPub : (W gC 2 1 = 1 ↔ j + 1 = K) ∧ (j + 1 = K → W gC 2 2 = W gPub 2 1) := by
      have h1Imp : W gC 2 1 = 1 → j + 1 = K ∧ W gC 2 2 = W gPub 2 1 := fun hf1 => by
        have hneg1 : (-1, tagRomHashChain, [W gC 2 2, W gC 2 12, 1]) ∈
            (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
          List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
            rw [hrowDC]; unfold dChainBusItems; dsimp only; rw [h6C, hf1]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
        obtain ⟨gP', hgP', hhP', hbP'⟩ := (A.romHashChain_pos_of_neg hneg1).2 rfl
        have hEqP := hPubUniq gP' hgP'
        subst hEqP
        have hPin := A.dPub_row_pinned hgPub
        have hjEq : Goldilocks.ofNat j = Goldilocks.ofNat (K - 1) := by
          rw [← hbC, ← hbP', hPin.1]
        have hjNat := gl_ofNat_inj_of_lt (hKord j hj) (by have := A.hK_ge; unfold Goldilocks.order; omega) hjEq
        exact ⟨by have := A.hK_ge; omega, hhP'.symm⟩
      have h0Imp : W gC 2 1 = 0 → j + 1 ≠ K := fun hf0 => by
        have hneg0 : (-1, tagRomHashChain, [W gC 2 2, W gC 2 12, 0]) ∈
            (List.finRange (2 ^ (m - 2))).flatMap rowItems :=
          List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, by
            rw [hrowDC]; unfold dChainBusItems; dsimp only; rw [h6C, hf0]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
        obtain ⟨gN, hcN, h6N, _, _, hbN⟩ := (A.romHashChain_pos_of_neg hneg0).1 rfl
        have hnLt := (A.dChain_romBlk_lt_K hcN h6N).1
        have hAddEq : W gN 2 12 = Goldilocks.ofNat (j + 1) := by
          rw [hbN, hbC]; apply toZMod_injective
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
        rw [hAddEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)] at hnLt
        omega
      refine ⟨⟨fun h => (h1Imp h).1, fun h => by
        rcases hfl1 with hf0 | hf1
        · exact absurd h (h0Imp hf0)
        · exact hf1⟩, fun h => (h1Imp (by
          rcases hfl1 with hf0 | hf1
          · exact absurd h (h0Imp hf0)
          · exact hf1)).2⟩
    -- Prove `b2In` holds for `hIn := if W gC 2 4 = 1 then h0 else b2TableOfTrace W (W gC 2 3).toNat`:
    let hIn := if W gC 2 4 = 1 then h0 else b2TableOfTrace W (W gC 2 3).toNat
    have hInLimbs : ∀ l : Fin 4,
        let w0 := digestWord hIn ⟨l.val, by omega⟩
        let w4 := digestWord hIn ⟨4 + l.val, by omega⟩
        W gC 0 ⟨2 * l.val, by omega⟩ = Goldilocks.ofNat (w0.toNat % 2 ^ 32) ∧
        W gC 0 ⟨2 * l.val + 1, by omega⟩ = Goldilocks.ofNat (w0.toNat / 2 ^ 32) ∧
        W gC 0 ⟨2 * (4 + l.val), by omega⟩ = Goldilocks.ofNat (w4.toNat % 2 ^ 32) ∧
        W gC 0 ⟨2 * (4 + l.val) + 1, by omega⟩ = Goldilocks.ofNat (w4.toNat / 2 ^ 32) := fun l => by
      rcases hfl4 with h40 | h41
      · have hne1 : W gC 2 4 ≠ 1 := by rw [h40]; decide
        have hhInEq : hIn = b2TableOfTrace W (W gC 2 3).toNat := by simp [hIn, hne1]
        rw [hhInEq]
        have hOut := (A.b2.tagB2Out_sound (h := W gC 2 3) (l := Goldilocks.ofNat l.val)
          (lo0 := W gC 0 ⟨2 * l.val, by omega⟩) (hi0 := W gC 0 ⟨2 * l.val + 1, by omega⟩)
          (lo4 := W gC 0 ⟨2 * (4 + l.val), by omega⟩) (hi4 := W gC 0 ⟨2 * (4 + l.val) + 1, by omega⟩)
          (List.mem_flatMap.mpr
          ⟨gC, List.mem_finRange gC, by
            rw [hrowDC]; unfold dChainBusItems; dsimp only
            have hsub1 : W gC 2 7 - W gC 2 4 = 1 := by rw [h7, h40]; decide
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨⟨l.val / 2, by omega⟩, List.mem_finRange _, ?_⟩)))))
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases hp : l.val % 2 = 0
            · left; have h2 : 2 * (l.val / 2) = l.val := by omega
              simp only [hsub1, h2]
            · right; have h2 : 2 * (l.val / 2) + 1 = l.val := by omega
              simp only [hsub1, h2]⟩)).2.2.2.2.2.2.2
        rw [gl_ofNat_toNat_eq_of_lt (by have := l.isLt; unfold Goldilocks.order; omega)] at hOut
        unfold digest64LaneLimbs digest64Words at hOut
        unfold digestWord
        fin_cases l
        all_goals
          exact ⟨(congrArg Prod.fst hOut).symm, (congrArg (Prod.fst ∘ Prod.snd) hOut).symm,
                 (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hOut).symm,
                 (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hOut).symm⟩
      · have hhInEq : hIn = h0 := by simp [hIn, h41]
        rw [hhInEq]
        have hFix := (hRS.2.2.2.2.2.2.2.2 h41).2
        have hV7 := A.b2.hV7Circ (domId := 0) (h6Lo := W gC 0 12) (h6Hi := W gC 0 13)
          (h7Lo := W gC 0 14) (h7Hi := W gC 0 15) (List.mem_flatMap.mpr
            ⟨gC, List.mem_finRange gC, by
              rw [hrowDC]; unfold dChainBusItems; dsimp only; rw [h41, h8]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ List.mem_cons_self)))⟩)
        have hDom0 : blake2bDomainH0 0 = h0 := rfl
        have hDom0Lt : 0 < numBlake2bDomains := by decide
        have h00 : (0 : Goldilocks).toNat = 0 := rfl
        rw [h00, hDom0] at hV7
        have hFixK : ∀ k : Fin 6,
            W gC 0 ⟨2 * k.val, by omega⟩ = Goldilocks.ofNat ((digestWord h0 ⟨k.val, by omega⟩).toNat % 2 ^ 32) ∧
            W gC 0 ⟨2 * k.val + 1, by omega⟩ = Goldilocks.ofNat ((digestWord h0 ⟨k.val, by omega⟩).toNat / 2 ^ 32) := fun k => by
          have hk := hFix k
          have heqD := blake2bFixedH0Word_eq_domain 0 hDom0Lt k
          rw [hDom0] at heqD
          rw [heqD] at hk
          exact ⟨hk.1.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat])),
                 hk.2.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))⟩
        fin_cases l
        · exact ⟨(hFixK 0).1, (hFixK 0).2, (hFixK 4).1, (hFixK 4).2⟩
        · exact ⟨(hFixK 1).1, (hFixK 1).2, (hFixK 5).1, (hFixK 5).2⟩
        · exact ⟨(hFixK 2).1, (hFixK 2).2, hV7.2.1, hV7.2.2.1⟩
        · exact ⟨(hFixK 3).1, (hFixK 3).2, hV7.2.2.2.1, hV7.2.2.2.2⟩
    have hComp := (A.b2.b2In_implies_compress (hCur := W gC 2 2) (tLo := W gC 2 0) (f0 := W gC 2 1)
      (hIn := hIn) hfl1 (fun l => by
        have hL := hInLimbs l
        constructor <;> refine List.mem_flatMap.mpr ⟨gC, List.mem_finRange gC, ?_⟩
        · rw [hrowDC]; unfold dChainBusItems
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          left; simp only [h7, hL.1, hL.2.1]
        · rw [hrowDC]; unfold dChainBusItems
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          right; simp only [h7, hL.2.2.1, hL.2.2.2])).2.2
    have hf0Dec : (W gC 2 1 == 1) = decide (j + 1 = K) := by
      by_cases hlast : j + 1 = K
      · have h1 := hLastAndPub.1.mpr hlast; simp [h1, hlast]
      · have h0 : W gC 2 1 = 0 := by
          rcases hfl1 with h0 | h1
          · exact h0
          · exact absurd (hLastAndPub.1.mp h1) hlast
        have hne : (0 : Goldilocks) ≠ 1 := by decide
        simp [h0, hlast, hne]
    rw [htLoToNat, hf0Dec] at hComp
    refine ⟨hFirstIff, hLastAndPub.1, hLastAndPub.2, fun hjPos => ?_, hComp⟩
    have h40 : W gC 2 4 = 0 := by
      rcases hfl4 with h40 | h41
      · exact h40
      · exact absurd (hFirstIff.mp h41) (by omega)
    exact (hPrevMatch h40).2
  -- Step 5c: Downward induction from `j = K - 1` down to `0` under `¬ BadRomDagHash`!
  have hDown : ∀ (r : ℕ), r < K →
      ∀ gC : Fin (2 ^ (m - 2)), A.isDChain gC → W gC 2 6 = 1 → W gC 2 12 = Goldilocks.ofNat (K - 1 - r) →
        b2TableOfTrace W (W gC 2 2).toNat =
          Blake2b.compress (refPre (K - 1 - r)) (refBlock (K - 1 - r))
            (128 * (K - 1 - r + 1)).toUInt64 0 (decide (K - 1 - r + 1 = K)) ∧
        packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat = refBlock (K - 1 - r) := by
    intro r
    induction r with
    | zero =>
      intro hr gC hcC h6C hbC
      have hj : K - 1 - 0 < K := by omega
      have hLast : K - 1 - 0 + 1 = K := by omega
      have hC := hdChainCompress (K - 1 - 0) hj gC hcC h6C hbC
      have hTargetEq : b2TableOfTrace W (W gC 2 2).toNat =
          Blake2b.compress (refPre (K - 1 - 0)) (refBlock (K - 1 - 0))
            (128 * (K - 1 - 0 + 1)).toUInt64 0 (decide (K - 1 - 0 + 1 = K)) := by
        rw [hC.2.2.1 hLast, hPubDig, A.htargetDig,
            blake2b_hashWithInit_eq_chain h0 targetBytes K A.hK_ge (by omega) A.htargetSz]
        have hsub0 : K - 1 - 0 = K - 1 := by omega
        have hLast1 : K - 1 + 1 = K := by omega
        rw [hsub0, hLast1]
        simp only [refPre, refBlock, decide_true]
      have hCompEq := hC.2.2.2.2.symm.trans hTargetEq
      have hBlkEq : packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat =
          refBlock (K - 1 - 0) := by
        by_contra hne
        apply hNoColl
        refine ⟨gC, hcC, h6C, ?_, ?_, ?_⟩
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hj)]; exact hj
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hj)]; exact Or.inr hne
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hj)]; exact hCompEq
      exact ⟨hTargetEq, hBlkEq⟩
    | succ r ih =>
      intro hr gC hcC h6C hbC
      have hjSuccLt : K - 1 - r < K := by omega
      have hjLt : K - 1 - (r + 1) < K := by omega
      have hjPos : 0 < K - 1 - r := by omega
      have hjSub : K - 1 - r - 1 = K - 1 - (r + 1) := by omega
      obtain ⟨gNext, hcN, h6N, hbN, _, _⟩ := hBlkUniq (K - 1 - r) hjSuccLt
      have hih := ih (by omega) gNext hcN h6N hbN
      have hCN := hdChainCompress (K - 1 - r) hjSuccLt gNext hcN h6N hbN
      have hN40 : W gNext 2 4 = 0 := by
        rcases (A.dChain_romBlk_flags hcN).2.1 with h0' | h1'
        · exact h0'
        · exact absurd (hCN.1.mp h1') (by omega)
      have hNne1 : W gNext 2 4 ≠ 1 := by rw [hN40]; decide
      have hPrevHandle : W gNext 2 3 = W gC 2 2 :=
        hCN.2.2.2.1 hjPos gC hcC h6C (by rw [hjSub]; exact hbC)
      -- Since `¬ BadRomDagHash`, `gNext`'s `hIn` equals `refPre (K - 1 - r)`!
      have hInEq : b2TableOfTrace W (W gC 2 2).toNat = refPre (K - 1 - r) := by
        by_contra hne
        apply hNoColl
        refine ⟨gNext, hcN, h6N, ?_, ?_, ?_⟩
        · rw [hbN, gl_ofNat_toNat_eq_of_lt (hKord _ hjSuccLt)]; exact hjSuccLt
        · rw [hbN, gl_ofNat_toNat_eq_of_lt (hKord _ hjSuccLt)]
          left; simp only [hNne1, ↓reduceIte, hPrevHandle]; exact hne
        · rw [hbN, gl_ofNat_toNat_eq_of_lt (hKord _ hjSuccLt)]
          exact hCN.2.2.2.2.symm.trans hih.1
      have hNotLast : K - 1 - (r + 1) + 1 ≠ K := by omega
      have hRefUnfold : refPre (K - 1 - r) =
          Blake2b.compress (refPre (K - 1 - (r + 1))) (refBlock (K - 1 - (r + 1)))
            (128 * (K - 1 - (r + 1) + 1)).toUInt64 0 (decide (K - 1 - (r + 1) + 1 = K)) := by
        have hstepEq : K - 1 - r = (K - 1 - (r + 1)) + 1 := by omega
        rw [hstepEq]
        simp only [refPre, blake2bChainDigest, hNotLast, decide_false]
      have hTargetEq : b2TableOfTrace W (W gC 2 2).toNat =
          Blake2b.compress (refPre (K - 1 - (r + 1))) (refBlock (K - 1 - (r + 1)))
            (128 * (K - 1 - (r + 1) + 1)).toUInt64 0 (decide (K - 1 - (r + 1) + 1 = K)) :=
        hInEq.trans hRefUnfold
      have hCC := hdChainCompress (K - 1 - (r + 1)) hjLt gC hcC h6C hbC
      have hCompEq := hCC.2.2.2.2.symm.trans hTargetEq
      have hBlkEq : packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gC 2 2).toNat =
          refBlock (K - 1 - (r + 1)) := by
        by_contra hne
        apply hNoColl
        refine ⟨gC, hcC, h6C, ?_, ?_, ?_⟩
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hjLt)]; exact hjLt
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hjLt)]; exact Or.inr hne
        · rw [hbC, gl_ofNat_toNat_eq_of_lt (hKord _ hjLt)]; exact hCompEq
      exact ⟨hTargetEq, hBlkEq⟩
  -- Step 5d: Extract exact 16-byte word-pair for EVERY `isAuthRow` row `gR`!
  intro gR hgR
  have hIdxLt := A.authRow_idx_lt hgR
  have ⟨hBlkEq, hSlotEq, hBlkLt⟩ := A.authRow_blk_slot_exact hgR
  let j := (W gR 0 4).toNat
  obtain ⟨gC, hcC, h6C, hbC, _, hallR⟩ := hBlkUniq j hBlkLt
  have hSameH : W gR 0 3 = W gC 2 2 := hallR gR hgR (gl_toNat_ofNat_self _).symm
  have hr : K - 1 - j < K := by omega
  have hDownJ := hDown (K - 1 - j) hr gC hcC h6C (by
    have hjEq : K - 1 - (K - 1 - j) = j := by omega
    rw [hjEq]; exact hbC)
  have hPackBlk : packTableBlock (packTableOfTrace W (fun g => A.b2.isSM g 0)) (W gR 0 3).toNat =
      Blake2b.bytesBlock targetBytes (128 * j) := by
    have hjEq : K - 1 - (K - 1 - j) = j := by omega
    rw [hSameH, ← hjEq]; exact hDownJ.2
  have hSlotLt : (W gR 0 5).toNat < 8 := (A.hAuthRow gR hgR).2.1
  have hWords := bytesBlock_slot_words (s := ⟨(W gR 0 5).toNat, hSlotLt⟩) hPackBlk
  have hOffEq : 128 * j + 16 * (W gR 0 5).toNat = 16 * (W gR 0 0).toNat := by omega
  rw [hOffEq] at hWords
  exact ⟨hIdxLt, hBlkEq, hSlotEq, hWords⟩

end SharedAuthTrace

end Cryptix.CertiWHIR.Exec.TraceExtract
