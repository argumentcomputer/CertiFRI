import CryptixProofs.CertiWHIR.Exec.TraceExtract.LogUpBusExtract

/-!
# Boundary 1, Stage 1F-a: Base-Field Balanced Bus Algebra, DAG Flow & Lookup Extractions

Extracts concrete combinatorial invariants directly from
`Cryptix.CertiFRI.Stark.Model.Balanced (bus.map GlBusItem.toModel)` over `Goldilocks`:

1. **Tag-Arity Partition & `ZMod p` Sum-Zero (`glBus_sum_zero_at`, `glBus_exists_other_of_const_client`):**
   Every bus tag `1..25` has a unique fixed payload arity `tagArity tag`, so `fpPoly` equality
   splits `Model.Balanced` cleanly into exact `(tag, vals)` buckets over `GoldilocksField`.
2. **Signed Public Boundary Bridge (`signedPubGlItems`):**
   Proves `hop3SignedPubEntries`, `hop4SignedPubEntries`, and `hop4WhirVerSignedPubEntriesOpt`
   are pure base-field well-typed bus multisets matching `negSignedPubBusItems` identically.
3. **Exact `ℤ` Net-Flow & Zero-Ghost-Cycle DAG Theorems (`glBus_netFlowInt_eq_zero`,
   `dag_flow_unique_chain`, `dag_flow_zero_ghost_exec`, `offline_ram_mem_sound`):**
   Eliminates ghost rows on `TAG_ROM_CHAIN`, `TAG_MEM_INIT`, `TAG_CPU_EXEC`, `TAG_FSM_EXEC`
   and proves BOTH automatic `addr < memSize` AND exact chronological `mem_consistent` on
   `TAG_MEM` for any trace length `2^(m-2) ≪ p`.
4. **Lookup Table Extractions (`TAG_XOR`, `TAG_CARRY4`, `TAG_V7_CIRC`, `TAG_PHASE_CFG`):**
   Extracts byte-XOR (`< 256`, `< 128`, `< 16`), 4-lane carry (`≤ 2`), domain `H0` (`< 24`),
   and `PhaseProgLut(2048)` entries from balanced `CoreChipAir` v2 and `WhirVerAir` traces.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Fixed Tag Arities, `GlBusWellTyped` & Base-Field `Model.Balanced` Reduction -/

/-- Exact fixed payload length of every LogUp bus tag `1..25`. -/
def tagArity : ℕ → ℕ
  | 1  => 3   -- tagXor
  | 2  => 4   -- tagCarry4
  | 3  => 6   -- tagMsgPair
  | 4  => 7   -- tagB2In
  | 5  => 5   -- tagB2HCarry
  | 6  => 6   -- tagB2Out
  | 7  => 6   -- tagExt5Bus
  | 8  => 5   -- tagU64Pack
  | 9  => 5   -- tagPubIo
  | 10 => 6   -- tagV7Circ
  | 13 => 11  -- tagCpuExec
  | 14 => 6   -- tagRom
  | 15 => 7   -- tagMem
  | 16 => 1   -- tagMemInit
  | 17 => 1   -- tagRomChain
  | 18 => 2   -- tagRomBlkAuth
  | 19 => 3   -- tagRomHashChain
  | 20 => 6   -- tagB2Call
  | 21 => 5   -- tagB2MerkleCall
  | 22 => 7   -- tagPackCall
  | 23 => 16  -- tagFsmExec
  | 24 => 6   -- tagPhaseCfg
  | 25 => 4   -- tagDagOp
  | _  => 0

/-- Every item in `bus` carries a valid tag `1..25` with exact arity `tagArity tag`. -/
def GlBusWellTyped (bus : List GlBusItem) : Prop :=
  ∀ it ∈ bus, 1 ≤ it.2.1 ∧ it.2.1 ≤ 25 ∧ it.2.2.length = tagArity it.2.1

theorem glBusWellTyped_append {a b : List GlBusItem}
    (ha : GlBusWellTyped a) (hb : GlBusWellTyped b) : GlBusWellTyped (a ++ b) := fun it hit =>
  (List.mem_append.mp hit).elim (ha it) (hb it)

private theorem nat_cast_fp5_inj {a b : ℕ} (ha : a < Goldilocks.order) (hb : b < Goldilocks.order)
    (h : (a : Fp5Model) = (b : Fp5Model)) : a = b := by
  have hc0 : (a : GoldilocksField) = (b : GoldilocksField) := by
    have h1 : (a : Fp5Model) = Fp5Model.embed (a : GoldilocksField) :=
      (map_natCast Fp5Model.embedHom a).symm
    have h2 : (b : Fp5Model) = Fp5Model.embed (b : GoldilocksField) :=
      (map_natCast Fp5Model.embedHom b).symm
    rw [h1, h2] at h
    exact congrArg Fp5Model.c0 h
  have hv := congrArg ZMod.val hc0
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hv

private theorem fpPoly_coeff_zero (xs : List Fp5Model) :
    (fpPoly xs).coeff 0 = xs.headD 0 := by
  cases xs with
  | nil => simp [fpPoly]
  | cons a tl =>
    simp [fpPoly, Polynomial.coeff_C]

/-- Two well-typed `GlBusItem`s have equal fingerprint polynomials iff they have identical
`(tag, vals)` tuples! -/
theorem glBus_fpPoly_eq_iff {t1 t2 : ℕ} {v1 v2 : List Goldilocks}
    (ht1 : t1 ≤ 25) (ht2 : t2 ≤ 25)
    (hl1 : v1.length = tagArity t1) (hl2 : v2.length = tagArity t2) :
    fpPoly ((t1 : Fp5Model) :: v1.map glM) = fpPoly ((t2 : Fp5Model) :: v2.map glM) ↔
    t1 = t2 ∧ v1 = v2 := by
  constructor
  · intro hfp
    have hc0 := congrArg (fun p : Fp5Model[X] => p.coeff 0) hfp
    rw [fpPoly_coeff_zero, fpPoly_coeff_zero] at hc0
    simp only [List.headD_cons] at hc0
    have hp25 : 25 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hteq : t1 = t2 := nat_cast_fp5_inj (by omega) (by omega) hc0
    subst hteq
    have hlen : ((t1 : Fp5Model) :: v1.map glM).length = ((t1 : Fp5Model) :: v2.map glM).length := by
      simp [hl1, hl2]
    have hlist := (fpPoly_eq_iff_of_length_eq hlen).mp hfp
    have hmap : v1.map glM = v2.map glM := (List.cons.inj hlist).2
    exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ h => glM_injective h) hmap⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Exact `ZMod Goldilocks.order` balance at every well-typed `(tag, vals)` bucket! -/
theorem glBus_sum_zero_at {bus : List GlBusItem} (hwt : GlBusWellTyped bus)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (bus.map GlBusItem.toModel))
    (tag : ℕ) (htag : tag ≤ 25) (vals : List Goldilocks) (hlen : vals.length = tagArity tag) :
    ((bus.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)).map
      (fun it => it.1.toZMod)).sum = 0 := by
  let q : Fp5Model[X] := fpPoly ((tag : Fp5Model) :: vals.map glM)
  have hq := hbal q
  have hfilt : ∀ (l : List GlBusItem)
      (dec : ∀ x : Fp5Model × List Fp5Model, Decidable (fpPoly x.2 = q)),
      GlBusWellTyped l →
      (((l.map GlBusItem.toModel).filter fun it => @decide _ (dec it)).map Prod.fst).sum =
      Fp5Model.embedHom
        (((l.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)).map
          (fun it => it.1.toZMod)).sum) := by
    intro l dec
    induction l with
    | nil => intro _; simp [Fp5Model.embedHom_apply]; rfl
    | cons a tl ih =>
      intro hwtL
      have ha := hwtL a List.mem_cons_self
      have htl : GlBusWellTyped tl := fun x hx => hwtL x (List.mem_cons_of_mem a hx)
      have hiff : fpPoly a.toModel.2 = q ↔ a.2.1 = tag ∧ a.2.2 = vals :=
        glBus_fpPoly_eq_iff ha.2.1 htag ha.2.2 hlen
      have hdec : @decide _ (dec a.toModel) = decide (a.2.1 = tag ∧ a.2.2 = vals) := by
        by_cases h : a.2.1 = tag ∧ a.2.2 = vals
        · have hfp : fpPoly a.toModel.2 = q := hiff.mpr h
          rw [decide_eq_true h, @decide_eq_true _ (dec a.toModel) hfp]
        · have hfp : fpPoly a.toModel.2 ≠ q := fun h' => h (hiff.mp h')
          rw [decide_eq_false h, @decide_eq_false _ (dec a.toModel) hfp]
      simp only [List.map_cons, List.filter_cons, hdec]
      cases decide (a.2.1 = tag ∧ a.2.2 = vals)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih htl
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, map_add, ih htl]
        rfl
  have h0 : Fp5Model.embedHom
      (((bus.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)).map
        (fun it => it.1.toZMod)).sum) = 0 :=
    (hfilt bus _ hwt).symm.trans hq
  have hc0 := congrArg Fp5Model.c0 h0
  simpa [Fp5Model.embedHom_apply] using hc0

/-- **Generic Client-Requires-Server Lookup Lemma (`+c` constant client multiplicity):**
Whenever `bus` is well-typed and balanced, at least one item in `bus` matches `(tag, vals)`
with client multiplicity `c`, every matching item EITHER has multiplicity `c` OR satisfies `P`,
and `c ≠ 0` with `c.toNat * bus.length < Goldilocks.order` (or `(-c).toNat * bus.length < p`),
there MUST exist a server item `it ∈ bus` matching `(tag, vals)` and satisfying `P it`! -/
theorem glBus_exists_server_of_const_client {bus : List GlBusItem} (hwt : GlBusWellTyped bus)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (bus.map GlBusItem.toModel))
    (tag : ℕ) (htag : tag ≤ 25) (vals : List Goldilocks) (hlen : vals.length = tagArity tag)
    (c : Goldilocks) (hc : c ≠ 0) (P : GlBusItem → Prop)
    (hbound : c.toNat * bus.length < Goldilocks.order ∨ (-c).toNat * bus.length < Goldilocks.order)
    (hex : ∃ it ∈ bus, it.2.1 = tag ∧ it.2.2 = vals ∧ it.1 = c)
    (honly : ∀ it ∈ bus, it.2.1 = tag → it.2.2 = vals → it.1 = c ∨ it.1 = 0 ∨ P it) :
    ∃ it ∈ bus, it.2.1 = tag ∧ it.2.2 = vals ∧ P it := by
  by_contra hno
  push Not at hno
  have hsum0 := glBus_sum_zero_at hwt hbal tag htag vals hlen
  let filt := bus.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)
  let nz := filt.filter fun it => decide (it.1 = c)
  have hsum_eq : (filt.map fun it => it.1.toZMod).sum = (nz.length : GoldilocksField) * c.toZMod := by
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.1 = c ∨ it.1 = 0) →
        (l.map fun it => it.1.toZMod).sum =
          ((l.filter fun it => decide (it.1 = c)).length : GoldilocksField) * c.toZMod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        have htl := ih fun x hx => hall x (List.mem_cons_of_mem a hx)
        rcases hall a List.mem_cons_self with h1 | h0
        · simp [h1, htl]; ring
        · have h0c : (0 : Goldilocks) ≠ c := hc.symm
          simp [h0, h0c, Goldilocks.toZMod_zero, htl]
    refine haux filt fun it hit => ?_
    rcases List.mem_filter.mp hit with ⟨hmem, hdec⟩
    obtain ⟨ht, hv⟩ := of_decide_eq_true hdec
    rcases honly it hmem ht hv with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 (hno it hmem ht hv)
  rw [hsum_eq] at hsum0
  have hpos : 0 < nz.length := by
    rcases hex with ⟨it, hit, ht, hv, h1⟩
    exact List.length_pos_iff_exists_mem.mpr
      ⟨it, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hit, decide_eq_true ⟨ht, hv⟩⟩, decide_eq_true h1⟩⟩
  have hle : nz.length ≤ bus.length :=
    le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  have hcZ : c.toZMod ≠ 0 := fun hz => hc (toZMod_injective (hz.trans Goldilocks.toZMod_zero.symm))
  have hnzZ : (nz.length : GoldilocksField) = 0 := by
    rcases mul_eq_zero.mp hsum0 with h | h
    · exact h
    · exact absurd h hcZ
  have hltP : nz.length < Goldilocks.order := by
    rcases hbound with hb | hb
    · have hcpos : 1 ≤ c.toNat := by
        by_contra h0
        have hc0 : c.toNat = 0 := by omega
        apply hc; apply toZMod_injective
        rw [Goldilocks.toZMod_zero]
        have := gl_toNat_eq_toZMod_val c
        have hz : c.toZMod.val = 0 := by omega
        have hcast := ZMod.natCast_zmod_val c.toZMod
        rw [hz, Nat.cast_zero] at hcast
        exact hcast.symm
      have h1 : 1 * nz.length ≤ c.toNat * bus.length := Nat.mul_le_mul hcpos hle
      omega
    · have hcpos : 1 ≤ (-c).toNat := by
        by_contra h0
        have hc0 : (-c).toNat = 0 := by omega
        apply hc; apply toZMod_injective
        rw [Goldilocks.toZMod_zero]
        have := gl_toNat_eq_toZMod_val (-c)
        have hz : (-c).toZMod.val = 0 := by omega
        have hcast := ZMod.natCast_zmod_val (-c).toZMod
        rw [hz, Nat.cast_zero] at hcast
        have hn : (-c).toZMod = 0 := hcast.symm
        rw [Goldilocks.toZMod_neg, neg_eq_zero] at hn
        exact hn
      have h1 : 1 * nz.length ≤ (-c).toNat * bus.length := Nat.mul_le_mul hcpos hle
      omega
  have hv := congrArg ZMod.val hnzZ
  rw [ZMod.val_natCast_of_lt hltP, ZMod.val_zero] at hv
  omega

/-! ### Signed Public Boundary Entries as Pure Base-Field `GlBusItem`s -/

/-- A `SignedPubEntry` whose multiplicity is `±1` and every payload coordinate is embedded from `Goldilocks`. -/
def signedPubEntryIsBaseField (e : SignedPubEntry) : Prop :=
  (e.mult = 1 ∨ e.mult = -1) ∧
  1 ≤ e.tag ∧ e.tag ≤ 25 ∧ e.vals.length = tagArity e.tag ∧
  ∀ v ∈ e.vals, v = GoldilocksExt5.embed v.c0

/-- Pure base-field negated `GlBusItem` corresponding to a `SignedPubEntry`. -/
def signedPubEntryToGl (e : SignedPubEntry) : GlBusItem :=
  (if e.mult = 1 then (-1 : Goldilocks) else (1 : Goldilocks), e.tag, e.vals.map fun v => v.c0)

/-- Pure base-field negated `GlBusItem` list for an array of `SignedPubEntry`s. -/
def negSignedPubGlItems (entries : Array SignedPubEntry) : List GlBusItem :=
  entries.toList.map signedPubEntryToGl

theorem negSignedPubGlItems_wellTyped (entries : Array SignedPubEntry)
    (hbf : ∀ e ∈ entries.toList, signedPubEntryIsBaseField e) :
    GlBusWellTyped (negSignedPubGlItems entries) := by
  intro it hit
  rcases List.mem_map.mp hit with ⟨e, he, rfl⟩
  have hb := hbf e he
  exact ⟨hb.2.1, hb.2.2.1, by simp [signedPubEntryToGl, hb.2.2.2.1]⟩

theorem negSignedPubGlItems_toModel (entries : Array SignedPubEntry)
    (hbf : ∀ e ∈ entries.toList, signedPubEntryIsBaseField e) :
    (negSignedPubGlItems entries).map GlBusItem.toModel = negSignedPubBusItems entries := by
  unfold negSignedPubGlItems negSignedPubBusItems
  have hfilt : entries.toList.filter (fun e => e.mult != 0) = entries.toList :=
    List.filter_eq_self.mpr fun e he => by
      rcases (hbf e he).1 with h1 | hm1
      · simp [h1]
      · simp [hm1]
  rw [hfilt, List.map_map]
  refine List.map_congr_left fun e he => ?_
  have hb := hbf e he
  simp only [Function.comp_apply, GlBusItem.toModel, signedPubEntryToGl]
  refine Prod.ext ?_ (congrArg (List.cons (e.tag : Fp5Model)) ?_)
  · rcases hb.1 with h1 | hm1
    · simp only [h1, ↓reduceIte, Int.cast_one]
      rw [glM_neg, glM_one']
    · have hne : (-1 : ℤ) ≠ 1 := by decide
      simp only [hm1, hne, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg]
      exact glM_one'
  · rw [List.map_map]
    refine List.map_congr_left fun v hv => ?_
    have hvE := hb.2.2.2.2 v hv
    conv_rhs => rw [hvE]
    exact (ext5_toModel_embed_gl v.c0).symm

private theorem ext5OfNat_isEmbed (n : ℕ) : ext5OfNat n = GoldilocksExt5.embed (ext5OfNat n).c0 := rfl

private theorem signedPubEntry_bf {m : ℤ} {t : ℕ} {vs : List GoldilocksExt5}
    (hm : m = 1 ∨ m = -1) (h1 : 1 ≤ t) (h2 : t ≤ 25) (h3 : vs.length = tagArity t)
    (h4 : ∀ v ∈ vs, v = GoldilocksExt5.embed v.c0) :
    signedPubEntryIsBaseField ⟨m, t, vs⟩ := ⟨hm, h1, h2, h3, h4⟩

private theorem digest64SignedPubEntries_isBaseField (base : ℕ) (d : Digest64) :
    ∀ e ∈ (digest64SignedPubEntries base d).toList, signedPubEntryIsBaseField e := by
  intro e he
  unfold digest64SignedPubEntries digest64PubIoTuples at he
  simp only [Array.toList_map, List.mem_map, Array.mem_toList_iff, Array.mem_ofFn] at he
  rcases he with ⟨_, ⟨k, rfl⟩, rfl⟩
  refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact ext5OfNat_isEmbed _

theorem microVmBoundaryEntries_isBaseField (cfg : CoreProgramConfig) :
    ∀ e ∈ (microVmBoundaryEntries cfg).toList, signedPubEntryIsBaseField e := by
  intro e he
  unfold microVmBoundaryEntries at he
  simp only [Array.toList_append, List.mem_append] at he
  rcases he with h1 | h2
  · exact digest64SignedPubEntries_isBaseField _ _ e h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine signedPubEntry_bf (Or.inr rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine signedPubEntry_bf (Or.inr rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · refine signedPubEntry_bf (Or.inr rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl

theorem hop3SignedPubEntries_isBaseField (cfg : CoreProgramConfig) (innerVk claim : Digest64) :
    ∀ e ∈ (hop3SignedPubEntries cfg innerVk claim).toList, signedPubEntryIsBaseField e := by
  intro e he
  unfold hop3SignedPubEntries at he
  simp only [Array.toList_append, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · exact digest64SignedPubEntries_isBaseField _ _ e h1
  · exact digest64SignedPubEntries_isBaseField _ _ e h2
  · exact microVmBoundaryEntries_isBaseField cfg e h3

theorem whirVerBoundaryEntries_isBaseField (cfg : WhirVerConfig) :
    ∀ e ∈ (whirVerBoundaryEntries cfg).toList, signedPubEntryIsBaseField e := by
  intro e he
  unfold whirVerBoundaryEntries at he
  simp only [Array.toList_append, List.mem_append] at he
  rcases he with h1 | h2
  · exact digest64SignedPubEntries_isBaseField _ _ e h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine signedPubEntry_bf (Or.inr rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      rcases List.mem_replicate.mp hv with ⟨_, rfl⟩; rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      rcases List.mem_cons.mp hv with rfl | h2
      · rfl
      · rcases List.mem_cons.mp h2 with rfl | h3
        · rfl
        · rcases List.mem_replicate.mp h3 with ⟨_, rfl⟩; rfl
    · refine signedPubEntry_bf (Or.inr rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · refine signedPubEntry_bf (Or.inr rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl
    · refine signedPubEntry_bf (Or.inl rfl) (by decide) (by decide) rfl (fun v hv => ?_)
      simp only [List.mem_singleton] at hv; subst hv; rfl

theorem hop4WhirVerSignedPubEntriesOpt_isBaseField (cfg : WhirVerConfig)
    (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64) :
    ∀ e ∈ (hop4WhirVerSignedPubEntriesOpt cfg innerVk claim hop3Vk hop4aVk?).toList,
      signedPubEntryIsBaseField e := by
  intro e he
  unfold hop4WhirVerSignedPubEntriesOpt at he
  simp only [Array.toList_append, List.mem_append] at he
  rcases he with (((h1 | h2) | h3) | h4) | h5
  · exact digest64SignedPubEntries_isBaseField _ _ e h1
  · exact digest64SignedPubEntries_isBaseField _ _ e h2
  · exact digest64SignedPubEntries_isBaseField _ _ e h3
  · cases hop4aVk? with
    | none => simp at h4
    | some h4a => exact digest64SignedPubEntries_isBaseField _ _ e h4
  · exact whirVerBoundaryEntries_isBaseField cfg e h5

/-! ### Structural `∀ it ∈ bus, P it` Combinators & Per-Chip `WellTyped` + Tag-Set Lemmas -/

theorem mem_all_nil {P : GlBusItem → Prop} : ∀ it ∈ ([] : List GlBusItem), P it :=
  fun _ h => nomatch h

theorem mem_all_cons {P : GlBusItem → Prop} {a : GlBusItem} {l : List GlBusItem}
    (ha : P a) (hl : ∀ it ∈ l, P it) : ∀ it ∈ a :: l, P it := fun it h =>
  (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl it)

theorem mem_all_append {P : GlBusItem → Prop} {a b : List GlBusItem}
    (ha : ∀ it ∈ a, P it) (hb : ∀ it ∈ b, P it) : ∀ it ∈ a ++ b, P it := fun it h =>
  (List.mem_append.mp h).elim (ha it) (hb it)

theorem mem_all_map {α : Type*} {P : GlBusItem → Prop} {l : List α} {f : α → GlBusItem}
    (hf : ∀ x ∈ l, P (f x)) : ∀ it ∈ l.map f, P it := fun it h => by
  rcases List.mem_map.mp h with ⟨x, hx, rfl⟩; exact hf x hx

theorem mem_all_flatMap {α : Type*} {P : GlBusItem → Prop} {l : List α} {f : α → List GlBusItem}
    (hf : ∀ x ∈ l, ∀ it ∈ f x, P it) : ∀ it ∈ l.flatMap f, P it := fun it h => by
  rcases List.mem_flatMap.mp h with ⟨x, hx, hmem⟩; exact hf x hx it hmem

/-- Every item in `l` is well-typed AND its tag belongs to `tags`. -/
def GlBusInTags (tags : List ℕ) (l : List GlBusItem) : Prop :=
  ∀ it ∈ l, 1 ≤ it.2.1 ∧ it.2.1 ≤ 25 ∧ it.2.2.length = tagArity it.2.1 ∧ it.2.1 ∈ tags

theorem glBusInTags_wellTyped {tags : List ℕ} {l : List GlBusItem}
    (h : GlBusInTags tags l) : GlBusWellTyped l := fun it hit =>
  let ⟨h1, h2, h3, _⟩ := h it hit; ⟨h1, h2, h3⟩

theorem glBusInTags_mem {tags : List ℕ} {l : List GlBusItem}
    (h : GlBusInTags tags l) {it : GlBusItem} (hit : it ∈ l) : it.2.1 ∈ tags :=
  (h it hit).2.2.2

theorem glBusInTags_ne {tags : List ℕ} {l : List GlBusItem} {t : ℕ}
    (h : GlBusInTags tags l) (ht : t ∉ tags) {it : GlBusItem} (hit : it ∈ l) : it.2.1 ≠ t :=
  fun heq => ht (heq ▸ (h it hit).2.2.2)

private theorem glBusItem_inTags {c : Goldilocks} {t : ℕ} {vs : List Goldilocks} {tags : List ℕ}
    (h1 : 1 ≤ t) (h2 : t ≤ 25) (h3 : vs.length = tagArity t) (h4 : t ∈ tags) :
    1 ≤ (c, t, vs).2.1 ∧ (c, t, vs).2.1 ≤ 25 ∧
    (c, t, vs).2.2.length = tagArity (c, t, vs).2.1 ∧ (c, t, vs).2.1 ∈ tags :=
  ⟨h1, h2, h3, h4⟩

macro "gl_in_tags" : tactic =>
  `(tactic| (
    repeat first
      | exact mem_all_nil
      | refine mem_all_append ?_ ?_
      | refine mem_all_cons (glBusItem_inTags (by decide) (by decide) rfl (by decide)) ?_
      | refine mem_all_map (fun _ _ => glBusItem_inTags (by decide) (by decide) rfl (by decide))
      | refine mem_all_flatMap (fun _ _ => ?_)
  ))

theorem gCallBusItems_inTags (xHi : Array Goldilocks) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    GlBusInTags [tagXor, tagCarry4, tagMsgPair, tagB2In] (gCallBusItems xHi w sIn) := by
  unfold gCallBusItems; gl_in_tags

theorem b2InitBusItems_inTags (xHi : Array Goldilocks) (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagB2In, tagB2HCarry] (b2InitBusItems xHi w) := by
  unfold b2InitBusItems; gl_in_tags

theorem b2FinBusItems_inTags (xHi : Array Goldilocks) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    GlBusInTags [tagXor, tagB2HCarry, tagB2Out] (b2FinBusItems xHi w sIn) := by
  unfold b2FinBusItems; gl_in_tags

theorem ext5DagBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagExt5Bus, tagDagOp] (ext5DagBusItems w) := by
  unfold ext5DagBusItems; gl_in_tags

theorem tableBusItems_inTags (xHi : Array Goldilocks) (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagCarry4, tagV7Circ] (tableBusItems xHi w) := by
  unfold tableBusItems; gl_in_tags

theorem whirVerTableBusItems_inTags (g : ℕ) (xHi : Array Goldilocks) (phaseTable : Array PhaseEntry) (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagCarry4, tagV7Circ, tagPhaseCfg] (whirVerTableBusItems g xHi phaseTable w) := by
  unfold whirVerTableBusItems
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := tableBusItems_inTags xHi w it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem cpuSharedBusItems_inTags (w : MacroRow Goldilocks) (eC eN : Fin 5 → Goldilocks) :
    GlBusInTags [tagCpuExec, tagRom, tagXor] (cpuSharedBusItems w eC eN) := by
  unfold cpuSharedBusItems; gl_in_tags

theorem cpuAluBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagCpuExec, tagRom, tagXor] (cpuAluBusItems w) :=
  cpuSharedBusItems_inTags _ _ _

theorem cpuMemExtBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagCpuExec, tagRom, tagXor, tagMem] (cpuMemExtBusItems w) := by
  unfold cpuMemExtBusItems
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := cpuSharedBusItems_inTags w _ _ it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem cpuIoBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagCpuExec, tagRom, tagXor, tagPubIo, tagB2Call, tagB2MerkleCall, tagPackCall, tagB2Out]
      (cpuIoBusItems w) := by
  unfold cpuIoBusItems
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := cpuSharedBusItems_inTags w _ _ it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem sRomBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagRom, tagRomChain, tagU64Pack, tagRomBlkAuth] (sRomBusItems w) := by
  unfold sRomBusItems; gl_in_tags

theorem sMemBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagMemInit, tagMem] (sMemBusItems w) := by
  unfold sMemBusItems; gl_in_tags

theorem msgScheduleBusItems_inTags (q : Fin 4) (w : MacroRow Goldilocks) :
    GlBusInTags [tagMsgPair, tagU64Pack] (msgScheduleBusItems q w) := by
  unfold msgScheduleBusItems; gl_in_tags

theorem dMerkleBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagB2In, tagB2Out, tagU64Pack, tagB2MerkleCall] (dMerkleBusItems w) := by
  unfold dMerkleBusItems
  generalize digest64Words (blake2bDomainH0 5) = h0W
  generalize digest64Words (blake2bDomainH0 11) = h0V
  gl_in_tags

theorem whirVerDMerkleBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagB2In, tagB2Out, tagU64Pack, tagB2MerkleCall] (whirVerDMerkleBusItems w) := by
  unfold whirVerDMerkleBusItems
  generalize digest64Words (blake2bDomainH0 5) = h0W
  gl_in_tags

theorem dPackBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagU64Pack, tagPackCall] (dPackBusItems w) := by
  unfold dPackBusItems; gl_in_tags

theorem dChainBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagB2In, tagB2Out, tagV7Circ, tagB2Call, tagPackCall, tagU64Pack, tagRomBlkAuth, tagRomHashChain]
      (dChainBusItems w) := by
  unfold dChainBusItems; gl_in_tags

theorem dPubBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagB2Out, tagPubIo, tagRomHashChain] (dPubBusItems w) := by
  unfold dPubBusItems; gl_in_tags

theorem fsmHeaderBusItems_inTags (w : MacroRow Goldilocks) (eN yN : Fin 5 → Goldilocks) :
    GlBusInTags [tagFsmExec, tagPhaseCfg, tagXor] (fsmHeaderBusItems w eN yN) := by
  unfold fsmHeaderBusItems; gl_in_tags

theorem fsmMathABusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagFsmExec, tagPhaseCfg, tagXor, tagMem] (fsmMathABusItems w) := by
  unfold fsmMathABusItems
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := fsmHeaderBusItems_inTags w _ _ it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem fsmMerkleBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagFsmExec, tagPhaseCfg, tagXor, tagMem, tagPackCall] (fsmMerkleBusItems w) := by
  unfold fsmMerkleBusItems
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := fsmHeaderBusItems_inTags w _ _ it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem fsmMathBBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagFsmExec, tagPhaseCfg, tagXor, tagMem] (fsmMathBBusItems w) := by
  unfold fsmMathBBusItems
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := fsmHeaderBusItems_inTags w _ _ it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem fsmChBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagFsmExec, tagPhaseCfg, tagXor, tagMem, tagPubIo, tagB2Call, tagB2MerkleCall,
      tagPackCall, tagB2Out, tagExt5Bus] (fsmChBusItems w) := by
  unfold fsmChBusItems
  generalize fsmChOh w = oh
  refine mem_all_append (fun it h => ?_) ?_
  · have ⟨h1, h2, h3, h4⟩ := fsmHeaderBusItems_inTags w _ _ it h
    exact ⟨h1, h2, h3, by simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; rcases h4 with h | h | h <;> simp [h]⟩
  · gl_in_tags

theorem sDagAuthBusItems_inTags (w : MacroRow Goldilocks) :
    GlBusInTags [tagXor, tagRomChain, tagU64Pack, tagRomBlkAuth, tagDagOp, tagExt5Bus]
      (sDagAuthBusItems w) := by
  unfold sDagAuthBusItems; gl_in_tags

theorem coreTraceBusItems_wellTyped {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) :
    GlBusWellTyped (coreTraceBusItems W) :=
  mem_all_flatMap fun g _ => by
    unfold coreRowBusItems; dsimp only
    cases coreRowModeOf (W g)
    · exact glBusInTags_wellTyped (gCallBusItems_inTags _ _ _)
    · exact glBusInTags_wellTyped (b2InitBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (b2FinBusItems_inTags _ _ _)
    · exact glBusInTags_wellTyped (tableBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (cpuAluBusItems_inTags _)
    · exact glBusInTags_wellTyped (cpuMemExtBusItems_inTags _)
    · exact glBusInTags_wellTyped (cpuIoBusItems_inTags _)
    · exact glBusInTags_wellTyped (sRomBusItems_inTags _)
    · exact glBusInTags_wellTyped (sMemBusItems_inTags _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (dMerkleBusItems_inTags _)
    · exact glBusInTags_wellTyped (dPackBusItems_inTags _)
    · exact glBusInTags_wellTyped (dChainBusItems_inTags _)
    · exact glBusInTags_wellTyped (dPubBusItems_inTags _)

theorem whirVerTraceBusItems_wellTyped {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) :
    GlBusWellTyped (whirVerTraceBusItems phaseTable W) :=
  mem_all_flatMap fun g _ => by
    unfold whirVerRowBusItems; dsimp only
    cases whirVerRowModeOf (W g)
    · exact glBusInTags_wellTyped (gCallBusItems_inTags _ _ _)
    · exact glBusInTags_wellTyped (b2InitBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (b2FinBusItems_inTags _ _ _)
    · exact glBusInTags_wellTyped (ext5DagBusItems_inTags _)
    · exact glBusInTags_wellTyped (whirVerTableBusItems_inTags _ _ _ _)
    · exact glBusInTags_wellTyped (fsmMathABusItems_inTags _)
    · exact glBusInTags_wellTyped (fsmMerkleBusItems_inTags _)
    · exact glBusInTags_wellTyped (fsmMathBBusItems_inTags _)
    · exact glBusInTags_wellTyped (fsmChBusItems_inTags _)
    · exact glBusInTags_wellTyped (sDagAuthBusItems_inTags _)
    · exact glBusInTags_wellTyped (sMemBusItems_inTags _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (msgScheduleBusItems_inTags _ _)
    · exact glBusInTags_wellTyped (whirVerDMerkleBusItems_inTags _)
    · exact glBusInTags_wellTyped (dPackBusItems_inTags _)
    · exact glBusInTags_wellTyped (dChainBusItems_inTags _)
    · exact glBusInTags_wellTyped (dPubBusItems_inTags _)

/-! ## 2. Exact `ℤ` Net-Flow Bridge, Zero-Ghost-Cycle DAG & Offline RAM Soundness -/

/-- Exact integer weight (`+1`, `-1`, or `0`) for a `±1/0` `Goldilocks` multiplicity. -/
def glSignInt (c : Goldilocks) : ℤ :=
  if c = 1 then 1 else if c = -1 then -1 else 0

theorem glSignInt_cast (c : Goldilocks) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    ((glSignInt c : ℤ) : GoldilocksField) = c.toZMod := by
  have h01 : (0 : Goldilocks) ≠ (1 : Goldilocks) := by decide
  have h0m1 : (0 : Goldilocks) ≠ (-1 : Goldilocks) := by decide
  have h1m1 : (-1 : Goldilocks) ≠ (1 : Goldilocks) := by decide
  rcases hc with rfl | rfl | rfl
  · simp [glSignInt, h01, h0m1, Goldilocks.toZMod_zero]
  · simp [glSignInt, Goldilocks.toZMod_one]
  · simp [glSignInt, h1m1, Goldilocks.toZMod_neg, Goldilocks.toZMod_one]

/-- Exact integer net flow of `bus` at `(tag, vals)` for `±1/0` flow tags. -/
def glNetFlowInt (bus : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) : ℤ :=
  ((bus.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)).map fun it => glSignInt it.1).sum

private theorem int_cast_zmod_eq_zero_of_abs_lt {z : ℤ} (habs : z.natAbs < Goldilocks.order)
    (hz : (z : GoldilocksField) = 0) : z = 0 := by
  have hdiv : (Goldilocks.order : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z Goldilocks.order).mp hz
  have hnat : Goldilocks.order ∣ z.natAbs := Int.natCast_dvd.mp hdiv
  have hz0 : z.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnat habs
  exact Int.natAbs_eq_zero.mp hz0

/-- Whenever every item matching `(tag, vals)` has multiplicity `∈ {0, 1, -1}` and
`bus.length < Goldilocks.order`, `Model.Balanced` forces exact `ℤ` net flow `= 0`! -/
theorem glBus_netFlowInt_eq_zero {bus : List GlBusItem} (hwt : GlBusWellTyped bus)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (bus.map GlBusItem.toModel))
    (hlenB : bus.length < Goldilocks.order)
    (tag : ℕ) (htag : tag ≤ 25) (vals : List Goldilocks) (hlen : vals.length = tagArity tag)
    (hunit : ∀ it ∈ bus, it.2.1 = tag → it.2.2 = vals → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1) :
    glNetFlowInt bus tag vals = 0 := by
  have hsum0 := glBus_sum_zero_at hwt hbal tag htag vals hlen
  let filt := bus.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)
  have hcast : ((glNetFlowInt bus tag vals : ℤ) : GoldilocksField) = 0 := by
    unfold glNetFlowInt
    have haux : ∀ l : List GlBusItem,
        (∀ it ∈ l, it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1) →
        (((l.map fun it => glSignInt it.1).sum : ℤ) : GoldilocksField) =
          (l.map fun it => it.1.toZMod).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons, Int.cast_add,
          glSignInt_cast a.1 (hall a List.mem_cons_self),
          ih fun x hx => hall x (List.mem_cons_of_mem a hx)]
    rw [haux filt fun it hit => by
      rcases List.mem_filter.mp hit with ⟨hm, hd⟩
      obtain ⟨ht, hv⟩ := of_decide_eq_true hd
      exact hunit it hm ht hv]
    exact hsum0
  have habs : (glNetFlowInt bus tag vals).natAbs ≤ filt.length := by
    have haux : ∀ l : List GlBusItem, ((l.map fun it => glSignInt it.1).sum).natAbs ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha1 : (glSignInt a.1).natAbs ≤ 1 := by
          unfold glSignInt; split_ifs <;> decide
        have htri := Int.natAbs_add_le (glSignInt a.1) ((tl.map fun it => glSignInt it.1).sum)
        omega
    exact haux filt
  exact int_cast_zmod_eq_zero_of_abs_lt
    (lt_of_le_of_lt (le_trans habs (List.length_filter_le _ _)) hlenB) hcast

/-- **Unique Contiguous Integer Chain (`TAG_ROM_CHAIN 0 → L`, `TAG_MEM_INIT 0 → memSize`):**
If every edge in `edges : List (ℕ × ℕ)` steps by `+1`, with net flow `+1` at `0`, `-1` at `N`,
and `0` elsewhere (`N > 0`), then EVERY `x : ℕ` has EXACTLY `1` outgoing edge if `x < N` and
`0` outgoing edges if `x ≥ N` — ZERO duplicates and ZERO ghost rows! -/
theorem dag_flow_unique_chain {edges : List (ℕ × ℕ)} {N : ℕ} (hN : 0 < N)
    (hstep : ∀ e ∈ edges, e.2 = e.1 + 1)
    (h0 : edgeNetFlow edges 0 = 1)
    (hEnd : edgeNetFlow edges N = -1)
    (hmid : ∀ x : ℕ, x ≠ 0 → x ≠ N → edgeNetFlow edges x = 0) :
    ∀ x : ℕ, (edges.filter fun e => decide (e.1 = x)).length = if x < N then 1 else 0 := by
  have hindeg0 : (edges.filter fun e => decide (e.2 = 0)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he
    have := hstep e he
    simp; omega
  have hindegSucc : ∀ x : ℕ,
      (edges.filter fun e => decide (e.2 = x + 1)).length =
      (edges.filter fun e => decide (e.1 = x)).length := fun x => by
    congr 1
    refine List.filter_congr fun e he => ?_
    have hs := hstep e he
    simp [hs]
  intro x
  induction x with
  | zero =>
    unfold edgeNetFlow at h0
    rw [hindeg0] at h0
    simp only [hN, ↓reduceIte]
    omega
  | succ k ih =>
    have hf : edgeNetFlow edges (k + 1) =
        if k + 1 = N then -1 else 0 := by
      by_cases hkn : k + 1 = N
      · simp [hkn, hEnd]
      · simp [hkn, hmid (k + 1) (Nat.succ_ne_zero k) hkn]
    unfold edgeNetFlow at hf
    rw [hindegSucc k, ih] at hf
    by_cases hlt : k + 1 < N
    · have hklt : k < N := by omega
      have hne : k + 1 ≠ N := by omega
      simp only [hlt, hklt, hne, ↓reduceIte] at hf ⊢
      omega
    · by_cases heq : k + 1 = N
      · have hklt : k < N := by omega
        simp only [hklt, heq, lt_irrefl, ↓reduceIte] at hf ⊢
        omega
      · have hkge : ¬ k < N := by omega
        simp only [hlt, hkge, heq, ↓reduceIte] at hf ⊢
        omega

/-- **Zero-Ghost-Cycle Execution Path Theorem (`TAG_CPU_EXEC`, `TAG_FSM_EXEC`):**
Given directed execution edges `edges : List (V × V)` where `init ≠ sink`, `stepOf init = 0`,
every edge `(u, v) ∈ edges` has `u ≠ sink` and either `v = sink` or `stepOf v = stepOf u + 1`,
and `edgeNetFlow` is `+1` at `init`, `-1` at `sink`, `0` elsewhere:
1. There exists a unique execution path `path : List V` (`path.length ≥ 2`) with `path[0] = init`,
   `path[path.length - 1] = sink`, and `stepOf path[k] = k` for all `k < path.length - 1`.
2. **`edges` is a `List.Perm` of the path edges** (`ZERO` ghost rows, `ZERO` cycles, and
   `EXACTLY ONE` edge in `edges` for each step `k < path.length - 1`!)! -/
theorem dag_flow_zero_ghost_exec {V : Type*} [DecidableEq V]
    (stepOf : V → ℕ) (init sink : V) (hne : init ≠ sink) (hstep0 : stepOf init = 0)
    (edges : List (V × V))
    (hvalid : ∀ e ∈ edges, e.1 ≠ sink ∧ (e.2 = sink ∨ stepOf e.2 = stepOf e.1 + 1))
    (hinit : edgeNetFlow edges init = 1)
    (hsink : edgeNetFlow edges sink = -1)
    (hmid : ∀ x, x ≠ init → x ≠ sink → edgeNetFlow edges x = 0) :
    ∃ (path : List V) (h2 : 2 ≤ path.length),
      path[0]'(by omega) = init ∧
      path[path.length - 1]'(by omega) = sink ∧
      (∀ (k : ℕ) (hk : k + 1 < path.length), stepOf (path[k]'(by omega)) = k) ∧
      edges.Perm ((List.finRange (path.length - 1)).map fun k =>
        (path[k.val]'(by omega), path[k.val + 1]'(by omega))) := by
  -- Helper: any finite list of edges with `edgeNetFlow = 0` everywhere and `u ≠ sink` &
  -- `(v = sink ∨ stepOf v = stepOf u + 1)` MUST be empty!
  have hempty : ∀ R : List (V × V),
      (∀ e ∈ R, e.1 ≠ sink ∧ (e.2 = sink ∨ stepOf e.2 = stepOf e.1 + 1)) →
      (∀ x, edgeNetFlow R x = 0) → R = [] := by
    intro R hRvalid hR0
    -- First, zero edges in `R` can enter `sink` (since zero leave `sink` and `edgeNetFlow R sink = 0`)
    have hnoToSink : ∀ e ∈ R, e.2 ≠ sink := by
      have hout0 : (R.filter fun e => decide (e.1 = sink)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; simp [(hRvalid e he).1]
      have hs := hR0 sink
      unfold edgeNetFlow at hs
      rw [hout0] at hs
      have hin0 : (R.filter fun e => decide (e.2 = sink)).length = 0 := by omega
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hin0
      intro e he
      simpa using hin0 e he
    -- Therefore every edge in `R` strictly increases `stepOf`!
    by_contra hneR
    -- Pick an edge `e0 ∈ R` minimizing `stepOf e0.1`!
    have hexMin : ∃ e0 ∈ R, ∀ e ∈ R, stepOf e0.1 ≤ stepOf e.1 := by
      clear hRvalid hR0 hnoToSink
      induction R with
      | nil => exact absurd rfl hneR
      | cons a tl ih =>
        cases tl with
        | nil => exact ⟨a, List.mem_cons_self, fun e he => by rw [List.mem_singleton.mp he]⟩
        | cons b rest =>
          obtain ⟨m, hm, hmin⟩ := ih (by simp)
          by_cases hle : stepOf a.1 ≤ stepOf m.1
          · exact ⟨a, List.mem_cons_self, fun e he => by
              rcases List.mem_cons.mp he with rfl | h2
              · exact le_refl _
              · exact le_trans hle (hmin e h2)⟩
          · exact ⟨m, List.mem_cons_of_mem a hm, fun e he => by
              rcases List.mem_cons.mp he with rfl | h2
              · omega
              · exact hmin e h2⟩
    obtain ⟨e0, he0, hmin⟩ := hexMin
    have houtPos : 0 < (R.filter fun e => decide (e.1 = e0.1)).length :=
      List.length_pos_iff_exists_mem.mpr ⟨e0, List.mem_filter.mpr ⟨he0, decide_eq_true rfl⟩⟩
    have hin0 : (R.filter fun e => decide (e.2 = e0.1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      have hneS := hnoToSink e he
      have hinc : stepOf e.2 = stepOf e.1 + 1 := (hRvalid e he).2.resolve_left hneS
      have hle := hmin e he
      simp only [decide_eq_true_eq]
      intro heq
      rw [heq] at hinc
      omega
    have hf := hR0 e0.1
    unfold edgeNetFlow at hf
    rw [hin0] at hf
    omega
  -- Extract the path via strong induction on `edges.length` while tracking the remaining multiset!
  have hbuild : ∀ (n : ℕ) (E : List (V × V)) (cur : V),
      E.length ≤ n → cur ≠ sink →
      (∀ e ∈ E, e.1 ≠ sink ∧ (e.2 = sink ∨ stepOf e.2 = stepOf e.1 + 1)) →
      edgeNetFlow E cur = 1 →
      edgeNetFlow E sink = -1 →
      (∀ x, x ≠ cur → x ≠ sink → edgeNetFlow E x = 0) →
      ∃ (path : List V) (h2 : 2 ≤ path.length),
        path[0]'(by omega) = cur ∧
        path[path.length - 1]'(by omega) = sink ∧
        (∀ (k : ℕ) (hk : k + 1 < path.length), stepOf (path[k]'(by omega)) = stepOf cur + k) ∧
        E.Perm ((List.finRange (path.length - 1)).map fun k =>
          (path[k.val]'(by omega), path[k.val + 1]'(by omega))) := by
    intro n
    induction n with
    | zero =>
      intro E cur hlen _ _ hcur _ _
      have hnil := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil; simp [edgeNetFlow] at hcur
    | succ n ih =>
      intro E cur hlen hneCur hEv hcur hsk hmd
      have houtPos : 0 < (E.filter fun e => decide (e.1 = cur)).length := by
        unfold edgeNetFlow at hcur; omega
      obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.mp houtPos
      rcases List.mem_filter.mp he with ⟨heMem, hsrc⟩
      have hsrcEq : e.1 = cur := of_decide_eq_true hsrc
      let nxt := e.2
      have hpair : (cur, nxt) ∈ E := by
        have : (cur, nxt) = e := by cases e; exact Prod.ext hsrcEq.symm rfl
        rw [this]; exact heMem
      let E' := E.erase (cur, nxt)
      have hpermStep : E.Perm ((cur, nxt) :: E') := List.perm_cons_erase hpair
      have hEv' : ∀ x ∈ E', x.1 ≠ sink ∧ (x.2 = sink ∨ stepOf x.2 = stepOf x.1 + 1) :=
        fun x hx => hEv x (List.mem_of_mem_erase hx)
      by_cases hdone : nxt = sink
      · have hE'0 : ∀ x, edgeNetFlow E' x = 0 := fun x => by
          rw [edgeNetFlow_erase hpair x]
          by_cases hx1 : cur = x
          · subst hx1; simp [hcur, hdone, hneCur.symm]
          · by_cases hx2 : x = sink
            · subst hx2; simp [hsk, hdone, hneCur]
            · simp [hmd x (Ne.symm hx1) hx2, hx1, hdone, Ne.symm hx2]
        have hnil : E' = [] := hempty E' hEv' hE'0
        rw [hnil] at hpermStep
        refine ⟨[cur, sink], by simp, rfl, rfl, ?_, ?_⟩
        · intro k hk
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simp
        · simpa [hdone, List.finRange] using hpermStep
      · have hstepNxt : stepOf nxt = stepOf cur + 1 := (hEv (cur, nxt) hpair).2.resolve_left hdone
        have hneSN : cur ≠ nxt := fun h => by rw [h] at hstepNxt; omega
        have hlen' : E'.length ≤ n := by
          rw [List.length_erase_of_mem hpair]
          have := List.length_pos_of_mem hpair; omega
        have hnxtF : edgeNetFlow E' nxt = 1 := by
          rw [edgeNetFlow_erase hpair nxt]
          have h0 := hmd nxt hneSN.symm hdone
          simp [h0, hneSN]
        have hskF : edgeNetFlow E' sink = -1 := by
          rw [edgeNetFlow_erase hpair sink]
          simp [hsk, hneCur, hdone]
        have hmdF : ∀ x, x ≠ nxt → x ≠ sink → edgeNetFlow E' x = 0 := fun x hxn hxs => by
          rw [edgeNetFlow_erase hpair x]
          by_cases hxc : cur = x
          · subst hxc; simp [hcur, Ne.symm hneSN]
          · simp [hmd x (Ne.symm hxc) hxs, hxc, Ne.symm hxn]
        obtain ⟨rest, hrLen, hr0, hrLast, hrStep, hrPerm⟩ :=
          ih E' nxt hlen' hdone hEv' hnxtF hskF hmdF
        refine ⟨cur :: rest, by simp; omega, rfl, ?_, ?_, ?_⟩
        · have hidx : (cur :: rest).length - 1 = rest.length - 1 + 1 := by simp; omega
          simp only [hidx, List.getElem_cons_succ]
          exact hrLast
        · intro k hk
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.getElem_cons_succ]
            have hk' : k' + 1 < rest.length := by simp at hk; omega
            rw [hrStep k' hk', hstepNxt]; omega
        · have hmapEq :
              ((List.finRange ((cur :: rest).length - 1)).map fun k =>
                ((cur :: rest)[k.val]'(by omega), (cur :: rest)[k.val + 1]'(by omega))) =
              (cur, nxt) :: ((List.finRange (rest.length - 1)).map fun k =>
                (rest[k.val]'(by omega), rest[k.val + 1]'(by omega))) := by
            have hlenEq : (cur :: rest).length - 1 = (rest.length - 1) + 1 := by simp; omega
            apply List.ext_getElem (by simp; omega)
            intro i hi1 hi2
            cases i with
            | zero =>
              simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_zero,
                Fin.val_cast, List.getElem_cons_succ, hr0]
            | succ j =>
              simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ,
                Fin.val_cast]
          rw [hmapEq]
          exact hpermStep.trans (List.Perm.cons (cur, nxt) hrPerm)
  obtain ⟨path, hlen, h0, hlast, hstep, hperm⟩ :=
    hbuild edges.length edges init (le_refl _) hne hvalid hinit hsink hmid
  exact ⟨path, hlen, h0, hlast, fun k hk => by rw [hstep k hk, hstep0, Nat.zero_add], hperm⟩

private theorem finRange_foldl_succ {α : Type*} (f : α → ℕ → α) (init : α) (n : ℕ) :
    (List.finRange (n + 1)).foldl (fun acc k => f acc k.val) init =
    f ((List.finRange n).foldl (fun acc k => f acc k.val) init) n := by
  have hmap : ∀ m : ℕ, ((List.finRange m).map Fin.val) = List.range m := fun m => by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have h1 : ∀ (m : ℕ),
      (List.finRange m).foldl (fun acc k => f acc k.val) init =
      (List.range m).foldl f init := fun m => by
    rw [← hmap m, List.foldl_map]
  rw [h1 (n + 1), h1 n, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Offline RAM (`TAG_MEM`) Automatic Bounds & Exact Chronological Consistency Theorem:**
Given `N` chronological execution steps (`s = 0..N-1`), each optionally performing a RAM
access `(addr_s, prevTs_s, oldV_s, newV_s)` with `prevTs_s ≤ s` (from `dt = s - prevTs_s < 2^24`),
plus `memSize` initial-to-final `s_Mem` drain pairs `(a, finalTs_a, finalV_a)` for `a < memSize`:
if at every `(a, ts, v)` the exact `ℤ` multiset balance holds:
`(#init(a,0,0) + #writes(a, s+1, newV_s)) = (#drains(a, finalTs_a, finalV_a) + #reads(a, prevTs_s, oldV_s))`,
THEN:
1. Every active access satisfies **`addr_s < memSize`**, AND
2. For every active access at step `s`, **`oldV_s` equals the exact chronological replay of
   all preceding accesses `0..s-1` at address `addr_s` starting from `v0`**! -/
theorem offline_ram_mem_sound {V : Type*} [DecidableEq V] (v0 : V) (memSize N : ℕ)
    (hasAcc : Fin N → Bool)
    (addr : Fin N → ℕ) (prevTs : Fin N → ℕ) (oldV newV : Fin N → V)
    (hprevLe : ∀ s : Fin N, hasAcc s = true → prevTs s ≤ s.val)
    (finalTs : Fin memSize → ℕ) (finalV : Fin memSize → V)
    (hbal : ∀ (a ts : ℕ) (v : V),
      ((if a < memSize ∧ ts = 0 ∧ v = v0 then (1 : ℕ) else 0) +
       ((List.finRange N).filter fun s =>
         decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length) =
      (((List.finRange memSize).filter fun m =>
         decide (m.val = a ∧ finalTs m = ts ∧ finalV m = v)).length +
       ((List.finRange N).filter fun s =>
         decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length)) :
    (∀ s : Fin N, hasAcc s = true → addr s < memSize) ∧
    (∀ s : Fin N, hasAcc s = true →
      oldV s = ((List.finRange s.val).foldl (fun acc k =>
        let sk : Fin N := ⟨k.val, lt_trans k.isLt s.isLt⟩
        if hasAcc sk && addr sk == addr s then newV sk else acc) v0)) := by
  -- Step 1: Helper on producer count at `(a, ts, v)`:
  -- For `ts = 0`: producer exists iff `a < memSize ∧ v = v0`.
  -- For `ts = k + 1`: producer exists iff `k < N ∧ hasAcc k ∧ addr k = a ∧ newV k = v`.
  have hprod_ts0 : ∀ (a : ℕ) (v : V),
      ((List.finRange N).filter fun s =>
        decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = 0 ∧ newV s = v)).length = 0 := by
    intro a v; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro s _; simp
  have hprod_succ' : ∀ (a k : ℕ) (v : V),
      ((List.finRange N).filter fun s =>
        decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = k + 1 ∧ newV s = v)).length =
      if hk : k < N then
        if hasAcc ⟨k, hk⟩ = true ∧ addr ⟨k, hk⟩ = a ∧ newV ⟨k, hk⟩ = v then 1 else 0
      else 0 := by
    intro a k v
    by_cases hk : k < N
    · simp only [hk, ↓reduceDIte]
      by_cases hp : hasAcc ⟨k, hk⟩ = true ∧ addr ⟨k, hk⟩ = a ∧ newV ⟨k, hk⟩ = v
      · simp only [hp]
        have hfeq : ((List.finRange N).filter fun s =>
            decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = k + 1 ∧ newV s = v)) =
            ((List.finRange N).filter fun s => s == ⟨k, hk⟩) := by
          refine List.filter_congr fun s _ => ?_
          by_cases hs : s = ⟨k, hk⟩
          · subst hs; simp [hp]
          · have hne : s.val + 1 ≠ k + 1 := fun h => hs (Fin.ext (by dsimp; omega))
            have hfalse : ¬(hasAcc s = true ∧ addr s = a ∧ s.val + 1 = k + 1 ∧ newV s = v) :=
              fun h => hne h.2.2.1
            rw [decide_eq_false hfalse, beq_eq_false_iff_ne.mpr hs]
        rw [hfeq, ← List.count_eq_length_filter, List.Nodup.count (a := ⟨k, hk⟩) (List.nodup_finRange N)]
        simp [List.mem_finRange]
      · simp only [hp, ↓reduceIte]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro s _; simp only [decide_eq_true_eq]; rintro ⟨h1, h2, h3, h4⟩
        have hs : s = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hs; exact hp ⟨h1, h2, h4⟩
    · simp only [hk, ↓reduceDIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s _; simp only [decide_eq_true_eq]; rintro ⟨_, _, h3, _⟩; omega
  -- Step 2: Any consumer `(a, ts, v)` forces a matching producer at `(a, ts, v)`!
  have hcons_implies_prod : ∀ (s : Fin N), hasAcc s = true →
      (prevTs s = 0 ∧ addr s < memSize ∧ oldV s = v0) ∨
      (∃ k : Fin N, k.val < s.val ∧ hasAcc k = true ∧ addr k = addr s ∧
        prevTs s = k.val + 1 ∧ oldV s = newV k) := by
    intro s hs
    have hb := hbal (addr s) (prevTs s) (oldV s)
    have hconsPos : 0 < ((List.finRange N).filter fun t =>
        decide (hasAcc t = true ∧ addr t = addr s ∧ prevTs t = prevTs s ∧ oldV t = oldV s)).length :=
      List.length_pos_iff_exists_mem.mpr ⟨s, List.mem_filter.mpr
        ⟨List.mem_finRange s, decide_eq_true ⟨hs, rfl, rfl, rfl⟩⟩⟩
    cases hts : prevTs s with
    | zero =>
      rw [hts] at hb hconsPos
      rw [hprod_ts0, add_zero] at hb
      have h1 : 1 ≤ (if addr s < memSize ∧ 0 = 0 ∧ oldV s = v0 then (1 : ℕ) else 0) := by omega
      split_ifs at h1 with hc
      · exact Or.inl ⟨rfl, hc.1, hc.2.2⟩
      · omega
    | succ k =>
      have hkLt : k < s.val := by have := hprevLe s hs; omega
      have hkN : k < N := lt_trans hkLt s.isLt
      rw [hts] at hb hconsPos
      rw [hprod_succ' (addr s) k (oldV s)] at hb
      simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, zero_add, hkN, ↓reduceDIte] at hb
      by_cases hp : hasAcc ⟨k, hkN⟩ = true ∧ addr ⟨k, hkN⟩ = addr s ∧ newV ⟨k, hkN⟩ = oldV s
      · exact Or.inr ⟨⟨k, hkN⟩, hkLt, hp.1, hp.2.1, rfl, hp.2.2.symm⟩
      · simp only [hp, ↓reduceIte] at hb; omega
  -- Step 3: Prove `addr s < memSize` by strong induction on `s.val`!
  have haddrLt : ∀ (n : ℕ) (hn : n < N), hasAcc ⟨n, hn⟩ = true → addr ⟨n, hn⟩ < memSize := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hs
      rcases hcons_implies_prod ⟨n, hn⟩ hs with ⟨_, hlt, _⟩ | ⟨k, hklt, hkacc, hkaddr, _, _⟩
      · exact hlt
      · rw [← hkaddr]; exact ih k.val hklt k.isLt hkacc
  -- Step 4: Every produced timestamp at `(a, ts)` can be consumed by AT MOST ONE consumer
  -- (because producer count at `(a, ts, v)` is ≤ 1 for every `v`, and unique `v` per `(a, ts)`!).
  have hprev_inj : ∀ (s1 s2 : Fin N),
      hasAcc s1 = true → hasAcc s2 = true → addr s1 = addr s2 → prevTs s1 = prevTs s2 →
      s1 = s2 := by
    intro s1 s2 hs1 hs2 ha hts
    by_contra hne
    -- First show `oldV s1 = oldV s2` (both match the unique producer at `(addr s1, prevTs s1)`!)
    have hovEq : oldV s1 = oldV s2 := by
      rcases hcons_implies_prod s1 hs1 with ⟨ht0, _, hv1⟩ | ⟨k1, _, _, _, htk1, hv1⟩
      · rcases hcons_implies_prod s2 hs2 with ⟨_, _, hv2⟩ | ⟨k2, _, _, _, htk2, _⟩
        · exact hv1.trans hv2.symm
        · omega
      · rcases hcons_implies_prod s2 hs2 with ⟨ht0, _, _⟩ | ⟨k2, _, _, _, htk2, hv2⟩
        · omega
        · have hk : k1 = k2 := Fin.ext (by omega)
          subst hk; exact hv1.trans hv2.symm
    -- Now the consumer list at `(addr s1, prevTs s1, oldV s1)` contains BOTH `s1` and `s2`, so length ≥ 2!
    let flt := (List.finRange N).filter fun t =>
      decide (hasAcc t = true ∧ addr t = addr s1 ∧ prevTs t = prevTs s1 ∧ oldV t = oldV s1)
    have hmem1 : s1 ∈ flt := List.mem_filter.mpr ⟨List.mem_finRange s1, decide_eq_true ⟨hs1, rfl, rfl, rfl⟩⟩
    have hmem2 : s2 ∈ flt := List.mem_filter.mpr ⟨List.mem_finRange s2,
      decide_eq_true ⟨hs2, ha.symm, hts.symm, hovEq.symm⟩⟩
    have hlenGe2 : 2 ≤ flt.length := by
      have hmem2' : s2 ∈ flt.erase s1 := (List.mem_erase_of_ne (Ne.symm hne)).mpr hmem2
      have hpos' : 1 ≤ (flt.erase s1).length := List.length_pos_iff_exists_mem.mpr ⟨s2, hmem2'⟩
      rw [List.length_erase_of_mem hmem1] at hpos'
      have hpos1 : 1 ≤ flt.length := List.length_pos_iff_exists_mem.mpr ⟨s1, hmem1⟩
      omega
    -- Yet total producer count at `(addr s1, prevTs s1, oldV s1)` is ≤ 1!
    have hb := hbal (addr s1) (prevTs s1) (oldV s1)
    have hprodLe1 : (if addr s1 < memSize ∧ prevTs s1 = 0 ∧ oldV s1 = v0 then (1 : ℕ) else 0) +
        ((List.finRange N).filter fun s =>
          decide (hasAcc s = true ∧ addr s = addr s1 ∧ s.val + 1 = prevTs s1 ∧ newV s = oldV s1)).length ≤ 1 := by
      cases hts0 : prevTs s1 with
      | zero => rw [hprod_ts0]; split_ifs <;> omega
      | succ k =>
        rw [hprod_succ']
        simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, zero_add]
        split_ifs <;> omega
    dsimp only [flt] at hlenGe2
    omega
  let replayVal (a n : ℕ) : V :=
    (List.finRange n).foldl (fun acc k =>
      if hk : k.val < N then
        if hasAcc ⟨k.val, hk⟩ && addr ⟨k.val, hk⟩ == a then newV ⟨k.val, hk⟩ else acc
      else acc) v0
  let latestTs (a n : ℕ) : ℕ :=
    (List.finRange n).foldl (fun acc k =>
      if hk : k.val < N then
        if hasAcc ⟨k.val, hk⟩ && addr ⟨k.val, hk⟩ == a then k.val + 1 else acc
      else acc) 0
  have hreplay_succ : ∀ (a n : ℕ) (hn : n < N),
      replayVal a (n + 1) =
        if hasAcc ⟨n, hn⟩ = true ∧ addr ⟨n, hn⟩ = a then newV ⟨n, hn⟩ else replayVal a n := by
    intro a n hn
    unfold replayVal
    rw [finRange_foldl_succ (fun acc k => if hk : k < N then if hasAcc ⟨k, hk⟩ && addr ⟨k, hk⟩ == a then newV ⟨k, hk⟩ else acc else acc) v0 n]
    simp only [hn, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
  have hlatest_succ : ∀ (a n : ℕ) (hn : n < N),
      latestTs a (n + 1) =
        if hasAcc ⟨n, hn⟩ = true ∧ addr ⟨n, hn⟩ = a then n + 1 else latestTs a n := by
    intro a n hn
    unfold latestTs
    rw [finRange_foldl_succ (fun acc k => if hk : k < N then if hasAcc ⟨k, hk⟩ && addr ⟨k, hk⟩ == a then k + 1 else acc else acc) 0 n]
    simp only [hn, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
  have hinv : ∀ (n : ℕ), n ≤ N → ∀ (a : ℕ), a < memSize →
      latestTs a n ≤ n ∧
      ((latestTs a n = 0 ∧ replayVal a n = v0) ∨
       ∃ k : Fin N, k.val < n ∧ hasAcc k = true ∧ addr k = a ∧
         latestTs a n = k.val + 1 ∧ replayVal a n = newV k) ∧
      (∀ t : ℕ, t ≤ n → t ≠ latestTs a n →
        (t = 0 ∨ ∃ k : Fin N, k.val < n ∧ hasAcc k = true ∧ addr k = a ∧ t = k.val + 1) →
        ∃ s : Fin N, s.val < n ∧ hasAcc s = true ∧ addr s = a ∧ prevTs s = t) ∧
      (∀ s : Fin N, s.val < n → hasAcc s = true → addr s = a →
        prevTs s = latestTs a s.val ∧ oldV s = replayVal a s.val) := by
    intro n
    induction n with
    | zero =>
      intro _ a _
      refine ⟨le_refl 0, Or.inl ⟨rfl, rfl⟩, fun t ht hne _ => by simp [latestTs] at hne; omega,
        fun s hs => by omega⟩
    | succ n ih =>
      intro hnLe a haLt
      obtain ⟨hLt, hVal, hCons, hDone⟩ := ih (by omega) a haLt
      have hn : n < N := by omega
      rw [hreplay_succ a n hn, hlatest_succ a n hn]
      by_cases hacc : hasAcc ⟨n, hn⟩ = true ∧ addr ⟨n, hn⟩ = a
      · simp only [hacc.1, hacc.2, and_self, ↓reduceIte]
        -- Step `n` accesses address `a`! Prove `prevTs ⟨n, hn⟩ = latestTs a n`!
        have hprev_eq : prevTs ⟨n, hn⟩ = latestTs a n := by
          by_contra hneL
          have hprevLeN : prevTs ⟨n, hn⟩ ≤ n := hprevLe ⟨n, hn⟩ hacc.1
          have hprod : prevTs ⟨n, hn⟩ = 0 ∨
              ∃ k : Fin N, k.val < n ∧ hasAcc k = true ∧ addr k = a ∧ prevTs ⟨n, hn⟩ = k.val + 1 := by
            rcases hcons_implies_prod ⟨n, hn⟩ hacc.1 with ⟨ht0, _, _⟩ | ⟨k, hklt, hka, hkad, htk, _⟩
            · exact Or.inl ht0
            · exact Or.inr ⟨k, hklt, hka, hkad.trans hacc.2, htk⟩
          obtain ⟨s0, hs0lt, hs0acc, hs0a, hs0prev⟩ := hCons (prevTs ⟨n, hn⟩) hprevLeN hneL hprod
          have heq := hprev_inj s0 ⟨n, hn⟩ hs0acc hacc.1 (hs0a.trans hacc.2.symm) hs0prev
          have := congrArg Fin.val heq
          dsimp at this; omega
        have hold_eq : oldV ⟨n, hn⟩ = replayVal a n := by
          rcases hcons_implies_prod ⟨n, hn⟩ hacc.1 with ⟨ht0, _, hov0⟩ | ⟨k, _, _, _, htk, hovk⟩
          · rcases hVal with ⟨_, hrv0⟩ | ⟨k', _, _, _, htk', _⟩
            · exact hov0.trans hrv0.symm
            · omega
          · rcases hVal with ⟨hl0, _⟩ | ⟨k', _, _, _, htk', hrvk'⟩
            · omega
            · have hk : k = k' := Fin.ext (by omega)
              subst hk; exact hovk.trans hrvk'.symm
        refine ⟨le_refl _, Or.inr ⟨⟨n, hn⟩, Nat.lt_succ_self n, hacc.1, hacc.2, rfl, rfl⟩, ?_, ?_⟩
        · intro t ht hneN hprod
          have htLeN : t ≤ n := by omega
          by_cases htL : t = latestTs a n
          · exact ⟨⟨n, hn⟩, Nat.lt_succ_self n, hacc.1, hacc.2, hprev_eq.trans htL.symm⟩
          · have hprod' : t = 0 ∨ ∃ k : Fin N, k.val < n ∧ hasAcc k = true ∧ addr k = a ∧ t = k.val + 1 := by
              rcases hprod with h0 | ⟨k, hklt, hka, hkad, htk⟩
              · exact Or.inl h0
              · exact Or.inr ⟨k, by omega, hka, hkad, htk⟩
            obtain ⟨s0, hs0lt, hs0acc, hs0a, hs0prev⟩ := hCons t htLeN htL hprod'
            exact ⟨s0, by omega, hs0acc, hs0a, hs0prev⟩
        · intro s hsLt hsAcc hsA
          by_cases hsn : s.val < n
          · exact hDone s hsn hsAcc hsA
          · have hseq : s = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
            subst hseq; exact ⟨hprev_eq, hold_eq⟩
      · simp only [hacc, ↓reduceIte]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rcases hVal with h0 | ⟨k, hklt, hka, hkad, htk, hrv⟩
          · exact Or.inl h0
          · exact Or.inr ⟨k, by omega, hka, hkad, htk, hrv⟩
        · intro t ht hneL hprod
          have hneN1 : t ≠ n + 1 := by
            rintro rfl
            rcases hprod with h0 | ⟨k, hklt, hka, hkad, htk⟩
            · omega
            · have hk : k = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
              subst hk; exact hacc ⟨hka, hkad⟩
          have htLeN : t ≤ n := by omega
          have hprod' : t = 0 ∨ ∃ k : Fin N, k.val < n ∧ hasAcc k = true ∧ addr k = a ∧ t = k.val + 1 := by
            rcases hprod with h0 | ⟨k, hklt, hka, hkad, htk⟩
            · exact Or.inl h0
            · exact Or.inr ⟨k, by omega, hka, hkad, htk⟩
          obtain ⟨s0, hs0lt, hs0acc, hs0a, hs0prev⟩ := hCons t htLeN hneL hprod'
          exact ⟨s0, by omega, hs0acc, hs0a, hs0prev⟩
        · intro s hsLt hsAcc hsA
          by_cases hsn : s.val < n
          · exact hDone s hsn hsAcc hsA
          · exfalso
            have hseq : s = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
            subst hseq; exact hacc ⟨hsAcc, hsA⟩
  refine ⟨fun s hs => haddrLt s.val s.isLt hs, fun s hs => ?_⟩
  have hmem := haddrLt s.val s.isLt hs
  have hrep := ((hinv N (le_refl N) (addr s) hmem).2.2.2 s s.isLt hs rfl).2
  rw [hrep]
  unfold replayVal
  have hcongr : ∀ (l : List (Fin s.val)) (init : V),
      l.foldl (fun acc k =>
        if hk : k.val < N then
          if hasAcc ⟨k.val, hk⟩ && addr ⟨k.val, hk⟩ == addr s then newV ⟨k.val, hk⟩ else acc
        else acc) init =
      l.foldl (fun acc k =>
        let sk : Fin N := ⟨k.val, lt_trans k.isLt s.isLt⟩
        if hasAcc sk && addr sk == addr s then newV sk else acc) init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons k tl ih =>
      intro init
      simp only [List.foldl_cons, lt_trans k.isLt s.isLt, ↓reduceDIte]
      exact ih _
  exact hcongr (List.finRange s.val) v0

/-! ## 3. Lookup Table Extractions (`TAG_XOR`, `TAG_CARRY4`, `TAG_V7_CIRC`, `TAG_PHASE_CFG`) -/

/-- Boolean hypercube coordinate helper: `xHiOfBool (bitsOfNat k g)` encodes the exact bits of `g`! -/
theorem xHiOfBool_bitsOfNat_getD {k : ℕ} (g : Fin (2 ^ k)) (i : ℕ) :
    (xHiOfBool (bitsOfNat k g.val)).getD i 0 =
    if (g.val >>> i) % 2 == 1 then (1 : Goldilocks) else 0 := by
  unfold xHiOfBool
  by_cases hi : i < k
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi),
        Option.getD_some, Array.getElem_ofFn]
    have hbit : bitsOfNat k g.val ⟨i, hi⟩ = ((g.val >>> i) % 2 == 1) := by
      rw [Bool.eq_iff_iff]
      simp [bitsOfNat, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rw [hbit]
    cases ((g.val >>> i) % 2 == 1) <;> rfl
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega),
        Option.getD_none]
    have hdiv0 : g.val / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsh0 : (g.val >>> i) % 2 = 0 := by rw [Nat.shiftRight_eq_div_pow, hdiv0]
    simp [hsh0]

theorem xHiOfBool_bitsOfNat_toZMod {k : ℕ} (g : Fin (2 ^ k)) (i : ℕ) :
    Goldilocks.toZMod ((xHiOfBool (bitsOfNat k g.val)).getD i 0) =
    (((g.val >>> i) % 2 : ℕ) : GoldilocksField) := by
  rw [xHiOfBool_bitsOfNat_getD g i]
  have hlt2 := Nat.mod_lt (g.val >>> i) (by decide : 0 < 2)
  by_cases h1 : (g.val >>> i) % 2 = 1
  · simp [h1, Goldilocks.toZMod_one]
  · have h0 : (g.val >>> i) % 2 = 0 := by omega
    simp [h0, Goldilocks.toZMod_zero]

/-- `WhirVerAir` `Carry4Lut` soundness (`whirVerCarry4TableResiduals` → pair sums `≤ 2`). -/
theorem whirVerCarry4Table_sound (w : MacroRow Goldilocks) (hsT : selT w = 1) (hsLut : selWhirVerLut w = 1)
    (h : ∀ r ∈ whirVerCarry4TableResiduals w, r = Goldilocks.zero) :
    ∀ r : Fin 4,
      let b0 := w 1 ⟨2 * r.val, by omega⟩
      let b1 := w 1 ⟨2 * r.val + 1, by omega⟩
      (b0 = 0 ∨ b0 = 1) ∧ (b1 = 0 ∨ b1 = 1) ∧
      ∃ c : ℕ, c ≤ 2 ∧ Goldilocks.toZMod (b0 + b1) = (c : GoldilocksField) := by
  have hbit : ∀ k : Fin 8, w 1 ⟨k.val, by omega⟩ = 0 ∨ w 1 ⟨k.val, by omega⟩ = 1 := fun k => by
    have hk : selWhirVerLutFull w * w 1 ⟨k.val, by omega⟩ * (w 1 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
      h _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    have hfull : selWhirVerLutFull w = 1 := by
      unfold selWhirVerLutFull; rw [hsT, hsLut]
      exact toZMod_injective (by simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one])
    exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hfull (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hk
      simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
  intro r
  have h0 := hbit ⟨2 * r.val, by omega⟩
  have h1 := hbit ⟨2 * r.val + 1, by omega⟩
  refine ⟨h0, h1, ?_⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact ⟨0, by decide, by rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; simp⟩
  · exact ⟨1, by decide, by rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; simp⟩
  · exact ⟨1, by decide, by rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_zero, Goldilocks.toZMod_one]; simp⟩
  · exact ⟨2, by decide, by rw [h0, h1, Goldilocks.toZMod_add, Goldilocks.toZMod_one]; push_cast; ring⟩

/-- Byte-XOR soundness corollaries from a genuine `(u, v, u ^^^ v)` byte triple:
- `b = 0 → a < 256`,
- `b = 128 ∧ c = a + 128 → a < 128`,
- `b = 240 ∧ c = a + 240 → a < 16`! -/
theorem xor_240_eq_add_implies_lt_16 {q : ℕ} (hq : q < 256) (h : Nat.xor q 240 = q + 240) :
    q < 16 := by
  have hdiv : (q ^^^ 240) >>> 4 = (q + 240) >>> 4 := congrArg (· >>> 4) h
  rw [Nat.shiftRight_xor_distrib] at hdiv
  change Nat.xor (q >>> 4) 15 = (q + 240) >>> 4 at hdiv
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hdiv
  have h16 : (q + 240) / 16 = q / 16 + 15 := by omega
  rw [h16] at hdiv
  have hfin : ∀ x : Fin 16, Nat.xor x.val 15 = x.val + 15 → x.val = 0 := by decide
  have hq0 : q / 16 = 0 := hfin ⟨q / 16, by omega⟩ hdiv
  omega

/-- Generic `TAG_XOR` extraction from ANY balanced `CoreChipAir` v2 or `WhirVerAir` bus!
Since EVERY non-`s_Lut` `TAG_XOR` emission has multiplicity `1` (or Boolean `0`/`1`, or `eqLane ∈ {0,1}`),
and ZERO signed public boundary entries carry `tagXor`, ANY `+1` `TAG_XOR` emission forces an
`s_Lut` `xorLutTriple` witness! -/
theorem tagXor_sound_of_bus {m : ℕ} (hm : m ≤ 30)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem)
    (pubItems : List GlBusItem)
    (hwt : GlBusWellTyped ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      (((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).map GlBusItem.toModel))
    (hlenRow : ∀ g, (rowItems g).length ≤ 35) (hlenPub : pubItems.length ≤ 32)
    (hnoPub : ∀ it ∈ pubItems, it.2.1 ≠ tagXor)
    (honly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagXor →
      it.1 = 1 ∨ it.1 = 0 ∨
      ∃ j : Fin 16, it.2.2 =
        [(xorLutTriple (xHiOfBool (bitsOfNat (m - 2) g.val)) j).1,
         (xorLutTriple (xHiOfBool (bitsOfNat (m - 2) g.val)) j).2.1,
         (xorLutTriple (xHiOfBool (bitsOfNat (m - 2) g.val)) j).2.2])
    {a b c : Goldilocks}
    (hex : (1, tagXor, [a, b, c]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    a.toNat < 256 ∧ b.toNat < 256 ∧ c.toNat < 256 ∧ c.toNat = Nat.xor a.toNat b.toNat := by
  let traceBus := (List.finRange (2 ^ (m - 2))).flatMap rowItems
  let bus := traceBus ++ pubItems
  have hbusLen : bus.length < Goldilocks.order := by
    have htr : traceBus.length ≤ 35 * 2 ^ (m - 2) := by
      have haux : ∀ l : List (Fin (2 ^ (m - 2))), (l.flatMap rowItems).length ≤ 35 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hlenRow x; omega
      simpa [traceBus, List.length_finRange] using haux (List.finRange (2 ^ (m - 2)))
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
    have hord : 35 * 2 ^ 28 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hbl : bus.length = traceBus.length + pubItems.length := List.length_append
    omega
  have hc1 : (1 : Goldilocks) ≠ 0 := by decide
  have hc1Nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, hit, htag, hvals, hserv⟩ :=
    glBus_exists_server_of_const_client hwt hbal tagXor (by decide) [a, b, c] rfl (1 : Goldilocks) hc1
      (fun it => ∃ g : Fin (2 ^ (m - 2)), ∃ j : Fin 16, it.2.2 =
        [(xorLutTriple (xHiOfBool (bitsOfNat (m - 2) g.val)) j).1,
         (xorLutTriple (xHiOfBool (bitsOfNat (m - 2) g.val)) j).2.1,
         (xorLutTriple (xHiOfBool (bitsOfNat (m - 2) g.val)) j).2.2])
      (Or.inl (by rw [hc1Nat, one_mul]; exact hbusLen))
      ⟨(1, tagXor, [a, b, c]), List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g, _, hmem⟩
          rcases honly g it hmem htag with h1' | h0' | h3'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h0')
          · exact Or.inr (Or.inr ⟨g, h3'⟩)
        · exact absurd htag (hnoPub it h2))
  rcases hserv with ⟨g, j, htrip⟩
  rw [hvals] at htrip
  have hxs := xorLutTriple_sound g.val (xHiOfBool (bitsOfNat (m - 2) g.val))
    (fun k _ => xHiOfBool_bitsOfNat_toZMod g k) j
  dsimp only at hxs
  rcases hxs with ⟨huLt, hvLt, hwLt, huEq, hvEq, hwEq⟩
  rcases List.cons.inj htrip with ⟨haEq, htl1⟩
  rcases List.cons.inj htl1 with ⟨hbEq, htl2⟩
  rcases List.cons.inj htl2 with ⟨hcEq, _⟩
  rw [haEq, huEq, hbEq, hvEq, hcEq, hwEq]
  have htoNat : ∀ x : ℕ, x < 256 → (Goldilocks.ofNat x).toNat = x := fun x hx => by
    rw [gl_toNat_eq_toZMod_val, toZMod_ofNat, ZMod.val_natCast_of_lt]
    unfold Goldilocks.order; omega
  rw [htoNat _ huLt, htoNat _ hvLt, htoNat _ hwLt]
  exact ⟨huLt, hvLt, hwLt, rfl⟩

/-- Corollaries of `tagXor_sound_of_bus`: `< 256` (zero right), `< 128` (`+128`), `< 16` (`+240`). -/
theorem tagXor_byte_lt_256 {a : Goldilocks}
    (h : a.toNat < 256 ∧ (0 : Goldilocks).toNat < 256 ∧ a.toNat < 256 ∧ a.toNat = Nat.xor a.toNat (0 : Goldilocks).toNat) :
    a.toNat < 256 := h.1

theorem tagXor_lt_128 {a : Goldilocks}
    (h : a.toNat < 256 ∧ (Goldilocks.ofNat 128).toNat < 256 ∧
      (a + Goldilocks.ofNat 128).toNat < 256 ∧
      (a + Goldilocks.ofNat 128).toNat = Nat.xor a.toNat (Goldilocks.ofNat 128).toNat) :
    a.toNat < 128 := by
  have h128 : (Goldilocks.ofNat 128).toNat = 128 := by decide
  have hadd : (a + Goldilocks.ofNat 128).toNat = a.toNat + 128 := by
    rw [gl_toNat_eq_toZMod_val, Goldilocks.toZMod_add, toZMod_ofNat,
      show (a.toZMod : GoldilocksField) = (a.toNat : GoldilocksField) by
        rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]]
    have hlt : a.toNat + 128 < Goldilocks.order := by have := h.1; unfold Goldilocks.order; omega
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
  have hxor : Nat.xor a.toNat 128 = a.toNat + 128 := by
    rw [← hadd, ← h128]; exact h.2.2.2.symm
  exact xor_128_eq_add_implies_lt_128 h.1 hxor

theorem tagXor_lt_16 {a : Goldilocks}
    (h : a.toNat < 256 ∧ (Goldilocks.ofNat 240).toNat < 256 ∧
      (a + Goldilocks.ofNat 240).toNat < 256 ∧
      (a + Goldilocks.ofNat 240).toNat = Nat.xor a.toNat (Goldilocks.ofNat 240).toNat) :
    a.toNat < 16 := by
  have h240 : (Goldilocks.ofNat 240).toNat = 240 := by decide
  have hadd : (a + Goldilocks.ofNat 240).toNat = a.toNat + 240 := by
    rw [gl_toNat_eq_toZMod_val, Goldilocks.toZMod_add, toZMod_ofNat,
      show (a.toZMod : GoldilocksField) = (a.toNat : GoldilocksField) by
        rw [gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]]
    have hlt : a.toNat + 240 < Goldilocks.order := by have := h.1; unfold Goldilocks.order; omega
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
  have hxor : Nat.xor a.toNat 240 = a.toNat + 240 := by
    rw [← hadd, ← h240]; exact h.2.2.2.symm
  exact xor_240_eq_add_implies_lt_16 h.1 hxor

/-- Generic `TAG_CARRY4` extraction (`c0, c1, c2, c3 ≤ 2`). -/
theorem tagCarry4_sound_of_bus {m : ℕ} (hm : m ≤ 30)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem)
    (pubItems : List GlBusItem)
    (hwt : GlBusWellTyped ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      (((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).map GlBusItem.toModel))
    (hlenRow : ∀ g, (rowItems g).length ≤ 35) (hlenPub : pubItems.length ≤ 32)
    (hnoPub : ∀ it ∈ pubItems, it.2.1 ≠ tagCarry4)
    (honly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagCarry4 →
      it.1 = 1 ∨ it.1 = 0 ∨
      (∃ c0 c1 c2 c3 : ℕ, c0 ≤ 2 ∧ c1 ≤ 2 ∧ c2 ≤ 2 ∧ c3 ≤ 2 ∧
        it.2.2 = [Goldilocks.ofNat c0, Goldilocks.ofNat c1, Goldilocks.ofNat c2, Goldilocks.ofNat c3]))
    {v0 v1 v2 v3 : Goldilocks}
    (hex : (1, tagCarry4, [v0, v1, v2, v3]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    ∃ c0 c1 c2 c3 : ℕ, c0 ≤ 2 ∧ c1 ≤ 2 ∧ c2 ≤ 2 ∧ c3 ≤ 2 ∧
      v0 = Goldilocks.ofNat c0 ∧ v1 = Goldilocks.ofNat c1 ∧
      v2 = Goldilocks.ofNat c2 ∧ v3 = Goldilocks.ofNat c3 := by
  let traceBus := (List.finRange (2 ^ (m - 2))).flatMap rowItems
  let bus := traceBus ++ pubItems
  have hbusLen : bus.length < Goldilocks.order := by
    have htr : traceBus.length ≤ 35 * 2 ^ (m - 2) := by
      have haux : ∀ l : List (Fin (2 ^ (m - 2))), (l.flatMap rowItems).length ≤ 35 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hlenRow x; omega
      simpa [traceBus, List.length_finRange] using haux (List.finRange (2 ^ (m - 2)))
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
    have hord : 35 * 2 ^ 28 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hbl : bus.length = traceBus.length + pubItems.length := List.length_append
    omega
  have hc1 : (1 : Goldilocks) ≠ 0 := by decide
  have hc1Nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, _, hvals, hserv⟩ :=
    glBus_exists_server_of_const_client hwt hbal tagCarry4 (by decide) [v0, v1, v2, v3] rfl (1 : Goldilocks) hc1
      (fun it => ∃ c0 c1 c2 c3 : ℕ, c0 ≤ 2 ∧ c1 ≤ 2 ∧ c2 ≤ 2 ∧ c3 ≤ 2 ∧
        it.2.2 = [Goldilocks.ofNat c0, Goldilocks.ofNat c1, Goldilocks.ofNat c2, Goldilocks.ofNat c3])
      (Or.inl (by rw [hc1Nat, one_mul]; exact hbusLen))
      ⟨(1, tagCarry4, [v0, v1, v2, v3]), List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g, _, hmem⟩
          exact honly g it hmem htag
        · exact absurd htag (hnoPub it h2))
  rcases hserv with ⟨c0, c1, c2, c3, hc0, hc1', hc2, hc3, heq⟩
  rw [hvals] at heq
  rcases List.cons.inj heq with ⟨e0, heq⟩
  rcases List.cons.inj heq with ⟨e1, heq⟩
  rcases List.cons.inj heq with ⟨e2, heq⟩
  rcases List.cons.inj heq with ⟨e3, _⟩
  exact ⟨c0, c1, c2, c3, hc0, hc1', hc2, hc3, e0, e1, e2, e3⟩

/-- Generic `TAG_V7_CIRC` (`DomH0Lut(32)`) extraction (`domId < 24` and exact `H0[6..7]` limbs). -/
theorem tagV7Circ_sound_of_bus {m : ℕ} (hm : m ≤ 30)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem)
    (pubItems : List GlBusItem)
    (hwt : GlBusWellTyped ((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      (((List.finRange (2 ^ (m - 2))).flatMap rowItems ++ pubItems).map GlBusItem.toModel))
    (hlenRow : ∀ g, (rowItems g).length ≤ 35) (hlenPub : pubItems.length ≤ 32)
    (hnoPub : ∀ it ∈ pubItems, it.2.1 ≠ tagV7Circ)
    (honly : ∀ (g : Fin (2 ^ (m - 2))) (it : GlBusItem), it ∈ rowItems g → it.2.1 = tagV7Circ →
      it.1 = 1 ∨ it.1 = 0 ∨
      (let t := domH0LutTuple (xHiOfBool (bitsOfNat (m - 2) g.val))
       it.2.2 = [0, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]))
    {domId h6Lo h6Hi h7Lo h7Hi : Goldilocks}
    (hex : (1, tagV7Circ, [0, domId, h6Lo, h6Hi, h7Lo, h7Hi]) ∈ (List.finRange (2 ^ (m - 2))).flatMap rowItems) :
    domId.toNat < numBlake2bDomains ∧
    let h0 := blake2bDomainH0 domId.toNat
    h6Lo = Goldilocks.ofNat (h0.w6.toNat % 2 ^ 32) ∧
    h6Hi = Goldilocks.ofNat (h0.w6.toNat / 2 ^ 32) ∧
    h7Lo = Goldilocks.ofNat (h0.w7.toNat % 2 ^ 32) ∧
    h7Hi = Goldilocks.ofNat (h0.w7.toNat / 2 ^ 32) := by
  let traceBus := (List.finRange (2 ^ (m - 2))).flatMap rowItems
  let bus := traceBus ++ pubItems
  have hbusLen : bus.length < Goldilocks.order := by
    have htr : traceBus.length ≤ 35 * 2 ^ (m - 2) := by
      have haux : ∀ l : List (Fin (2 ^ (m - 2))), (l.flatMap rowItems).length ≤ 35 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hlenRow x; omega
      simpa [traceBus, List.length_finRange] using haux (List.finRange (2 ^ (m - 2)))
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
    have hord : 35 * 2 ^ 28 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hbl : bus.length = traceBus.length + pubItems.length := List.length_append
    omega
  have hc1 : (1 : Goldilocks) ≠ 0 := by decide
  have hc1Nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, _, hvals, g, hserv⟩ :=
    glBus_exists_server_of_const_client hwt hbal tagV7Circ (by decide)
      [0, domId, h6Lo, h6Hi, h7Lo, h7Hi] rfl (1 : Goldilocks) hc1
      (fun it => ∃ g : Fin (2 ^ (m - 2)),
        let t := domH0LutTuple (xHiOfBool (bitsOfNat (m - 2) g.val))
        it.2.2 = [0, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2])
      (Or.inl (by rw [hc1Nat, one_mul]; exact hbusLen))
      ⟨(1, tagV7Circ, [0, domId, h6Lo, h6Hi, h7Lo, h7Hi]), List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g, _, hmem⟩
          rcases honly g it hmem htag with h1' | h0' | h3'
          · exact Or.inl h1'
          · exact Or.inr (Or.inl h0')
          · exact Or.inr (Or.inr ⟨g, h3'⟩)
        · exact absurd htag (hnoPub it h2))
  rw [hvals] at hserv
  have hdom := domH0LutTuple_valid_for_all_32 g.val (xHiOfBool (bitsOfNat (m - 2) g.val))
    (fun i _ => xHiOfBool_bitsOfNat_getD g i)
  dsimp only at hdom
  rcases hdom with ⟨hdomLt, hdomEq⟩
  rw [hdomEq] at hserv
  rcases List.cons.inj hserv with ⟨_, hserv⟩
  rcases List.cons.inj hserv with ⟨ed, hserv⟩
  rcases List.cons.inj hserv with ⟨e6l, hserv⟩
  rcases List.cons.inj hserv with ⟨e6h, hserv⟩
  rcases List.cons.inj hserv with ⟨e7l, hserv⟩
  rcases List.cons.inj hserv with ⟨e7h, _⟩
  have hdomNat : domId.toNat = if g.val % 32 < numBlake2bDomains then g.val % 32 else 0 := by
    rw [ed, gl_toNat_eq_toZMod_val, toZMod_fieldOfNat, ZMod.val_natCast_of_lt]
    unfold numBlake2bDomains Goldilocks.order at *; omega
  rw [hdomNat]
  refine ⟨hdomLt, ?_, ?_, ?_, ?_⟩
  · exact e6l.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))
  · exact e6h.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))
  · exact e7l.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))
  · exact e7h.trans (toZMod_injective (by rw [toZMod_fieldOfNat, toZMod_ofNat]))

private theorem glBusItem_tag_ne {c : Goldilocks} {t1 t2 : ℕ} {vs : List Goldilocks} (h : t1 ≠ t2) :
    (c, t1, vs).2.1 ≠ t2 := h

/-- `WhirVerAir` `TAG_PHASE_CFG` (`PhaseProgLut(2048)`) extraction: every FSM row's
`(st, op, p0, p1, p2, nxt)` tuple equals `phaseProgEntryAt d phaseTable` for some `d < 2048`! -/
theorem whirVer_tagPhaseCfg_sound {m : ℕ} (hm : m ≤ 30)
    (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (pubItems : List GlBusItem)
    (hwt : GlBusWellTyped (whirVerTraceBusItems phaseTable W ++ pubItems))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced
      ((whirVerTraceBusItems phaseTable W ++ pubItems).map GlBusItem.toModel))
    (hlenPub : pubItems.length ≤ 32)
    (hnoPub : ∀ it ∈ pubItems, it.2.1 ≠ tagPhaseCfg)
    {st op p0 p1 p2 nxt : Goldilocks}
    (hex : (1, tagPhaseCfg, [st, op, p0, p1, p2, nxt]) ∈ whirVerTraceBusItems phaseTable W) :
    st.toNat < phaseLutSize ∧
    (st, op, p0, p1, p2, nxt) = phaseProgEntryAt st.toNat phaseTable := by
  let bus := whirVerTraceBusItems phaseTable W ++ pubItems
  have hbusLen : bus.length < Goldilocks.order := by
    have htr := (whirVerTraceBusItems_bounds phaseTable W).1
    have hpow : 2 ^ (m - 2) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by omega)
    have hord : 35 * 2 ^ 28 + 32 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hbl : bus.length = (whirVerTraceBusItems phaseTable W).length + pubItems.length := List.length_append
    omega
  have hc1 : (1 : Goldilocks) ≠ 0 := by decide
  have hc1Nat : (1 : Goldilocks).toNat = 1 := by decide
  obtain ⟨it, _, _, hvals, g, hserv⟩ :=
    glBus_exists_server_of_const_client hwt hbal tagPhaseCfg (by decide)
      [st, op, p0, p1, p2, nxt] rfl (1 : Goldilocks) hc1
      (fun it => ∃ g : Fin (2 ^ (m - 2)),
        let t := phaseProgEntryAt g.val phaseTable
        it.2.2 = [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2])
      (Or.inl (by rw [hc1Nat, one_mul]; exact hbusLen))
      ⟨(1, tagPhaseCfg, [st, op, p0, p1, p2, nxt]), List.mem_append_left _ hex, rfl, rfl, rfl⟩
      (fun it hit htag _ => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨g, _, hmem⟩
          unfold whirVerRowBusItems at hmem; dsimp only at hmem
          have hhdr : ∀ (w : MacroRow Goldilocks) (eN yN : Fin 5 → Goldilocks) (it : GlBusItem),
              it ∈ fsmHeaderBusItems w eN yN → it.2.1 = tagPhaseCfg → it.1 = 1 := fun w eN yN it hm ht => by
            unfold fsmHeaderBusItems at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rfl | exact absurd ht (glBusItem_tag_ne (by decide))
          revert hmem
          cases whirVerRowModeOf (W g) <;> intro hmem
          · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (ext5DagBusItems_inTags _) (by decide) hmem)
          · unfold whirVerTableBusItems at hmem
            rcases List.mem_append.mp hmem with ht1 | ht2
            · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) ht1)
            · simp only [List.mem_singleton] at ht2; subst ht2; exact Or.inr (Or.inr ⟨g, rfl⟩)
          · unfold fsmMathABusItems at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact Or.inl (hhdr _ _ _ it h1 htag)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl <;> exact absurd htag (glBusItem_tag_ne (by decide))
          · unfold fsmMerkleBusItems at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact Or.inl (hhdr _ _ _ it h1 htag)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd htag (glBusItem_tag_ne (by decide))
          · unfold fsmMathBBusItems at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact Or.inl (hhdr _ _ _ it h1 htag)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl <;> exact absurd htag (glBusItem_tag_ne (by decide))
          · unfold fsmChBusItems at hmem
            generalize fsmChOh (W g) = oh at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact Or.inl (hhdr _ _ _ it h1 htag)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd htag (glBusItem_tag_ne (by decide))
          · exact absurd htag (glBusInTags_ne (sDagAuthBusItems_inTags _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (sMemBusItems_inTags _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (whirVerDMerkleBusItems_inTags _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hmem)
          · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hmem)
        · exact absurd htag (hnoPub it h2))
  rw [hvals] at hserv
  rcases List.cons.inj hserv with ⟨e0, hserv⟩
  rcases List.cons.inj hserv with ⟨e1, hserv⟩
  rcases List.cons.inj hserv with ⟨e2, hserv⟩
  rcases List.cons.inj hserv with ⟨e3, hserv⟩
  rcases List.cons.inj hserv with ⟨e4, hserv⟩
  rcases List.cons.inj hserv with ⟨e5, _⟩
  have hstEq : (phaseProgEntryAt g.val phaseTable).1 = Goldilocks.ofNat (g.val % phaseLutSize) := by
    unfold phaseProgEntryAt; dsimp only; split_ifs <;> rfl
  have hdLt : g.val % phaseLutSize < phaseLutSize := Nat.mod_lt _ (by unfold phaseLutSize; decide)
  have hstNat : st.toNat = g.val % phaseLutSize := by
    rw [e0, hstEq, gl_toNat_eq_toZMod_val, toZMod_ofNat, ZMod.val_natCast_of_lt]
    unfold phaseLutSize Goldilocks.order at *; omega
  have hmodId : (g.val % phaseLutSize) % phaseLutSize = g.val % phaseLutSize :=
    Nat.mod_eq_of_lt hdLt
  refine ⟨by omega, ?_⟩
  have hphEq : phaseProgEntryAt st.toNat phaseTable = phaseProgEntryAt g.val phaseTable := by
    rw [hstNat]; unfold phaseProgEntryAt; simp only [hmodId]
  rw [hphEq]
  exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 e5))))

end Cryptix.CertiWHIR.Exec.TraceExtract
