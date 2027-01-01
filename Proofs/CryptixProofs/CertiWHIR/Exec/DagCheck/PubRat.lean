import CryptixProofs.CertiWHIR.Exec.DagCheck.Core

/-!
# Certified Static Checker for `OUT_PUB_RAT` (`DagCheck/PubRat.lean`)

Statically verifies that a compiled `WhirVerDag` (`Array DagEntry`) computes the exact signed
public LogUp rational boundary sum `computeSignedPubRat` at `DagReg.outPubRat (352)` for both:

- **Direct `Hop 4` / `Hop 4a`** (`hasHop3Vk = false`, `19` terms: `innerVk` + `claim` + `11`
  `microVmBoundaryEntries` of inner `Hop 3` `CoreChipAir` v2), and
- **Bridged `Hop 4b`** (`hasHop3Vk = true`, `23` terms: `innerVk` + `claim` + `hop3Vk` + `11`
  `whirVerBoundaryEntries` of inner `Hop 4a` `WhirVerAir`).

### Verification Strategy
1. **Linear-chain peeling:** `peelLinearChain` flattens `DagReg.outPubRat` down to inversion
   registers (`idx.inv r = some denReg`), handling arbitrary FMA fusion, operand swaps, copy
   gates, and `DagArena` term reordering.
2. **Inversion non-vanishing:** Every peeled term is verified as `c_i * inv(denReg_i)` via
   `DagIndex.inv_toModel`, automatically certifying `regs denReg_i ≠ 0` and
   `regs invReg_i = (regs denReg_i).inv`.
3. **Shared-memo symbolic denominator evaluation:** All denominator registers `denReg_i` are
   evaluated via `evalDagSPolyMany` stopping at `{alphaLu, betaBus, pubInnerVk+0..15,
   pubClaimDig+0..15}` (plus `pubHop3Vk+0..15` when `hasHop3Vk = true`).
4. **Order-independent multiset matching:** The evaluated `(coeff_i, denSPoly_i)` multiset is
   matched bijectively against the expected `TAG_PUB_IO` digest terms plus `constEntries`,
   proving `computeSignedPubRat ... = some (regs DagReg.outPubRat)` directly via `Fp5Model`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.DagCheck

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound
  Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 1. Atom Map & Symbolic `busFingerprint` Denominator Polynomials -/

/-- Symbolic atom cut-points for `OUT_PUB_RAT`: maps every public input register in
`{alphaLu, betaBus, pubInnerVk+0..15, pubClaimDig+0..15}` (plus `pubHop3Vk+0..15` when
`hasHop3Vk = true`) to its own register ID as an `SPoly` variable. -/
@[inline] def pubRatAtoms (hasHop3Vk : Bool) (reg : Nat) : Option Nat :=
  if reg == DagReg.alphaLu then some reg
  else if reg == DagReg.betaBus then some reg
  else if DagReg.pubInnerVk ≤ reg && reg < DagReg.pubInnerVk + 16 then some reg
  else if DagReg.pubClaimDig ≤ reg && reg < DagReg.pubClaimDig + 16 then some reg
  else if hasHop3Vk && DagReg.pubHop3Vk ≤ reg && reg < DagReg.pubHop3Vk + 16 then some reg
  else none

private theorem pubRatAtoms_eq {hasHop3Vk : Bool} {reg v : Nat}
    (h : pubRatAtoms hasHop3Vk reg = some v) : v = reg := by
  unfold pubRatAtoms at h
  split_ifs at h <;> cases h <;> rfl

/-- Symbolic `SPoly` mirror of `Ext5Air.busFingerprintGo`. -/
def busFingerprintSPolyGo (betaP : SPoly) : List SPoly → SPoly → SPoly → SPoly
  | [], acc, _ => acc
  | v :: rest, acc, pow => busFingerprintSPolyGo betaP rest (acc + pow * v) (pow * betaP)

/-- Symbolic `SPoly` mirror of `Ext5Air.busFingerprint` with `betaBus = X_{DagReg.betaBus}`. -/
def busFingerprintSPoly (tag : Nat) (vals : List SPoly) : SPoly :=
  let betaP := SPoly.var DagReg.betaBus
  busFingerprintSPolyGo betaP vals (SPoly.const (Goldilocks.ofNat tag)) betaP

/-- Symbolic `SPoly` for the LogUp denominator `alphaLu - busFingerprint betaBus tag vals`. -/
def pubDenSPoly (tag : Nat) (vals : List SPoly) : SPoly :=
  SPoly.var DagReg.alphaLu - busFingerprintSPoly tag vals

private theorem busFingerprintSPolyGo_eval (regs : Nat → GoldilocksExt5) :
    ∀ {ps : List SPoly} {vs : List GoldilocksExt5}
      (accP powP : SPoly) (acc pow : GoldilocksExt5),
      List.Forall₂ (fun p v => p.eval (fun r => (regs r).toModel) = v.toModel) ps vs →
      accP.eval (fun r => (regs r).toModel) = acc.toModel →
      powP.eval (fun r => (regs r).toModel) = pow.toModel →
      (busFingerprintSPolyGo (SPoly.var DagReg.betaBus) ps accP powP).eval
        (fun r => (regs r).toModel) =
        (busFingerprintGo (regs DagReg.betaBus) vs acc pow).toModel
  | [], [], accP, _, acc, _, .nil, hacc, _ => hacc
  | p :: ps, v :: vs, accP, powP, acc, pow, .cons hp hrest, hacc, hpow => by
    unfold busFingerprintSPolyGo busFingerprintGo
    refine busFingerprintSPolyGo_eval regs (accP + powP * p) (powP * SPoly.var DagReg.betaBus)
      (acc.add (pow.mul v)) (pow.mul (regs DagReg.betaBus)) hrest ?_ ?_
    · rw [SPoly.eval_add_inst, SPoly.eval_mul_inst, hacc, hpow, hp,
        ext5_toModel_add, ext5_toModel_mul]
    · rw [SPoly.eval_mul_inst, hpow, SPoly.eval_var, ext5_toModel_mul]

private theorem pubDenSPoly_eval (regs : Nat → GoldilocksExt5) (tag : Nat)
    {ps : List SPoly} {vs : List GoldilocksExt5}
    (hvs : List.Forall₂ (fun p v => p.eval (fun r => (regs r).toModel) = v.toModel) ps vs) :
    (pubDenSPoly tag ps).eval (fun r => (regs r).toModel) =
      ((regs DagReg.alphaLu).sub (busFingerprint (regs DagReg.betaBus) tag vs)).toModel := by
  unfold pubDenSPoly busFingerprintSPoly busFingerprint
  rw [SPoly.eval_sub_inst, SPoly.eval_var, ext5_toModel_sub]
  congr 1
  exact busFingerprintSPolyGo_eval regs (SPoly.const (Goldilocks.ofNat tag))
    (SPoly.var DagReg.betaBus) (ext5OfNat tag) (regs DagReg.betaBus) hvs
    (by rw [SPoly.eval_const_ofNat, toModel_ext5OfNat])
    (SPoly.eval_var _ _)

/-! ## 2. Expected `(coeff, denSPoly)` Terms for Digest Inputs & Constant Boundary Entries -/

/-- Convert a signed integer multiplicity into `Goldilocks`, matching `Hop4Air.ext5OfInt`. -/
@[inline] def glOfInt (m : Int) : Goldilocks :=
  if m ≥ 0 then Goldilocks.ofNat m.toNat else (Goldilocks.ofNat (-m).toNat).neg

private theorem toModel_ext5OfInt (m : Int) :
    (ext5OfInt m).toModel = Fp5Model.embedHom (glOfInt m).toZMod := by
  unfold ext5OfInt glOfInt ext5OfNat
  split_ifs
  · rw [toModel_embed, Fp5Model.embedHom_apply]
  · rw [ext5_toModel_neg, toModel_embed, gl_toZMod_neg, map_neg, Fp5Model.embedHom_apply]

/-- Extract the base-field scalar `v.c0` iff `v` has zero extension coordinates `c1..c4`. -/
@[inline] def ext5ToBase? (v : GoldilocksExt5) : Option Goldilocks :=
  if v.c1 == Goldilocks.zero && v.c2 == Goldilocks.zero &&
     v.c3 == Goldilocks.zero && v.c4 == Goldilocks.zero then
    some v.c0
  else
    none

private theorem ext5ToBase?_eval {v : GoldilocksExt5} {c : Goldilocks}
    (h : ext5ToBase? v = some c) (env : Nat → Fp5Model) :
    (SPoly.const c).eval env = v.toModel := by
  unfold ext5ToBase? at h
  split_ifs at h with hzero
  cases h
  simp only [Bool.and_eq_true] at hzero
  have hc1 : v.c1.toZMod = 0 := (Goldilocks.beq_iff_toZMod v.c1 Goldilocks.zero).mp hzero.1.1.1
  have hc2 : v.c2.toZMod = 0 := (Goldilocks.beq_iff_toZMod v.c2 Goldilocks.zero).mp hzero.1.1.2
  have hc3 : v.c3.toZMod = 0 := (Goldilocks.beq_iff_toZMod v.c3 Goldilocks.zero).mp hzero.1.2
  have hc4 : v.c4.toZMod = 0 := (Goldilocks.beq_iff_toZMod v.c4 Goldilocks.zero).mp hzero.2
  rw [SPoly.eval_const, Fp5Model.embedHom_apply]
  ext
  · rfl
  · exact hc1.symm
  · exact hc2.symm
  · exact hc3.symm
  · exact hc4.symm

/-- Convert a list of base-field `GoldilocksExt5` values to constant `SPoly`s (fail-closed on any
non-base-field coordinate). -/
def constValsToSPoly : List GoldilocksExt5 → Option (List SPoly)
  | [] => some []
  | v :: vs =>
    match ext5ToBase? v, constValsToSPoly vs with
    | some c, some ps => some (SPoly.const c :: ps)
    | _, _ => none

private theorem constValsToSPoly_eval {vs : List GoldilocksExt5} {ps : List SPoly}
    (h : constValsToSPoly vs = some ps) (env : Nat → Fp5Model) :
    List.Forall₂ (fun p v => p.eval env = v.toModel) ps vs := by
  induction vs generalizing ps with
  | nil =>
    cases h
    exact .nil
  | cons v rest ih =>
    unfold constValsToSPoly at h
    cases hb : ext5ToBase? v with
    | none => simp [hb] at h
    | some c =>
      cases hr : constValsToSPoly rest with
      | none => simp [hb, hr] at h
      | some prs =>
        simp only [hb, hr, Option.some.injEq] at h
        subst h
        exact .cons (ext5ToBase?_eval hb env) (ih hr)

/-- Convert constant `SignedPubEntry`s into expected `(coeff, denSPoly)` pairs, skipping
`mult = 0` entries (matching `computeSignedPubRat`) and failing closed on non-base-field values. -/
def constEntriesExpectedTerms : List SignedPubEntry → Option (List (Goldilocks × SPoly))
  | [] => some []
  | e :: es =>
    match constEntriesExpectedTerms es with
    | none => none
    | some rest =>
      if e.mult == 0 then some rest
      else
        match constValsToSPoly e.vals with
        | none => none
        | some ps => some ((glOfInt e.mult, pubDenSPoly e.tag ps) :: rest)

/-- Expected `(1, alphaLu - fp(tagPubIo, [slotBase + k, regBase+(4k+0..3)]))` term for one
4-limb chunk `k ∈ {0, 1, 2, 3}` of a `Digest64`. -/
def digestChunkExpectedTerm (slotBase regBase k : Nat) : Goldilocks × SPoly :=
  let vals : List SPoly := [
    SPoly.const (Goldilocks.ofNat (slotBase + k)),
    SPoly.var (regBase + (4 * k + 0)),
    SPoly.var (regBase + (4 * k + 1)),
    SPoly.var (regBase + (4 * k + 2)),
    SPoly.var (regBase + (4 * k + 3))
  ]
  (Goldilocks.one, pubDenSPoly tagPubIo vals)

/-- The 4 expected `TAG_PUB_IO` terms for a `Digest64` loaded at `DagReg` `regBase`..`regBase+15`. -/
def digestExpectedTerms (slotBase regBase : Nat) : List (Goldilocks × SPoly) :=
  [digestChunkExpectedTerm slotBase regBase 0,
   digestChunkExpectedTerm slotBase regBase 1,
   digestChunkExpectedTerm slotBase regBase 2,
   digestChunkExpectedTerm slotBase regBase 3]

/-- Full expected `(coeff, denSPoly)` list for `OUT_PUB_RAT` (direct: 8 digest terms + `constTerms`;
bridged: 12 digest terms + `constTerms`). -/
def pubRatExpectedTerms (hasHop3Vk : Bool)
    (constTerms : List (Goldilocks × SPoly)) : List (Goldilocks × SPoly) :=
  let base := digestExpectedTerms 0 DagReg.pubInnerVk ++ digestExpectedTerms 4 DagReg.pubClaimDig
  if hasHop3Vk then base ++ digestExpectedTerms 8 DagReg.pubHop3Vk ++ constTerms
  else base ++ constTerms

/-! ## 3. Peeling `OUT_PUB_RAT` into Scalar-Weighted Inversion Terms & Multiset Matching -/

/-- Extract `(coeff, denReg)` from a single peeled `LinTerm`:
- `.reg r`: `idx.inv (idx.unboxCopy r) = some den` yields `(1, den)`
- `.prod a b`: one operand is a constant `c` (through optional copy) and the other (through
  optional copy) is an inversion gate of `den`, yielding `(c, den)`. -/
def extractInvTerm (idx : DagIndex) : LinTerm → Option (Goldilocks × Nat)
  | .reg r =>
    match idx.inv (idx.unboxCopy r) with
    | some den => some (Goldilocks.one, den)
    | none => none
  | .prod a b =>
    match idx.constValThroughCopy a, idx.inv (idx.unboxCopy b) with
    | some c, some den => some (c, den)
    | _, _ =>
      match idx.constValThroughCopy b, idx.inv (idx.unboxCopy a) with
      | some c, some den => some (c, den)
      | _, _ => none

/-- Extract `(coeff, denReg)` pairs from all peeled `LinTerm`s, dropping literal zero registers
and failing closed if any other term is not a scalar-weighted inversion gate. -/
def extractInvTerms (idx : DagIndex) : List LinTerm → Option (List (Goldilocks × Nat))
  | [] => some []
  | t :: ts =>
    match extractInvTerms idx ts with
    | none => none
    | some rest =>
      match t with
      | .reg r =>
        if idx.literalThroughCopy r Goldilocks.zero then some rest
        else
          match extractInvTerm idx (.reg r) with
          | some pair => some (pair :: rest)
          | none => none
      | .prod a b =>
        match extractInvTerm idx (.prod a b) with
        | some pair => some (pair :: rest)
        | none => none

/-- Sum `∑ c_i * (regs den_i)⁻¹` in `Fp5Model`. -/
noncomputable def invPairsSum (regs : Nat → GoldilocksExt5) : List (Goldilocks × Nat) → Fp5Model
  | [] => 0
  | (c, den) :: rest => Fp5Model.embedHom c.toZMod * (regs den).toModel⁻¹ + invPairsSum regs rest

/-- Sum `∑ c_i * (p_i.eval env)⁻¹` in `Fp5Model`. -/
noncomputable def polyTermsSum (env : Nat → Fp5Model) : List (Goldilocks × SPoly) → Fp5Model
  | [] => 0
  | (c, p) :: rest => Fp5Model.embedHom c.toZMod * (p.eval env)⁻¹ + polyTermsSum env rest

private theorem extractInvTerm_sound {idx : DagIndex} {t : LinTerm} {c : Goldilocks} {den : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : extractInvTerm idx t = some (c, den))
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs den).toModel ≠ 0 ∧
    t.evalModel regs = Fp5Model.embedHom c.toZMod * (regs den).toModel⁻¹ := by
  cases t with
  | reg r =>
    unfold extractInvTerm at h
    cases hi : idx.inv (idx.unboxCopy r) with
    | none => simp [hi] at h
    | some d =>
      simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hne, hinv⟩ := idx.inv_toModel hi hs
      refine ⟨hne, ?_⟩
      rw [LinTerm.evalModel_reg, ← idx.unboxCopy_toModel r hs, hinv, gl_toZMod_one, map_one, one_mul]
  | prod a b =>
    unfold extractInvTerm at h
    cases hca : idx.constValThroughCopy a with
    | some ca =>
      cases hib : idx.inv (idx.unboxCopy b) with
      | some db =>
        simp only [hca, hib, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hne, hinv⟩ := idx.inv_toModel hib hs
        refine ⟨hne, ?_⟩
        rw [LinTerm.evalModel_prod, idx.constValThroughCopy_toModel hca hs,
          ← idx.unboxCopy_toModel b hs, hinv]
      | none =>
        simp only [hca, hib] at h
        cases hcb : idx.constValThroughCopy b with
        | none => simp [hcb] at h
        | some cb =>
          cases hia : idx.inv (idx.unboxCopy a) with
          | none => simp [hcb, hia] at h
          | some da =>
            simp only [hcb, hia, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hne, hinv⟩ := idx.inv_toModel hia hs
            refine ⟨hne, ?_⟩
            rw [LinTerm.evalModel_prod, idx.constValThroughCopy_toModel hcb hs,
              ← idx.unboxCopy_toModel a hs, hinv, mul_comm]
    | none =>
      simp only [hca] at h
      cases hcb : idx.constValThroughCopy b with
      | none => simp [hcb] at h
      | some cb =>
        cases hia : idx.inv (idx.unboxCopy a) with
        | none => simp [hcb, hia] at h
        | some da =>
          simp only [hcb, hia, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hne, hinv⟩ := idx.inv_toModel hia hs
          refine ⟨hne, ?_⟩
          rw [LinTerm.evalModel_prod, idx.constValThroughCopy_toModel hcb hs,
            ← idx.unboxCopy_toModel a hs, hinv, mul_comm]

private theorem extractInvTerms_sound {idx : DagIndex} {regs : Nat → GoldilocksExt5}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ {terms : List LinTerm} {pairs : List (Goldilocks × Nat)},
      extractInvTerms idx terms = some pairs →
      (∀ pair ∈ pairs, (regs pair.2).toModel ≠ 0) ∧
      linTermsSum regs terms = invPairsSum regs pairs
  | [], pairs, h => by
    cases h
    exact ⟨fun _ hm => (by cases hm), rfl⟩
  | t :: ts, pairs, h => by
    unfold extractInvTerms at h
    cases hrest : extractInvTerms idx ts with
    | none => simp [hrest] at h
    | some rpairs =>
      simp only [hrest] at h
      obtain ⟨hnzRest, hsumRest⟩ := extractInvTerms_sound hs hrest
      cases t with
      | reg r =>
        dsimp only at h
        split_ifs at h with hzero
        · cases h
          have hr0 : (regs r).toModel = 0 := by
            rw [idx.literalThroughCopy_toModel hzero hs, gl_toZMod_zero, map_zero]
          refine ⟨hnzRest, ?_⟩
          simp [linTermsSum, LinTerm.evalModel_reg, hr0, hsumRest]
        · cases he : extractInvTerm idx (.reg r) with
          | none => simp [he] at h
          | some pair =>
            simp only [he, Option.some.injEq] at h
            subst h
            obtain ⟨hne, hterm⟩ := extractInvTerm_sound he hs
            refine ⟨fun p hp => ?_, ?_⟩
            · rcases List.mem_cons.mp hp with rfl | hm
              · exact hne
              · exact hnzRest p hm
            · simp only [linTermsSum, invPairsSum, hterm, hsumRest]
      | prod a b =>
        dsimp only at h
        cases he : extractInvTerm idx (.prod a b) with
        | none => simp [he] at h
        | some pair =>
          simp only [he, Option.some.injEq] at h
          subst h
          obtain ⟨hne, hterm⟩ := extractInvTerm_sound he hs
          refine ⟨fun p hp => ?_, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hm
            · exact hne
            · exact hnzRest p hm
          · simp only [linTermsSum, invPairsSum, hterm, hsumRest]

private theorem invPairs_zip_sound {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model} :
    ∀ (invPairs : List (Goldilocks × Nat)) (denPolys : List SPoly),
      denPolys.length = invPairs.length →
      (∀ pair ∈ invPairs, (regs pair.2).toModel ≠ 0) →
      (∀ (i : Nat) (hr : i < invPairs.length) (hp : i < denPolys.length),
        (regs invPairs[i].2).toModel = denPolys[i].eval env) →
      (∀ x ∈ (invPairs.map Prod.fst).zip denPolys, x.2.eval env ≠ 0) ∧
      invPairsSum regs invPairs = polyTermsSum env ((invPairs.map Prod.fst).zip denPolys)
  | [], [], _, _, _ => ⟨fun _ hm => (by cases hm), rfl⟩
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen
  | (c, d) :: rest, p :: ps, hlen, hnz, hev => by
    have h0 : (regs d).toModel = p.eval env := hev 0 (by simp) (by simp)
    have hnz0 : p.eval env ≠ 0 := h0 ▸ hnz (c, d) (List.mem_cons_self ..)
    obtain ⟨hnzRest, hsumRest⟩ := invPairs_zip_sound rest ps (by simpa using hlen)
      (fun x hx => hnz x (List.mem_cons_of_mem _ hx))
      (fun i hr hp => hev (i + 1) (by simpa using hr) (by simpa using hp))
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact hnz0
      · exact hnzRest x hmem
    · simp only [List.map_cons, List.zip_cons_cons, invPairsSum, polyTermsSum, h0, hsumRest]

/-- Remove the first occurrence of `target` from `xs` using canonical `Goldilocks` and `SPoly`
equality, returning `some remaining` on match. -/
def removeFirstMatch (target : Goldilocks × SPoly) :
    List (Goldilocks × SPoly) → Option (List (Goldilocks × SPoly))
  | [] => none
  | x :: xs =>
    if x.1 == target.1 && x.2 == target.2 then some xs
    else
      match removeFirstMatch target xs with
      | some rest => some (x :: rest)
      | none => none

/-- Order-independent exact multiset equality between `expected` and `actual` `(coeff, denSPoly)`
term lists. -/
def matchTermMultiset : List (Goldilocks × SPoly) → List (Goldilocks × SPoly) → Bool
  | [], actual => actual.isEmpty
  | t :: ts, actual =>
    match removeFirstMatch t actual with
    | some rest => matchTermMultiset ts rest
    | none => false

private theorem removeFirstMatch_sound (env : Nat → Fp5Model) (target : Goldilocks × SPoly) :
    ∀ {actual rest : List (Goldilocks × SPoly)},
      removeFirstMatch target actual = some rest →
      (∀ x ∈ actual, x.2.eval env ≠ 0) →
      target.2.eval env ≠ 0 ∧
      (∀ x ∈ rest, x.2.eval env ≠ 0) ∧
      polyTermsSum env actual =
        Fp5Model.embedHom target.1.toZMod * (target.2.eval env)⁻¹ + polyTermsSum env rest
  | [], _, h, _ => by cases h
  | x :: xs, rest, h, hnz => by
    unfold removeFirstMatch at h
    split_ifs at h with heq
    · cases h
      simp only [Bool.and_eq_true] at heq
      have hc : x.1.toZMod = target.1.toZMod := (Goldilocks.beq_iff_toZMod x.1 target.1).mp heq.1
      have hp : x.2 = target.2 := SPoly.eq_of_beq heq.2
      refine ⟨hp ▸ hnz x (List.mem_cons_self ..), fun y hy => hnz y (List.mem_cons_of_mem _ hy), ?_⟩
      simp only [polyTermsSum, hc, hp]
    · cases hr : removeFirstMatch target xs with
      | none => simp [hr] at h
      | some rs =>
        simp only [hr, Option.some.injEq] at h
        subst h
        obtain ⟨htNz, hrsNz, hsum⟩ :=
          removeFirstMatch_sound env target hr (fun y hy => hnz y (List.mem_cons_of_mem _ hy))
        refine ⟨htNz, fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hmem
          · exact hnz y (List.mem_cons_self ..)
          · exact hrsNz y hmem
        · simp only [polyTermsSum, hsum]
          ring

private theorem matchTermMultiset_sound (env : Nat → Fp5Model) :
    ∀ {expected actual : List (Goldilocks × SPoly)},
      matchTermMultiset expected actual = true →
      (∀ x ∈ actual, x.2.eval env ≠ 0) →
      (∀ x ∈ expected, x.2.eval env ≠ 0) ∧
      polyTermsSum env expected = polyTermsSum env actual
  | [], actual, h, _ => by
    unfold matchTermMultiset at h
    cases actual with
    | nil => exact ⟨fun _ hm => (by cases hm), rfl⟩
    | cons _ _ => simp at h
  | t :: ts, actual, h, hnz => by
    unfold matchTermMultiset at h
    cases hr : removeFirstMatch t actual with
    | none => simp [hr] at h
    | some rest =>
      simp only [hr] at h
      obtain ⟨htNz, hrestNz, hsum1⟩ := removeFirstMatch_sound env t hr hnz
      obtain ⟨htsNz, hsum2⟩ := matchTermMultiset_sound env h hrestNz
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact htNz
        · exact htsNz x hmem
      · simp only [polyTermsSum, hsum1, hsum2]

/-! ## 4. Top-Level Executable Checker (`checkPubRatIdx` & `checkPubRat`) -/

/-- `DagIndex`-reusing static checker for `DagReg.outPubRat (352)`.
Checks that `OUT_PUB_RAT` computes the exact signed rational sum of the `TAG_PUB_IO` digest
inputs (`innerVk`, `claim`, and `hop3Vk` iff `hasHop3Vk = true`) plus `constEntries`. -/
def checkPubRatIdx (idx : DagIndex) (hasHop3Vk : Bool)
    (constEntries : Array SignedPubEntry) : Bool :=
  match constEntriesExpectedTerms constEntries.toList with
  | none => false
  | some constTerms =>
    let expected := pubRatExpectedTerms hasHop3Vk constTerms
    let peelFuel := expected.length + 32
    let peeled := peelLinearChain idx (fun r => (idx.inv r).isSome) peelFuel DagReg.outPubRat
    match extractInvTerms idx peeled with
    | none => false
    | some invPairs =>
      match evalDagSPolyMany idx (pubRatAtoms hasHop3Vk) 128 (invPairs.map Prod.snd) with
      | none => false
      | some denPolys =>
        matchTermMultiset expected ((invPairs.map Prod.fst).zip denPolys)

/-- Static checker for `DagReg.outPubRat (352)` on a compiled `WhirVerDag` (`Array DagEntry`). -/
def checkPubRat (dag : Array DagEntry) (hasHop3Vk : Bool)
    (constEntries : Array SignedPubEntry) : Bool :=
  checkPubRatIdx (DagIndex.build dag) hasHop3Vk constEntries

/-! ## 5. Refinement Relation & Soundness Theorems -/

/-- Structural refinement between a list of `SignedPubEntry`s (as consumed by `computeSignedPubRat`)
and a list of expected `(coeff, denSPoly)` pairs under register assignment `regs`. -/
private inductive PubEntriesRefines (regs : Nat → GoldilocksExt5) :
    List SignedPubEntry → List (Goldilocks × SPoly) → Prop where
  | nil : PubEntriesRefines regs [] []
  | skipZero {e : SignedPubEntry} {es : List SignedPubEntry} {exp : List (Goldilocks × SPoly)} :
      e.mult = 0 →
      PubEntriesRefines regs es exp →
      PubEntriesRefines regs (e :: es) exp
  | cons {e : SignedPubEntry} {es : List SignedPubEntry}
      {c : Goldilocks} {p : SPoly} {exp : List (Goldilocks × SPoly)} :
      e.mult ≠ 0 →
      (ext5OfInt e.mult).toModel = Fp5Model.embedHom c.toZMod →
      ((regs DagReg.alphaLu).sub (busFingerprint (regs DagReg.betaBus) e.tag e.vals)).toModel =
        p.eval (fun r => (regs r).toModel) →
      PubEntriesRefines regs es exp →
      PubEntriesRefines regs (e :: es) ((c, p) :: exp)

private theorem PubEntriesRefines.append {regs : Nat → GoldilocksExt5}
    {es1 es2 : List SignedPubEntry} {exp1 exp2 : List (Goldilocks × SPoly)}
    (h1 : PubEntriesRefines regs es1 exp1) (h2 : PubEntriesRefines regs es2 exp2) :
    PubEntriesRefines regs (es1 ++ es2) (exp1 ++ exp2) := by
  induction h1 with
  | nil => exact h2
  | skipZero hm _ ih => exact .skipZero hm ih
  | cons hm hc hd _ ih => exact .cons hm hc hd ih

private theorem forIn_computeSignedPubRat_of_refines {regs : Nat → GoldilocksExt5}
    {es : List SignedPubEntry} {expected : List (Goldilocks × SPoly)}
    (hRef : PubEntriesRefines regs es expected)
    (hNz : ∀ x ∈ expected, x.2.eval (fun r => (regs r).toModel) ≠ 0)
    (acc0 : GoldilocksExt5) :
    ∃ acc1,
      forIn (m := Option) es acc0 (fun e acc => do
        if e.mult != 0 then
          let fp := busFingerprint (regs DagReg.betaBus) e.tag e.vals
          let den := (regs DagReg.alphaLu).sub fp
          if den == GoldilocksExt5.zero then failure
          pure (ForInStep.yield (acc.add ((ext5OfInt e.mult).mul den.inv)))
        else pure (ForInStep.yield acc)) = some acc1 ∧
      acc1.toModel = acc0.toModel + polyTermsSum (fun r => (regs r).toModel) expected := by
  induction hRef generalizing acc0 with
  | nil =>
    refine ⟨acc0, ?_, by simp [polyTermsSum]⟩
    simp [List.forIn_nil, pure]
  | @skipZero e es exp hm _ ih =>
    rw [List.forIn_cons]
    have hne : (e.mult != 0) = false := by simp [hm]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure]
    exact ih hNz acc0
  | @cons e es c p rest hm hc hd _ ih =>
    rw [List.forIn_cons]
    have hne : (e.mult != 0) = true := bne_iff_ne.mpr hm
    set den := (regs DagReg.alphaLu).sub (busFingerprint (regs DagReg.betaBus) e.tag e.vals)
    have hdenNzModel : den.toModel ≠ 0 := hd ▸ hNz (c, p) (List.mem_cons_self ..)
    have hdenNotZero : (den == GoldilocksExt5.zero) = false := by
      cases hbeq : (den == GoldilocksExt5.zero) with
      | false => rfl
      | true =>
        exfalso
        apply hdenNzModel
        exact ((GoldilocksExt5.beq_iff_toModel den GoldilocksExt5.zero).mp hbeq).trans
          ext5_toModel_zero
    simp only [hne, ↓reduceIte, den, hdenNotZero, Bool.false_eq_true, pure]
    set acc' := acc0.add ((ext5OfInt e.mult).mul den.inv)
    obtain ⟨acc1, hloop, hsum⟩ := ih (fun x hx => hNz x (List.mem_cons_of_mem _ hx)) acc'
    refine ⟨acc1, hloop, ?_⟩
    have hinv : den.inv.toModel = (den.toModel)⁻¹ := GoldilocksExt5.toModel_inv den
    rw [hsum]
    simp only [acc', polyTermsSum, ext5_toModel_add, ext5_toModel_mul, hinv, hc, hd]
    ring

private theorem computeSignedPubRat_of_refines {regs : Nat → GoldilocksExt5}
    {entries : Array SignedPubEntry} {expected : List (Goldilocks × SPoly)}
    (hRef : PubEntriesRefines regs entries.toList expected)
    (hNz : ∀ x ∈ expected, x.2.eval (fun r => (regs r).toModel) ≠ 0)
    (hSum : (regs DagReg.outPubRat).toModel = polyTermsSum (fun r => (regs r).toModel) expected) :
    computeSignedPubRat (regs DagReg.alphaLu) (regs DagReg.betaBus) entries =
      some (regs DagReg.outPubRat) := by
  obtain ⟨acc1, hloop, hacc1⟩ := forIn_computeSignedPubRat_of_refines hRef hNz GoldilocksExt5.zero
  rw [Array.forIn_toList] at hloop
  unfold computeSignedPubRat
  change (forIn (m := Option) entries GoldilocksExt5.zero (fun e acc => do
    if e.mult != 0 then
      let fp := busFingerprint (regs DagReg.betaBus) e.tag e.vals
      let den := (regs DagReg.alphaLu).sub fp
      if den == GoldilocksExt5.zero then failure
      pure (ForInStep.yield (acc.add ((ext5OfInt e.mult).mul den.inv)))
    else pure (ForInStep.yield acc)) >>= fun acc => some acc) = some (regs DagReg.outPubRat)
  rw [hloop]
  change some acc1 = some (regs DagReg.outPubRat)
  apply congrArg some
  apply toModel_injective
  rw [hacc1, ext5_toModel_zero, zero_add, ← hSum]

private theorem pubEntriesRefines_constEntries (regs : Nat → GoldilocksExt5) :
    ∀ {es : List SignedPubEntry} {expected : List (Goldilocks × SPoly)},
      constEntriesExpectedTerms es = some expected →
      PubEntriesRefines regs es expected
  | [], expected, h => by
    cases h
    exact .nil
  | e :: es, expected, h => by
    unfold constEntriesExpectedTerms at h
    cases hr : constEntriesExpectedTerms es with
    | none => simp [hr] at h
    | some rest =>
      simp only [hr] at h
      split_ifs at h with hz
      · cases h
        exact .skipZero (beq_iff_eq.mp hz) (pubEntriesRefines_constEntries regs hr)
      · cases hv : constValsToSPoly e.vals with
        | none => simp [hv] at h
        | some ps =>
          simp only [hv, Option.some.injEq] at h
          subst h
          have hm : e.mult ≠ 0 := fun h0 => hz (beq_iff_eq.mpr h0)
          exact .cons hm (toModel_ext5OfInt e.mult)
            (pubDenSPoly_eval regs e.tag (constValsToSPoly_eval hv _)).symm
            (pubEntriesRefines_constEntries regs hr)

private theorem digest64U32Limb_lo (d : Digest64) (k : Nat) (hk : k < 4) :
    GoldilocksExt5.embed (digest64U32Limb d (4 * k + 0)) =
      ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k]!).toNat % 2 ^ 32) := by
  unfold digest64U32Limb digest64Words
  set ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  have hdiv : (4 * k + 0) / 2 = 2 * k := by omega
  have hmod : (4 * k + 0) % 2 = 0 := by omega
  have hlt : 2 * k < ws.size := by simp [ws]; omega
  simp only [hdiv, hmod, beq_self_eq_true, ↓reduceIte, Array.getD, hlt, dite_true]
  rw [getElem!_pos ws (2 * k) hlt]
  rfl

private theorem digest64U32Limb_hi (d : Digest64) (k : Nat) (hk : k < 4) :
    GoldilocksExt5.embed (digest64U32Limb d (4 * k + 1)) =
      ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k]!).toNat / 2 ^ 32) := by
  unfold digest64U32Limb digest64Words
  set ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  have hdiv : (4 * k + 1) / 2 = 2 * k := by omega
  have hmod : (4 * k + 1) % 2 = 1 := by omega
  have hlt : 2 * k < ws.size := by simp [ws]; omega
  simp only [hdiv, hmod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Array.getD, hlt, dite_true]
  rw [getElem!_pos ws (2 * k) hlt]
  rfl

private theorem digest64U32Limb_lo1 (d : Digest64) (k : Nat) (hk : k < 4) :
    GoldilocksExt5.embed (digest64U32Limb d (4 * k + 2)) =
      ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k + 1]!).toNat % 2 ^ 32) := by
  unfold digest64U32Limb digest64Words
  set ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  have hmod : (4 * k + 2) % 2 = 0 := by omega
  have hlt : 2 * k + 1 < ws.size := by simp [ws]; omega
  simp only [hdiv, hmod, beq_self_eq_true, ↓reduceIte, Array.getD, hlt, dite_true]
  rw [getElem!_pos ws (2 * k + 1) hlt]
  rfl

private theorem digest64U32Limb_hi1 (d : Digest64) (k : Nat) (hk : k < 4) :
    GoldilocksExt5.embed (digest64U32Limb d (4 * k + 3)) =
      ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k + 1]!).toNat / 2 ^ 32) := by
  unfold digest64U32Limb digest64Words
  set ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  have hdiv : (4 * k + 3) / 2 = 2 * k + 1 := by omega
  have hmod : (4 * k + 3) % 2 = 1 := by omega
  have hlt : 2 * k + 1 < ws.size := by simp [ws]; omega
  simp only [hdiv, hmod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Array.getD, hlt, dite_true]
  rw [getElem!_pos ws (2 * k + 1) hlt]
  rfl

private theorem digestChunk_den_eq {regs : Nat → GoldilocksExt5} {slotBase regBase : Nat}
    {d : Digest64} (hDig : DagHasDigestLimbs regs regBase d) (k : Nat) (hk : k < 4) :
    let ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
    let a := ws[2 * k]!
    let b := ws[2 * k + 1]!
    let vals : List GoldilocksExt5 :=
      [ext5OfNat (slotBase + k),
       ext5OfNat (a.toNat % 2 ^ 32), ext5OfNat (a.toNat / 2 ^ 32),
       ext5OfNat (b.toNat % 2 ^ 32), ext5OfNat (b.toNat / 2 ^ 32)]
    ((regs DagReg.alphaLu).sub (busFingerprint (regs DagReg.betaBus) tagPubIo vals)).toModel =
      (digestChunkExpectedTerm slotBase regBase k).2.eval (fun r => (regs r).toModel) := by
  dsimp only [digestChunkExpectedTerm]
  symm
  refine pubDenSPoly_eval regs tagPubIo ?_
  have h0 : (SPoly.const (Goldilocks.ofNat (slotBase + k))).eval (fun r => (regs r).toModel) =
      (ext5OfNat (slotBase + k)).toModel := by
    rw [SPoly.eval_const_ofNat, toModel_ext5OfNat]
  have h1 : (SPoly.var (regBase + (4 * k + 0))).eval (fun r => (regs r).toModel) =
      (ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k]!).toNat % 2 ^ 32)).toModel := by
    rw [SPoly.eval_var, hDig (4 * k + 0) (by omega), digest64U32Limb_lo d k hk]
  have h2 : (SPoly.var (regBase + (4 * k + 1))).eval (fun r => (regs r).toModel) =
      (ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k]!).toNat / 2 ^ 32)).toModel := by
    rw [SPoly.eval_var, hDig (4 * k + 1) (by omega), digest64U32Limb_hi d k hk]
  have h3 : (SPoly.var (regBase + (4 * k + 2))).eval (fun r => (regs r).toModel) =
      (ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k + 1]!).toNat % 2 ^ 32)).toModel := by
    rw [SPoly.eval_var, hDig (4 * k + 2) (by omega), digest64U32Limb_lo1 d k hk]
  have h4 : (SPoly.var (regBase + (4 * k + 3))).eval (fun r => (regs r).toModel) =
      (ext5OfNat (((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[2 * k + 1]!).toNat / 2 ^ 32)).toModel := by
    rw [SPoly.eval_var, hDig (4 * k + 3) (by omega), digest64U32Limb_hi1 d k hk]
  exact .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))))

private theorem digest64SignedPubEntries_toList (slotBase : Nat) (d : Digest64) :
    let ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
    let mk (k : Nat) : SignedPubEntry :=
      let a := ws[2 * k]!
      let b := ws[2 * k + 1]!
      { mult := 1, tag := tagPubIo,
        vals := [ext5OfNat (slotBase + k),
          ext5OfNat (a.toNat % 2 ^ 32), ext5OfNat (a.toNat / 2 ^ 32),
          ext5OfNat (b.toNat % 2 ^ 32), ext5OfNat (b.toNat / 2 ^ 32)] }
    (digest64SignedPubEntries slotBase d).toList = [mk 0, mk 1, mk 2, mk 3] := by
  unfold digest64SignedPubEntries digest64PubIoTuples
  simp [Array.toList_ofFn, List.ofFn_succ]

private theorem ext5OfInt_one_toModel :
    (ext5OfInt 1).toModel = Fp5Model.embedHom Goldilocks.one.toZMod := by
  rw [toModel_ext5OfInt]
  rfl

private theorem pubEntriesRefines_digest {regs : Nat → GoldilocksExt5}
    {slotBase regBase : Nat} {d : Digest64}
    (hDig : DagHasDigestLimbs regs regBase d) :
    PubEntriesRefines regs (digest64SignedPubEntries slotBase d).toList
      (digestExpectedTerms slotBase regBase) := by
  rw [digest64SignedPubEntries_toList]
  unfold digestExpectedTerms
  have h1ne0 : (1 : Int) ≠ 0 := by decide
  exact .cons h1ne0 ext5OfInt_one_toModel (digestChunk_den_eq hDig 0 (by omega))
    (.cons h1ne0 ext5OfInt_one_toModel (digestChunk_den_eq hDig 1 (by omega))
      (.cons h1ne0 ext5OfInt_one_toModel (digestChunk_den_eq hDig 2 (by omega))
        (.cons h1ne0 ext5OfInt_one_toModel (digestChunk_den_eq hDig 3 (by omega)) .nil)))

/-- Core extraction lemma for `checkPubRatIdx`: extracts `constTerms`, non-vanishing of every
expected denominator polynomial, and exact equality between `(regs DagReg.outPubRat).toModel`
and `polyTermsSum`. -/
private theorem checkPubRatIdx_core_sound {idx : DagIndex} {hasHop3Vk : Bool}
    {constEntries : Array SignedPubEntry} {regs : Nat → GoldilocksExt5}
    (hCheck : checkPubRatIdx idx hasHop3Vk constEntries = true)
    (hSat : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ constTerms,
      constEntriesExpectedTerms constEntries.toList = some constTerms ∧
      (∀ x ∈ pubRatExpectedTerms hasHop3Vk constTerms,
        x.2.eval (fun r => (regs r).toModel) ≠ 0) ∧
      (regs DagReg.outPubRat).toModel =
        polyTermsSum (fun r => (regs r).toModel) (pubRatExpectedTerms hasHop3Vk constTerms) := by
  unfold checkPubRatIdx at hCheck
  cases hconst : constEntriesExpectedTerms constEntries.toList with
  | none => simp [hconst] at hCheck
  | some constTerms =>
    simp only [hconst] at hCheck
    set expected := pubRatExpectedTerms hasHop3Vk constTerms
    set peeled := peelLinearChain idx (fun r => (idx.inv r).isSome)
      (expected.length + 32) DagReg.outPubRat
    cases hinv : extractInvTerms idx peeled with
    | none => simp [hinv] at hCheck
    | some invPairs =>
      simp only [hinv] at hCheck
      cases heval : evalDagSPolyMany idx (pubRatAtoms hasHop3Vk) 128 (invPairs.map Prod.snd) with
      | none => simp [heval] at hCheck
      | some denPolys =>
        simp only [heval] at hCheck
        have hpeel : (regs DagReg.outPubRat).toModel = linTermsSum regs peeled :=
          peelLinearChain_sound hSat (expected.length + 32) DagReg.outPubRat
        obtain ⟨hnzInv, hsumInv⟩ := extractInvTerms_sound hSat hinv
        have hatoms : ∀ reg v, pubRatAtoms hasHop3Vk reg = some v →
            (regs v).toModel = (regs reg).toModel :=
          fun _ _ hv => by rw [pubRatAtoms_eq hv]
        obtain ⟨hlen, hall⟩ := evalDagSPolyMany_sound heval hSat hatoms
        have hlen' : denPolys.length = invPairs.length := by simpa using hlen
        have hall' : ∀ (i : Nat) (hr : i < invPairs.length) (hp : i < denPolys.length),
            (regs invPairs[i].2).toModel = denPolys[i].eval (fun r => (regs r).toModel) := by
          intro i hr hp
          have hi := hall i (by simpa using hr) hp
          simpa using hi
        obtain ⟨hnzAct, hsumAct⟩ := invPairs_zip_sound invPairs denPolys hlen' hnzInv hall'
        obtain ⟨hnzExp, hsumExp⟩ :=
          matchTermMultiset_sound (fun r => (regs r).toModel) hCheck hnzAct
        exact ⟨constTerms, rfl, hnzExp, by rw [hpeel, hsumInv, hsumAct, ← hsumExp]⟩

/-- Soundness of `checkPubRatIdx` for Direct `Hop 4` / `Hop 4a` (verifying `Hop 3` `CoreChipAir`). -/
theorem checkPubRatIdx_direct_sound
    {idx : DagIndex} {hop3Cfg : CoreProgramConfig}
    {innerVk claim : Digest64} {regs : Nat → GoldilocksExt5}
    (hCheck : checkPubRatIdx idx false (microVmBoundaryEntries hop3Cfg) = true)
    (hSat : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hInner : DagHasDigestLimbs regs DagReg.pubInnerVk innerVk)
    (hClaim : DagHasDigestLimbs regs DagReg.pubClaimDig claim) :
    computeSignedPubRat (regs DagReg.alphaLu) (regs DagReg.betaBus)
      (hop3SignedPubEntries hop3Cfg innerVk claim) =
      some (regs DagReg.outPubRat) := by
  obtain ⟨constTerms, hconst, hnzExp, hsumExp⟩ := checkPubRatIdx_core_sound hCheck hSat
  have hRef : PubEntriesRefines regs (hop3SignedPubEntries hop3Cfg innerVk claim).toList
      (pubRatExpectedTerms false constTerms) := by
    unfold hop3SignedPubEntries pubRatExpectedTerms
    simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_append]
    exact ((pubEntriesRefines_digest hInner).append (pubEntriesRefines_digest hClaim)).append
      (pubEntriesRefines_constEntries regs hconst)
  exact computeSignedPubRat_of_refines hRef hnzExp hsumExp

/-- Soundness of `checkPubRat` for Direct `Hop 4` / `Hop 4a` (verifying `Hop 3` `CoreChipAir`). -/
theorem checkPubRat_direct_sound
    {dag : Array DagEntry} {hop3Cfg : CoreProgramConfig}
    {innerVk claim : Digest64} {regs : Nat → GoldilocksExt5}
    (hCheck : checkPubRat dag false (microVmBoundaryEntries hop3Cfg) = true)
    (hSat : WhirVerSchedule.DagSatisfied dag regs)
    (hInner : DagHasDigestLimbs regs DagReg.pubInnerVk innerVk)
    (hClaim : DagHasDigestLimbs regs DagReg.pubClaimDig claim) :
    computeSignedPubRat (regs DagReg.alphaLu) (regs DagReg.betaBus)
      (hop3SignedPubEntries hop3Cfg innerVk claim) =
      some (regs DagReg.outPubRat) :=
  checkPubRatIdx_direct_sound hCheck hSat hInner hClaim

/-- Soundness of `checkPubRatIdx` for Bridged `Hop 4b` (verifying `Hop 4a` `WhirVerAir`). -/
theorem checkPubRatIdx_bridged_sound
    {idx : DagIndex} {cfg4a : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {regs : Nat → GoldilocksExt5}
    (hCheck : checkPubRatIdx idx true (whirVerBoundaryEntries cfg4a) = true)
    (hSat : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hInner : DagHasDigestLimbs regs DagReg.pubInnerVk innerVk)
    (hClaim : DagHasDigestLimbs regs DagReg.pubClaimDig claim)
    (hHop3 : DagHasDigestLimbs regs DagReg.pubHop3Vk hop3Vk) :
    computeSignedPubRat (regs DagReg.alphaLu) (regs DagReg.betaBus)
      (hop4WhirVerSignedPubEntries cfg4a innerVk claim hop3Vk) =
      some (regs DagReg.outPubRat) := by
  obtain ⟨constTerms, hconst, hnzExp, hsumExp⟩ := checkPubRatIdx_core_sound hCheck hSat
  have hRef : PubEntriesRefines regs (hop4WhirVerSignedPubEntries cfg4a innerVk claim hop3Vk).toList
      (pubRatExpectedTerms true constTerms) := by
    unfold hop4WhirVerSignedPubEntries hop4WhirVerSignedPubEntriesOpt pubRatExpectedTerms
    simp only [↓reduceIte, Array.append_empty, Array.toList_append]
    exact (((pubEntriesRefines_digest hInner).append (pubEntriesRefines_digest hClaim)).append
      (pubEntriesRefines_digest hHop3)).append (pubEntriesRefines_constEntries regs hconst)
  exact computeSignedPubRat_of_refines hRef hnzExp hsumExp

/-- Soundness of `checkPubRat` for Bridged `Hop 4b` (verifying `Hop 4a` `WhirVerAir`). -/
theorem checkPubRat_bridged_sound
    {dag : Array DagEntry} {cfg4a : WhirVerConfig}
    {innerVk claim hop3Vk : Digest64} {regs : Nat → GoldilocksExt5}
    (hCheck : checkPubRat dag true (whirVerBoundaryEntries cfg4a) = true)
    (hSat : WhirVerSchedule.DagSatisfied dag regs)
    (hInner : DagHasDigestLimbs regs DagReg.pubInnerVk innerVk)
    (hClaim : DagHasDigestLimbs regs DagReg.pubClaimDig claim)
    (hHop3 : DagHasDigestLimbs regs DagReg.pubHop3Vk hop3Vk) :
    computeSignedPubRat (regs DagReg.alphaLu) (regs DagReg.betaBus)
      (hop4WhirVerSignedPubEntries cfg4a innerVk claim hop3Vk) =
      some (regs DagReg.outPubRat) :=
  checkPubRatIdx_bridged_sound hCheck hSat hInner hClaim hHop3

/-! ## 6. Axiom Fence Checks -/

section SanityTests

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkPubRatIdx_direct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPubRatIdx_direct_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkPubRat_direct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPubRat_direct_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkPubRatIdx_bridged_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPubRatIdx_bridged_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkPubRat_bridged_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPubRat_bridged_sound

end SanityTests

end Cryptix.CertiWHIR.Exec.DagCheck
