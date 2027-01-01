import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.DagSpec

/-!
# Certified DAG Static-Checking Core (`DagIndex`, `SPoly`, Memoized Evaluator, Peelers)

Reusable, zero-`sorry`, zero-custom-axiom foundation for statically verifying compiled
`WhirVerDag` tables (`Array DagEntry`) against `WhirVerSchedule.DagSatisfied`:

1. **`DagIndex`**: O(1) array-backed register owner lookup supporting `.const`, FMA (`td ≠ 0xFFFF`),
   inversion (`td = 0xFFFF`), and `1 * src + 0` copy gates, with exact `GoldilocksExt5` and
   `Fp5Model` soundness lemmas.
2. **`SPoly` & `FieldOps SPoly`**: canonical sparse multivariate polynomial engine over
   `Goldilocks` coefficients using a translation-invariant pure-lex monomial order, equipped with
   `FieldOps SPoly` (compatible with `coreChipV2Residuals` and `whirVerAirResiduals`) and full
   ring-homomorphism theorems into `Fp5Model`.
3. **Memoized Bounded-Horizon DAG Evaluator (`evalDagSPoly`, `evalDagSPolyMany`,
   `checkDagSPolyEqList`)**: pure array-memoized evaluator with custom atom cut-points
   `atoms : Nat → Option Nat`, plus zero-allocation `evalDagSPolySmall` for tiny sub-expressions.
4. **Reusable `eqEval` Checkers (`checkEqBit`, `checkEqEval`, `checkEqEvalRev`, `checkEqEvalAny`)**:
   handles both operand orders `(ta, tb)` and copy gates, proving exact equality with
   `Cryptix.CertiWHIR.eqEval`.
5. **Reusable Linear-Chain & Power-Chain Peelers (`peelMul`, `checkMulPair`, `peelFmaAdd`,
   `peelAddPair`, `peelLinearChain`, `checkPow`, `checkPowChain`, `peelPowerSum`)**:
   handles `DagArena` operand swaps, P0-2 copy buffers, fused vs. unfused FMA additions (including
   step-1 left-operand fusion), and `foldResiduals` bridges.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.DagCheck

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 0. Small Arithmetic Helpers -/

private theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases h : n = 0
  · subst h; decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

private theorem mod_two_mul_pow (n bits : Nat) :
    n % 2 ^ (bits + 1) = 2 * ((n / 2) % 2 ^ bits) + n % 2 := by
  have h1 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have h2 : n / 2 = 2 ^ bits * ((n / 2) / 2 ^ bits) + (n / 2) % 2 ^ bits :=
    (Nat.div_add_mod (n / 2) (2 ^ bits)).symm
  have hlt : 2 * ((n / 2) % 2 ^ bits) + n % 2 < 2 ^ (bits + 1) := by
    have hr : (n / 2) % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
    have hm : n % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [pow_succ']
    omega
  have heq : n = 2 ^ (bits + 1) * ((n / 2) / 2 ^ bits) + (2 * ((n / 2) % 2 ^ bits) + n % 2) := by
    rw [pow_succ', mul_assoc]
    omega
  conv_lhs => rw [heq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem toModel_embed_eq_embedHom (c : Goldilocks) :
    (GoldilocksExt5.embed c).toModel = Fp5Model.embedHom c.toZMod := by
  rw [toModel_embed, Fp5Model.embedHom_apply]

theorem toModel_fieldPowBits (x : GoldilocksExt5) :
    ∀ (bits n : Nat), (fieldPowBits x bits n).toModel = x.toModel ^ (n % 2 ^ bits)
  | 0, n => by
    simp only [fieldPowBits, pow_zero, Nat.mod_one, pow_zero]
    exact ext5_toModel_one
  | bits + 1, n => by
    unfold fieldPowBits
    dsimp only
    have ih := toModel_fieldPowBits x bits (n / 2)
    have hdiv := mod_two_mul_pow n bits
    split_ifs with heven
    · change ((fieldPowBits x bits (n / 2)).mul (fieldPowBits x bits (n / 2))).toModel = _
      rw [ext5_toModel_mul, ih, hdiv, heven, Nat.add_zero, two_mul, pow_add]
    · change (((fieldPowBits x bits (n / 2)).mul (fieldPowBits x bits (n / 2))).mul x).toModel = _
      have hodd : n % 2 = 1 := by omega
      rw [ext5_toModel_mul, ext5_toModel_mul, ih, hdiv, hodd, two_mul, pow_add, pow_add, pow_one]

theorem toModel_powExt5 (x : GoldilocksExt5) (n : Nat) :
    (powExt5 x n).toModel = x.toModel ^ n := by
  unfold powExt5 fieldPow
  rw [toModel_fieldPowBits, Nat.mod_eq_of_lt (lt_two_pow_log2_succ n)]

/-! ## 1. O(1) Register Owner Index (`DagIndex`) -/

/-- Structural O(1) register owner index over a `WhirVerDag` (`Array DagEntry`).
`owners[r]` proposes the index in `dag` that defines register `r`; every lookup verifies
the destination register against `dag` itself, so soundness holds for arbitrary `owners`. -/
structure DagIndex where
  dag    : Array DagEntry
  owners : Array (Option Nat)

namespace DagIndex

private def buildOwnersGo (dag : Array DagEntry) :
    Nat → Nat → Array (Option Nat) → Array (Option Nat)
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let arr' := match dag[i]? with
      | none => arr
      | some (.const r _) => arr.setIfInBounds r (some i)
      | some (.ops g0 g1) => (arr.setIfInBounds g0.to_ (some i)).setIfInBounds g1.to_ (some i)
    buildOwnersGo dag rem (i + 1) arr'

/-- Build a `DagIndex` in O(dag.size) using a flat array indexed by register number (`< 65536`). -/
def build (dag : Array DagEntry) : DagIndex :=
  let maxReg := dag.foldl (fun m e =>
    match e with
    | .const r _ => if r < 65536 then max m r else m
    | .ops g0 g1 =>
      let m1 := if g0.to_ < 65536 then max m g0.to_ else m
      if g1.to_ < 65536 then max m1 g1.to_ else m1) 0
  let owners := buildOwnersGo dag dag.size 0 (Array.replicate (maxReg + 1) none)
  ⟨dag, owners⟩

@[simp] theorem build_dag (dag : Array DagEntry) : (build dag).dag = dag := rfl

/-- O(1) lookup of the `DagEntry` proposed to own register `r`. -/
@[inline] def entry (idx : DagIndex) (r : Nat) : Option DagEntry :=
  match idx.owners[r]? with
  | some (some i) => idx.dag[i]?
  | _ => none

/-- If `r` is defined by a `.const r v` entry in `idx`, return `some v`. -/
@[inline] def constVal (idx : DagIndex) (r : Nat) : Option Goldilocks :=
  match idx.entry r with
  | some (.const r' v) => if r' == r then some v else none
  | _ => none

/-- True iff `r` is defined by a `.const r v` entry with value `v`. -/
@[inline] def literal (idx : DagIndex) (r : Nat) (v : Goldilocks) : Bool :=
  match idx.constVal r with
  | some v' => v' == v
  | none => false

/-- If `r` is defined by an FMA gate (`td ≠ dagInvSentinel`), return that gate. -/
@[inline] def fma (idx : DagIndex) (r : Nat) : Option DagGate :=
  match idx.entry r with
  | some (.ops g0 g1) =>
    if g0.to_ == r && g0.td != dagInvSentinel then some g0
    else if g1.to_ == r && g1.td != dagInvSentinel then some g1
    else none
  | _ => none

/-- If `r` is defined by an inversion gate (`td = dagInvSentinel`), return `some g.ta`. -/
@[inline] def inv (idx : DagIndex) (r : Nat) : Option Nat :=
  match idx.entry r with
  | some (.ops g0 g1) =>
    if g0.to_ == r && g0.td == dagInvSentinel then some g0.ta
    else if g1.to_ == r && g1.td == dagInvSentinel then some g1.ta
    else none
  | _ => none

/-- If `r` is defined by a copy gate `1 * src + 0` (or `src * 1 + 0`), return `some src`. -/
@[inline] def copySource (idx : DagIndex) (r : Nat) : Option Nat :=
  match idx.fma r with
  | some g =>
    if idx.literal g.td Goldilocks.zero then
      if idx.literal g.ta Goldilocks.one then some g.tb
      else if idx.literal g.tb Goldilocks.one then some g.ta
      else none
    else none
  | none => none

/-- True iff register `r` directly is `src` or is a `1 * src + 0` copy of `src`. -/
@[inline] def reads (idx : DagIndex) (r src : Nat) : Bool :=
  (r == src) || (idx.copySource r == some src)

/-- Strip one optional `1 * src + 0` copy gate from register `r`. -/
@[inline] def unboxCopy (idx : DagIndex) (r : Nat) : Nat :=
  match idx.copySource r with
  | some src => src
  | none => r

/-- Constant value of `r`, allowing one optional `1 * src + 0` copy gate. -/
@[inline] def constValThroughCopy (idx : DagIndex) (r : Nat) : Option Goldilocks :=
  match idx.constVal r with
  | some v => some v
  | none =>
    match idx.copySource r with
    | some src => idx.constVal src
    | none => none

/-- True iff `r` (or its copy source) is the literal constant `v`. -/
@[inline] def literalThroughCopy (idx : DagIndex) (r : Nat) (v : Goldilocks) : Bool :=
  match idx.constValThroughCopy r with
  | some v' => v' == v
  | none => false

section Soundness

variable {idx : DagIndex} {regs : Nat → GoldilocksExt5}

theorem entry_sound {r : Nat} {e : DagEntry}
    (h : idx.entry r = some e) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    WhirVerSchedule.DagEntrySat e regs := by
  unfold entry at h
  cases ho : idx.owners[r]? with
  | none => simp [ho] at h
  | some oi =>
    cases oi with
    | none => simp [ho] at h
    | some i =>
      simp only [ho] at h
      obtain ⟨hi, heq⟩ := Array.getElem?_eq_some_iff.mp h
      rw [← heq]
      exact hs i hi

theorem constVal_sound {r : Nat} {v : Goldilocks}
    (h : idx.constVal r = some v) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = GoldilocksExt5.embed v := by
  unfold constVal at h
  cases he : idx.entry r with
  | none => simp [he] at h
  | some e =>
    cases e with
    | ops g0 g1 => simp [he] at h
    | const r' v' =>
      simp only [he] at h
      split at h
      · rename_i hbeq
        have hr : r' = r := beq_iff_eq.mp hbeq
        cases h
        have hsat := entry_sound he hs
        simpa [WhirVerSchedule.DagEntrySat, hr] using hsat
      · cases h

theorem constVal_toModel {r : Nat} {v : Goldilocks}
    (h : idx.constVal r = some v) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = Fp5Model.embedHom v.toZMod := by
  rw [constVal_sound h hs, toModel_embed_eq_embedHom]

theorem literal_sound {r : Nat} {v : Goldilocks}
    (h : idx.literal r v = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = GoldilocksExt5.embed v := by
  unfold literal at h
  cases hc : idx.constVal r with
  | none => simp [hc] at h
  | some v' =>
    simp only [hc] at h
    have hv : v' = v := by
      have hz := (Goldilocks.beq_iff_toZMod v' v).mp h
      exact toZMod_injective hz
    subst hv
    exact constVal_sound hc hs

theorem literal_toModel {r : Nat} {v : Goldilocks}
    (h : idx.literal r v = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = Fp5Model.embedHom v.toZMod := by
  rw [literal_sound h hs, toModel_embed_eq_embedHom]

theorem fma_sound {r : Nat} {g : DagGate}
    (h : idx.fma r = some g) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = ((regs g.ta).mul (regs g.tb)).add (regs g.td) := by
  unfold fma at h
  cases he : idx.entry r with
  | none => simp [he] at h
  | some e =>
    cases e with
    | const _ _ => simp [he] at h
    | ops g0 g1 =>
      simp only [he] at h
      have ⟨h0, h1⟩ := entry_sound he hs
      split at h
      · rename_i hc0
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc0
        have htd : (g.td == dagInvSentinel) = false := beq_false_of_ne hc0.2
        unfold WhirVerSchedule.DagGateSat at h0
        simp only [htd, Bool.false_eq_true, ↓reduceIte, hc0.1] at h0
        exact h0
      · split at h
        · rename_i hc1
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc1
          have htd : (g.td == dagInvSentinel) = false := beq_false_of_ne hc1.2
          unfold WhirVerSchedule.DagGateSat at h1
          simp only [htd, Bool.false_eq_true, ↓reduceIte, hc1.1] at h1
          exact h1
        · cases h

theorem fma_toModel {r : Nat} {g : DagGate}
    (h : idx.fma r = some g) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = (regs g.ta).toModel * (regs g.tb).toModel + (regs g.td).toModel := by
  rw [fma_sound h hs, ext5_toModel_add, ext5_toModel_mul]

theorem inv_mul_eq_one {r a : Nat}
    (h : idx.inv r = some a) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs a).mul (regs r) = GoldilocksExt5.one := by
  unfold inv at h
  cases he : idx.entry r with
  | none => simp [he] at h
  | some e =>
    cases e with
    | const _ _ => simp [he] at h
    | ops g0 g1 =>
      simp only [he] at h
      have ⟨h0, h1⟩ := entry_sound he hs
      split at h
      · rename_i hc0
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc0
        unfold WhirVerSchedule.DagGateSat at h0
        simp only [beq_iff_eq.mpr hc0.2, ↓reduceIte, hc0.1] at h0
        exact h0
      · split at h
        · rename_i hc1
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc1
          unfold WhirVerSchedule.DagGateSat at h1
          simp only [beq_iff_eq.mpr hc1.2, ↓reduceIte, hc1.1] at h1
          exact h1
        · cases h

theorem inv_toModel {r a : Nat}
    (h : idx.inv r = some a) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs a).toModel ≠ 0 ∧ (regs r).toModel = (regs a).toModel⁻¹ := by
  have hm := congrArg GoldilocksExt5.toModel (inv_mul_eq_one h hs)
  rw [ext5_toModel_mul, ext5_toModel_one] at hm
  refine ⟨?_, eq_inv_of_mul_eq_one_right hm⟩
  intro hz
  rw [hz, zero_mul] at hm
  exact zero_ne_one hm

theorem inv_sound {r a : Nat}
    (h : idx.inv r = some a) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs a ≠ 0 ∧ regs r = (regs a).inv := by
  obtain ⟨hne, hinv⟩ := inv_toModel h hs
  refine ⟨?_, ?_⟩
  · intro hz
    apply hne
    rw [hz]
    exact ext5_toModel_zero
  · apply toModel_injective
    rw [hinv]
    exact (GoldilocksExt5.toModel_inv (regs a)).symm

theorem copySource_sound {r src : Nat}
    (h : idx.copySource r = some src) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = regs src := by
  unfold copySource at h
  cases hf : idx.fma r with
  | none => simp [hf] at h
  | some g =>
    simp only [hf] at h
    split at h
    · rename_i htd
      split at h
      · rename_i hta
        cases h
        apply toModel_injective
        rw [fma_toModel hf hs, literal_toModel hta hs, literal_toModel htd hs,
          gl_toZMod_one, gl_toZMod_zero, map_one, map_zero, one_mul, add_zero]
      · split at h
        · rename_i htb
          cases h
          apply toModel_injective
          rw [fma_toModel hf hs, literal_toModel htb hs, literal_toModel htd hs,
            gl_toZMod_one, gl_toZMod_zero, map_one, map_zero, mul_one, add_zero]
        · cases h
    · cases h

theorem copySource_toModel {r src : Nat}
    (h : idx.copySource r = some src) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = (regs src).toModel :=
  congrArg GoldilocksExt5.toModel (copySource_sound h hs)

theorem reads_sound {r src : Nat}
    (h : idx.reads r src = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = regs src := by
  unfold reads at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hc
  · rfl
  · exact copySource_sound hc hs

theorem reads_toModel {r src : Nat}
    (h : idx.reads r src = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = (regs src).toModel :=
  congrArg GoldilocksExt5.toModel (reads_sound h hs)

theorem unboxCopy_sound (r : Nat) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs (idx.unboxCopy r) = regs r := by
  unfold unboxCopy
  cases hc : idx.copySource r with
  | none => rfl
  | some src => exact (copySource_sound hc hs).symm

theorem unboxCopy_toModel (r : Nat) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs (idx.unboxCopy r)).toModel = (regs r).toModel :=
  congrArg GoldilocksExt5.toModel (unboxCopy_sound r hs)

theorem constValThroughCopy_sound {r : Nat} {v : Goldilocks}
    (h : idx.constValThroughCopy r = some v) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = GoldilocksExt5.embed v := by
  unfold constValThroughCopy at h
  cases hc : idx.constVal r with
  | some v' =>
    simp only [hc, Option.some.injEq] at h
    subst h
    exact constVal_sound hc hs
  | none =>
    simp only [hc] at h
    cases hcp : idx.copySource r with
    | none => simp [hcp] at h
    | some src =>
      simp only [hcp] at h
      exact (copySource_sound hcp hs).trans (constVal_sound h hs)

theorem constValThroughCopy_toModel {r : Nat} {v : Goldilocks}
    (h : idx.constValThroughCopy r = some v) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = Fp5Model.embedHom v.toZMod := by
  rw [constValThroughCopy_sound h hs, toModel_embed_eq_embedHom]

theorem literalThroughCopy_sound {r : Nat} {v : Goldilocks}
    (h : idx.literalThroughCopy r v = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = GoldilocksExt5.embed v := by
  unfold literalThroughCopy at h
  cases hc : idx.constValThroughCopy r with
  | none => simp [hc] at h
  | some v' =>
    simp only [hc] at h
    have hv : v' = v := toZMod_injective ((Goldilocks.beq_iff_toZMod v' v).mp h)
    subst hv
    exact constValThroughCopy_sound hc hs

theorem literalThroughCopy_toModel {r : Nat} {v : Goldilocks}
    (h : idx.literalThroughCopy r v = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = Fp5Model.embedHom v.toZMod := by
  rw [literalThroughCopy_sound h hs, toModel_embed_eq_embedHom]

end Soundness
end DagIndex

/-! ## 2. Canonical Sparse Multivariate Polynomial Engine (`SPoly` & `FieldOps SPoly`) -/

/-- Canonical monomial represented as a strictly ascending `(varId, exp)` list with `exp > 0`. -/
abbrev Monom := List (Nat × Nat)

/-- Canonical sparse multivariate polynomial over `Goldilocks` coefficients, sorted strictly
ascending by `Monom.cmp` with nonzero coefficients. -/
abbrev SPoly := List (Monom × Goldilocks)

namespace Monom

/-- Translation-invariant pure-lex monomial order on ascending-sorted sparse exponent lists
(`x_0 > x_1 > x_2 > ...`; `1 = []` is smallest, and `v1 < v2` means `m1` has positive exponent
at `v1` while `m2` has exponent `0`, so `m1 > m2`). Preserved strictly by `Monom.mul`. -/
def cmp : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (v1, e1) :: t1, (v2, e2) :: t2 =>
    if v1 < v2 then .gt
    else if v2 < v1 then .lt
    else if e1 < e2 then .lt
    else if e2 < e1 then .gt
    else cmp t1 t2

theorem eq_of_cmp_eq : ∀ {m1 m2 : Monom}, cmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (v1, e1) :: t1, (v2, e2) :: t2, h => by
    by_cases hv1 : v1 < v2
    · simp [cmp, hv1] at h
    · by_cases hv2 : v2 < v1
      · simp [cmp, hv1, hv2] at h
      · by_cases he1 : e1 < e2
        · simp [cmp, hv1, hv2, he1] at h
        · by_cases he2 : e2 < e1
          · simp [cmp, hv1, hv2, he1, he2] at h
          · simp only [cmp, hv1, hv2, he1, he2, ↓reduceIte] at h
            have hv : v1 = v2 := by omega
            have he : e1 = e2 := by omega
            have ht : t1 = t2 := eq_of_cmp_eq h
            subst hv; subst he; subst ht; rfl

/-- Multiply two monomials by merging `(varId, exp)` pairs and summing matching exponents. -/
def mul : Monom → Monom → Monom
  | [], m2 => m2
  | m1, [] => m1
  | (v1, e1) :: t1, (v2, e2) :: t2 =>
    if v1 < v2 then (v1, e1) :: mul t1 ((v2, e2) :: t2)
    else if v2 < v1 then (v2, e2) :: mul ((v1, e1) :: t1) t2
    else (v1, e1 + e2) :: mul t1 t2

/-- Evaluate a monomial in `Fp5Model` under environment `env : Nat → Fp5Model`. -/
noncomputable def eval (env : Nat → Fp5Model) : Monom → Fp5Model
  | [] => 1
  | (v, e) :: rest => env v ^ e * eval env rest

@[simp] theorem eval_nil (env : Nat → Fp5Model) : eval env [] = 1 := rfl

@[simp] theorem eval_cons (env : Nat → Fp5Model) (v e : Nat) (rest : Monom) :
    eval env ((v, e) :: rest) = env v ^ e * eval env rest := rfl

theorem eval_mul (env : Nat → Fp5Model) :
    ∀ (m1 m2 : Monom), eval env (mul m1 m2) = eval env m1 * eval env m2
  | [], m2 => by simp [mul]
  | _ :: _, [] => by simp [mul]
  | (v1, e1) :: t1, (v2, e2) :: t2 => by
    unfold mul
    split_ifs with h1 h2
    · simp only [eval_cons, eval_mul env t1 ((v2, e2) :: t2)]; ring
    · simp only [eval_cons, eval_mul env ((v1, e1) :: t1) t2]; ring
    · have hv : v1 = v2 := by omega
      subst hv
      simp only [eval_cons, eval_mul env t1 t2, pow_add]; ring

end Monom

namespace SPoly

/-- Zero polynomial. -/
def zero : SPoly := []

/-- Constant polynomial `c` (empty list if `c = 0`). -/
def const (c : Goldilocks) : SPoly :=
  if c == Goldilocks.zero then [] else [([], c)]

/-- Unit polynomial `1`. -/
def one : SPoly := [([], Goldilocks.one)]

/-- Single variable `X_v`. -/
def var (v : Nat) : SPoly := [([(v, 1)], Goldilocks.one)]

/-- Negation of a sparse polynomial. -/
def neg : SPoly → SPoly
  | [] => []
  | (m, c) :: rest =>
    let nc := c.neg
    if nc == Goldilocks.zero then neg rest
    else (m, nc) :: neg rest

/-- Sum of two sparse polynomials via sorted merge on `Monom.cmp`. -/
def add : SPoly → SPoly → SPoly
  | [], q => q
  | p, [] => p
  | (m1, c1) :: t1, (m2, c2) :: t2 =>
    match Monom.cmp m1 m2 with
    | .lt => (m1, c1) :: add t1 ((m2, c2) :: t2)
    | .gt => (m2, c2) :: add ((m1, c1) :: t1) t2
    | .eq =>
      let c := c1.add c2
      if c == Goldilocks.zero then add t1 t2
      else (m1, c) :: add t1 t2

/-- Difference of two sparse polynomials via single-pass sorted merge on `Monom.cmp`. -/
def sub : SPoly → SPoly → SPoly
  | [], q => neg q
  | p, [] => p
  | (m1, c1) :: t1, (m2, c2) :: t2 =>
    match Monom.cmp m1 m2 with
    | .lt => (m1, c1) :: sub t1 ((m2, c2) :: t2)
    | .gt =>
      let nc2 := c2.neg
      if nc2 == Goldilocks.zero then sub ((m1, c1) :: t1) t2
      else (m2, nc2) :: sub ((m1, c1) :: t1) t2
    | .eq =>
      let c := c1.sub c2
      if c == Goldilocks.zero then sub t1 t2
      else (m1, c) :: sub t1 t2

/-- Multiply every term of a polynomial by a `Goldilocks` scalar `c` (preserves order). -/
def scale (c : Goldilocks) : SPoly → SPoly
  | [] => []
  | (m, c2) :: rest =>
    let prod := c.mul c2
    if prod == Goldilocks.zero then scale c rest
    else (m, prod) :: scale c rest

/-- Multiply every term of a polynomial by a single term `(m1, c1)` (preserves `Monom.cmp` order). -/
def mulTerm (m1 : Monom) (c1 : Goldilocks) : SPoly → SPoly
  | [] => []
  | (m2, c2) :: rest =>
    let prod := c1.mul c2
    if prod == Goldilocks.zero then mulTerm m1 c1 rest
    else (Monom.mul m1 m2, prod) :: mulTerm m1 c1 rest

/-- Product of two sparse polynomials (with O(|q|) / O(|p|) single-term fast paths). -/
def mul : SPoly → SPoly → SPoly
  | [], _ => []
  | _, [] => []
  | [(m1, c1)], q => mulTerm m1 c1 q
  | p, [(m2, c2)] => mulTerm m2 c2 p
  | (m1, c1) :: t1, q => add (mulTerm m1 c1 q) (mul t1 q)

/-- `FieldOps` instance on `SPoly` reusing `List`'s `BEq` (no `BEq` diamond).
Supports `coreChipV2Residuals (EF := SPoly)` and `whirVerAirResiduals (EF := SPoly)` directly. -/
instance : FieldOps SPoly where
  zero := SPoly.zero
  one := SPoly.one
  add := SPoly.add
  sub := SPoly.sub
  mul := SPoly.mul
  neg := SPoly.neg
  inv := fun p =>
    match p with
    | [([], c)] => SPoly.const c.inv
    | _ => SPoly.zero
  toBEq := inferInstance

/-- Evaluate a sparse polynomial in `Fp5Model` under `env : Nat → Fp5Model`. -/
noncomputable def eval (env : Nat → Fp5Model) : SPoly → Fp5Model
  | [] => 0
  | (m, c) :: rest => Fp5Model.embedHom c.toZMod * Monom.eval env m + eval env rest

@[simp] theorem eval_nil (env : Nat → Fp5Model) : eval env [] = 0 := rfl

@[simp] theorem eval_cons (env : Nat → Fp5Model) (m : Monom) (c : Goldilocks) (rest : SPoly) :
    eval env ((m, c) :: rest) = Fp5Model.embedHom c.toZMod * Monom.eval env m + eval env rest := rfl

@[simp] theorem eval_zero (env : Nat → Fp5Model) : eval env SPoly.zero = 0 := rfl

@[simp] theorem eval_zero_inst (env : Nat → Fp5Model) : eval env (0 : SPoly) = 0 := rfl

@[simp] theorem eval_one (env : Nat → Fp5Model) : eval env SPoly.one = 1 := by
  change Fp5Model.embedHom Goldilocks.one.toZMod * 1 + 0 = 1
  rw [gl_toZMod_one, map_one, mul_one, add_zero]

@[simp] theorem eval_one_inst (env : Nat → Fp5Model) : eval env (1 : SPoly) = 1 :=
  eval_one env

@[simp] theorem eval_const (env : Nat → Fp5Model) (c : Goldilocks) :
    eval env (SPoly.const c) = Fp5Model.embedHom c.toZMod := by
  unfold SPoly.const
  split_ifs with h
  · have hz : c.toZMod = 0 := (Goldilocks.beq_iff_toZMod c Goldilocks.zero).mp h
    rw [hz, map_zero, eval_nil]
  · simp

theorem eval_const_ofNat (env : Nat → Fp5Model) (n : Nat) :
    eval env (SPoly.const (Goldilocks.ofNat n)) = (n : Fp5Model) := by
  rw [eval_const, toZMod_ofNat, map_natCast]

theorem eval_const_inv (env : Nat → Fp5Model) (c : Goldilocks) :
    eval env (SPoly.const c.inv) = (Fp5Model.embedHom c.toZMod)⁻¹ := by
  rw [eval_const, gl_toZMod_inv, map_inv₀]

@[simp] theorem eval_var (env : Nat → Fp5Model) (v : Nat) :
    eval env (SPoly.var v) = env v := by
  change Fp5Model.embedHom Goldilocks.one.toZMod * (env v ^ 1 * 1) + 0 = env v
  rw [gl_toZMod_one, map_one, pow_one, mul_one, one_mul, add_zero]

@[simp] theorem eval_neg (env : Nat → Fp5Model) :
    ∀ (p : SPoly), eval env (SPoly.neg p) = -eval env p
  | [] => by simp [SPoly.neg]
  | (m, c) :: rest => by
    unfold SPoly.neg
    dsimp only
    split_ifs with h
    · have hz : c.neg.toZMod = 0 := (Goldilocks.beq_iff_toZMod c.neg Goldilocks.zero).mp h
      rw [gl_toZMod_neg] at hz
      have hc0 : c.toZMod = 0 := neg_eq_zero.mp hz
      rw [eval_neg env rest, eval_cons, hc0, map_zero]; ring
    · simp only [eval_cons, eval_neg env rest, gl_toZMod_neg, map_neg]; ring

@[simp] theorem eval_neg_inst (env : Nat → Fp5Model) (p : SPoly) :
    eval env (-p) = -eval env p := eval_neg env p

@[simp] theorem eval_add (env : Nat → Fp5Model) :
    ∀ (p q : SPoly), eval env (SPoly.add p q) = eval env p + eval env q
  | [], q => by simp [SPoly.add]
  | _ :: _, [] => by simp [SPoly.add]
  | (m1, c1) :: t1, (m2, c2) :: t2 => by
    unfold SPoly.add
    cases hcmp : Monom.cmp m1 m2 with
    | lt =>
      simp only [eval_cons, eval_add env t1 ((m2, c2) :: t2)]; ring
    | gt =>
      simp only [eval_cons, eval_add env ((m1, c1) :: t1) t2]; ring
    | eq =>
      have hm : m1 = m2 := Monom.eq_of_cmp_eq hcmp
      subst hm
      dsimp only
      split_ifs with hz
      · have hc : (c1.add c2).toZMod = 0 := (Goldilocks.beq_iff_toZMod _ _).mp hz
        rw [gl_toZMod_add] at hc
        have hsum : Fp5Model.embedHom c1.toZMod + Fp5Model.embedHom c2.toZMod = 0 := by
          rw [← map_add, hc, map_zero]
        simp only [eval_add env t1 t2, eval_cons]
        linear_combination -Monom.eval env m1 * hsum
      · simp only [eval_cons, eval_add env t1 t2, gl_toZMod_add, map_add]
        ring

@[simp] theorem eval_add_inst (env : Nat → Fp5Model) (p q : SPoly) :
    eval env (p + q) = eval env p + eval env q := eval_add env p q

@[simp] theorem eval_sub (env : Nat → Fp5Model) :
    ∀ (p q : SPoly), eval env (SPoly.sub p q) = eval env p - eval env q
  | [], q => by simp [SPoly.sub]
  | _ :: _, [] => by simp [SPoly.sub]
  | (m1, c1) :: t1, (m2, c2) :: t2 => by
    unfold SPoly.sub
    cases hcmp : Monom.cmp m1 m2 with
    | lt =>
      simp only [eval_cons, eval_sub env t1 ((m2, c2) :: t2)]; ring
    | gt =>
      dsimp only
      split_ifs with hz
      · have hc : c2.neg.toZMod = 0 := (Goldilocks.beq_iff_toZMod _ _).mp hz
        rw [gl_toZMod_neg] at hc
        have hc2 : c2.toZMod = 0 := neg_eq_zero.mp hc
        simp only [eval_sub env ((m1, c1) :: t1) t2, eval_cons, hc2, map_zero]; ring
      · simp only [eval_cons, eval_sub env ((m1, c1) :: t1) t2, gl_toZMod_neg, map_neg]; ring
    | eq =>
      have hm : m1 = m2 := Monom.eq_of_cmp_eq hcmp
      subst hm
      dsimp only
      split_ifs with hz
      · have hc : (c1.sub c2).toZMod = 0 := (Goldilocks.beq_iff_toZMod _ _).mp hz
        rw [gl_toZMod_sub] at hc
        have hdiff : Fp5Model.embedHom c1.toZMod - Fp5Model.embedHom c2.toZMod = 0 := by
          rw [← map_sub, hc, map_zero]
        simp only [eval_sub env t1 t2, eval_cons]
        linear_combination -Monom.eval env m1 * hdiff
      · simp only [eval_cons, eval_sub env t1 t2, gl_toZMod_sub, map_sub]
        ring

@[simp] theorem eval_sub_inst (env : Nat → Fp5Model) (p q : SPoly) :
    eval env (p - q) = eval env p - eval env q := eval_sub env p q

@[simp] theorem eval_scale (env : Nat → Fp5Model) (c : Goldilocks) :
    ∀ (p : SPoly), eval env (SPoly.scale c p) = Fp5Model.embedHom c.toZMod * eval env p
  | [] => by simp [SPoly.scale]
  | (m, c2) :: rest => by
    unfold SPoly.scale
    dsimp only
    split_ifs with hz
    · have hp : (c.mul c2).toZMod = 0 := (Goldilocks.beq_iff_toZMod _ _).mp hz
      rw [gl_toZMod_mul] at hp
      have hprod : Fp5Model.embedHom c.toZMod * Fp5Model.embedHom c2.toZMod = 0 := by
        rw [← map_mul, hp, map_zero]
      simp only [eval_scale env c rest, eval_cons]
      linear_combination -Monom.eval env m * hprod
    · simp only [eval_cons, eval_scale env c rest, gl_toZMod_mul, map_mul]; ring

@[simp] theorem eval_mulTerm (env : Nat → Fp5Model) (m1 : Monom) (c1 : Goldilocks) :
    ∀ (q : SPoly),
      eval env (SPoly.mulTerm m1 c1 q) =
        (Fp5Model.embedHom c1.toZMod * Monom.eval env m1) * eval env q
  | [] => by simp [SPoly.mulTerm]
  | (m2, c2) :: rest => by
    unfold SPoly.mulTerm
    dsimp only
    split_ifs with hz
    · have hp : (c1.mul c2).toZMod = 0 := (Goldilocks.beq_iff_toZMod _ _).mp hz
      rw [gl_toZMod_mul] at hp
      have hprod : Fp5Model.embedHom c1.toZMod * Fp5Model.embedHom c2.toZMod = 0 := by
        rw [← map_mul, hp, map_zero]
      simp only [eval_mulTerm env m1 c1 rest, eval_cons]
      linear_combination -(Monom.eval env m1 * Monom.eval env m2) * hprod
    · simp only [eval_cons, eval_mulTerm env m1 c1 rest, Monom.eval_mul,
        gl_toZMod_mul, map_mul]
      ring

@[simp] theorem eval_mul (env : Nat → Fp5Model) :
    ∀ (p q : SPoly), eval env (SPoly.mul p q) = eval env p * eval env q
  | [], _ => by simp [SPoly.mul]
  | _ :: _, [] => by simp [SPoly.mul]
  | [(m1, c1)], q => by
    cases q with
    | nil => simp [SPoly.mul]
    | cons _ _ =>
      simp only [SPoly.mul, eval_mulTerm, eval_cons, eval_nil, add_zero]
  | (m1, c1) :: (m1', c1') :: t1, [(m2, c2)] => by
    simp only [SPoly.mul, eval_mulTerm, eval_cons, eval_nil, add_zero]; ring
  | (m1, c1) :: (m1', c1') :: t1, (m2, c2) :: (m2', c2') :: t2 => by
    simp only [SPoly.mul, eval_add, eval_mulTerm, eval_mul env ((m1', c1') :: t1) _, eval_cons]
    ring

@[simp] theorem eval_mul_inst (env : Nat → Fp5Model) (p q : SPoly) :
    eval env (p * q) = eval env p * eval env q := eval_mul env p q

theorem eval_fieldOfNatBits (env : Nat → Fp5Model) :
    ∀ (bits n : Nat),
      eval env (fieldOfNatBits (F := SPoly) bits n) = ((n % 2 ^ bits : Nat) : Fp5Model)
  | 0, n => by simp [fieldOfNatBits, Nat.mod_one]
  | bits + 1, n => by
    unfold fieldOfNatBits
    dsimp only
    have ih := eval_fieldOfNatBits env bits (n / 2)
    have hdiv := mod_two_mul_pow n bits
    split_ifs with heven
    · rw [eval_add_inst, ih, hdiv, heven, Nat.add_zero]
      push_cast; ring
    · have hodd : n % 2 = 1 := by omega
      rw [eval_add_inst, eval_add_inst, eval_one_inst, ih, hdiv, hodd]
      push_cast; ring

@[simp] theorem eval_fieldOfNat (env : Nat → Fp5Model) (n : Nat) :
    eval env (fieldOfNat (F := SPoly) n) = (n : Fp5Model) := by
  unfold fieldOfNat
  rw [eval_fieldOfNatBits, Nat.mod_eq_of_lt (lt_two_pow_log2_succ n)]

theorem eval_fieldPowBits (env : Nat → Fp5Model) (p : SPoly) :
    ∀ (bits n : Nat),
      eval env (fieldPowBits (F := SPoly) p bits n) = (eval env p) ^ (n % 2 ^ bits)
  | 0, n => by simp [fieldPowBits, Nat.mod_one]
  | bits + 1, n => by
    unfold fieldPowBits
    dsimp only
    have ih := eval_fieldPowBits env p bits (n / 2)
    have hdiv := mod_two_mul_pow n bits
    split_ifs with heven
    · rw [eval_mul_inst, ih, hdiv, heven, Nat.add_zero, two_mul, pow_add]
    · have hodd : n % 2 = 1 := by omega
      rw [eval_mul_inst, eval_mul_inst, ih, hdiv, hodd, two_mul, pow_add, pow_add, pow_one]

@[simp] theorem eval_fieldPow (env : Nat → Fp5Model) (p : SPoly) (n : Nat) :
    eval env (fieldPow (F := SPoly) p n) = (eval env p) ^ n := by
  unfold fieldPow
  rw [eval_fieldPowBits, Nat.mod_eq_of_lt (lt_two_pow_log2_succ n)]

@[simp] theorem eval_fieldPowTwo (env : Nat → Fp5Model) (p : SPoly) :
    ∀ (k : Nat), eval env (fieldPowTwo (F := SPoly) p k) = (eval env p) ^ (2 ^ k)
  | 0 => by simp [fieldPowTwo]
  | k + 1 => by
    unfold fieldPowTwo
    dsimp only
    rw [eval_mul_inst, eval_fieldPowTwo env p k, pow_succ, mul_two, pow_add]

@[simp] theorem eval_threeF (env : Nat → Fp5Model) :
    eval env (threeF (EF := SPoly)) = (3 : Fp5Model) := by
  unfold threeF
  rw [eval_add_inst, eval_add_inst, eval_one_inst]
  ring

private theorem gl_eq_of_beq {a b : Goldilocks} (h : (a == b) = true) : a = b :=
  toZMod_injective ((Goldilocks.beq_iff_toZMod a b).mp h)

theorem eq_of_beq : ∀ {p q : SPoly}, (p == q) = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [BEq.beq] at h
  | _ :: _, [], h => by simp [BEq.beq] at h
  | (m1, c1) :: t1, (m2, c2) :: t2, h => by
    change ((m1 == m2 && c1 == c2) && (t1 == t2)) = true at h
    simp only [Bool.and_eq_true] at h
    have hm : m1 = m2 := beq_iff_eq.mp h.1.1
    rw [hm, gl_eq_of_beq h.1.2, eq_of_beq h.2]

theorem eval_eq_of_beq (env : Nat → Fp5Model) {p q : SPoly} (h : (p == q) = true) :
    eval env p = eval env q :=
  congrArg (eval env) (eq_of_beq h)

end SPoly

/-! ## 3. Memoized Bounded-Horizon DAG-to-`SPoly` Evaluator -/

/-- Flat array memo table mapping DAG register IDs to evaluated `SPoly`s. -/
abbrev DagMemo := Array (Option SPoly)

namespace DagMemo

/-- Initialize an empty memo table sized to cover every register indexed by `idx`. -/
def init (idx : DagIndex) : DagMemo :=
  Array.replicate idx.owners.size none

/-- O(1) memo lookup. -/
@[inline] def get? (memo : DagMemo) (r : Nat) : Option SPoly :=
  match memo[r]? with
  | some (some p) => some p
  | _ => none

/-- O(1) in-place memo update (no-op if out of bounds). -/
@[inline] def set (memo : DagMemo) (r : Nat) (p : SPoly) : DagMemo :=
  memo.setIfInBounds r (some p)

end DagMemo

/-- Invariant: every cached entry `memo[r] = some p` accurately evaluates `regs r` under `env`. -/
def MemoSound (regs : Nat → GoldilocksExt5) (env : Nat → Fp5Model) (memo : DagMemo) : Prop :=
  ∀ (r : Nat) (p : SPoly), memo[r]? = some (some p) → (regs r).toModel = p.eval env

theorem memoSound_init (idx : DagIndex) (regs : Nat → GoldilocksExt5) (env : Nat → Fp5Model) :
    MemoSound regs env (DagMemo.init idx) := by
  intro r p h
  unfold DagMemo.init at h
  rw [Array.getElem?_replicate] at h
  split_ifs at h
  cases h

theorem DagMemo.get?_sound {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model} {memo : DagMemo}
    (hm : MemoSound regs env memo) {r : Nat} {p : SPoly} (hg : memo.get? r = some p) :
    (regs r).toModel = p.eval env := by
  unfold DagMemo.get? at hg
  cases h : memo[r]? with
  | none => simp [h] at hg
  | some o =>
    cases o with
    | none => simp [h] at hg
    | some q =>
      simp only [h, Option.some.injEq] at hg
      subst hg
      exact hm r q h

theorem DagMemo.set_sound {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model} {memo : DagMemo}
    (hm : MemoSound regs env memo) {r : Nat} {p : SPoly}
    (hr : (regs r).toModel = p.eval env) :
    MemoSound regs env (memo.set r p) := by
  intro r' q h
  unfold DagMemo.set at h
  by_cases hlt : r < memo.size
  · by_cases heq : r = r'
    · subst heq
      simp only [Array.getElem?_setIfInBounds, hlt, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hr
    · simp only [Array.getElem?_setIfInBounds, heq, ↓reduceIte] at h
      exact hm r' q h
  · simp only [Array.getElem?_setIfInBounds, hlt, ↓reduceIte] at h
    split_ifs at h
    exact hm r' q h

/-- Zero-allocation bounded-horizon DAG-to-`SPoly` evaluator for tiny sub-expressions
(such as single `eqBit` terms) where allocating a full `DagMemo` array is unnecessary. -/
def evalDagSPolySmall (idx : DagIndex) (atoms : Nat → Option Nat) : Nat → Nat → Option SPoly
  | 0, r =>
    match atoms r with
    | some v => some (SPoly.var v)
    | none =>
      match idx.constVal r with
      | some c => some (SPoly.const c)
      | none => none
  | fuel + 1, r =>
    match atoms r with
    | some v => some (SPoly.var v)
    | none =>
      match idx.constVal r with
      | some c => some (SPoly.const c)
      | none =>
        match idx.fma r with
        | none => none
        | some g =>
          match evalDagSPolySmall idx atoms fuel g.ta,
                evalDagSPolySmall idx atoms fuel g.tb,
                evalDagSPolySmall idx atoms fuel g.td with
          | some pa, some pb, some pd => some (SPoly.add (SPoly.mul pa pb) pd)
          | _, _, _ => none

theorem evalDagSPolySmall_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ {fuel r : Nat} {p : SPoly},
      evalDagSPolySmall idx atoms fuel r = some p →
      (regs r).toModel = p.eval env
  | 0, r, p, heval => by
    unfold evalDagSPolySmall at heval
    cases ha : atoms r with
    | some v =>
      simp only [ha, Option.some.injEq] at heval
      subst heval
      rw [SPoly.eval_var, hatoms r v ha]
    | none =>
      simp only [ha] at heval
      cases hc : idx.constVal r with
      | some c =>
        simp only [hc, Option.some.injEq] at heval
        subst heval
        rw [SPoly.eval_const, idx.constVal_toModel hc hs]
      | none => simp [hc] at heval
  | fuel + 1, r, p, heval => by
    unfold evalDagSPolySmall at heval
    cases ha : atoms r with
    | some v =>
      simp only [ha, Option.some.injEq] at heval
      subst heval
      rw [SPoly.eval_var, hatoms r v ha]
    | none =>
      simp only [ha] at heval
      cases hc : idx.constVal r with
      | some c =>
        simp only [hc, Option.some.injEq] at heval
        subst heval
        rw [SPoly.eval_const, idx.constVal_toModel hc hs]
      | none =>
        simp only [hc] at heval
        cases hf : idx.fma r with
        | none => simp [hf] at heval
        | some g =>
          simp only [hf] at heval
          cases hta : evalDagSPolySmall idx atoms fuel g.ta with
          | none => simp [hta] at heval
          | some pa =>
            cases htb : evalDagSPolySmall idx atoms fuel g.tb with
            | none => simp [hta, htb] at heval
            | some pb =>
              cases htd : evalDagSPolySmall idx atoms fuel g.td with
              | none => simp [hta, htb, htd] at heval
              | some pd =>
                simp only [hta, htb, htd, Option.some.injEq] at heval
                subst heval
                rw [idx.fma_toModel hf hs,
                  evalDagSPolySmall_sound hs hatoms hta,
                  evalDagSPolySmall_sound hs hatoms htb,
                  evalDagSPolySmall_sound hs hatoms htd,
                  SPoly.eval_add, SPoly.eval_mul]

/-- Memoized bounded-horizon DAG-to-`SPoly` evaluator threading a linear `DagMemo` array.
Stops immediately at any register `r` with `atoms r = some v` (allowing both DAG inputs and
pre-verified intermediate sub-expression registers to act as symbolic variables). -/
def evalDagSPolyGo (idx : DagIndex) (atoms : Nat → Option Nat) :
    Nat → DagMemo → Nat → Option SPoly × DagMemo
  | 0, memo, r =>
    match memo.get? r with
    | some p => (some p, memo)
    | none =>
      match atoms r with
      | some v =>
        let p := SPoly.var v
        (some p, memo.set r p)
      | none =>
        match idx.constVal r with
        | some c =>
          let p := SPoly.const c
          (some p, memo.set r p)
        | none => (none, memo)
  | fuel + 1, memo, r =>
    match memo.get? r with
    | some p => (some p, memo)
    | none =>
      match atoms r with
      | some v =>
        let p := SPoly.var v
        (some p, memo.set r p)
      | none =>
        match idx.constVal r with
        | some c =>
          let p := SPoly.const c
          (some p, memo.set r p)
        | none =>
          match idx.fma r with
          | none => (none, memo)
          | some g =>
            match evalDagSPolyGo idx atoms fuel memo g.ta with
            | (none, memo1) => (none, memo1)
            | (some pa, memo1) =>
              match evalDagSPolyGo idx atoms fuel memo1 g.tb with
              | (none, memo2) => (none, memo2)
              | (some pb, memo2) =>
                match evalDagSPolyGo idx atoms fuel memo2 g.td with
                | (none, memo3) => (none, memo3)
                | (some pd, memo3) =>
                  let p := SPoly.add (SPoly.mul pa pb) pd
                  (some p, memo3.set r p)

theorem evalDagSPolyGo_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ (fuel : Nat) (memo : DagMemo) (r : Nat),
      MemoSound regs env memo →
      let res := evalDagSPolyGo idx atoms fuel memo r
      MemoSound regs env res.2 ∧
      (∀ p, res.1 = some p → (regs r).toModel = p.eval env)
  | 0, memo, r, hm => by
    dsimp only
    unfold evalDagSPolyGo
    cases hg : memo.get? r with
    | some p =>
      exact ⟨hm, fun q hq => by cases hq; exact DagMemo.get?_sound hm hg⟩
    | none =>
      cases ha : atoms r with
      | some v =>
        have hr : (regs r).toModel = (SPoly.var v).eval env := by
          rw [SPoly.eval_var, hatoms r v ha]
        exact ⟨DagMemo.set_sound hm hr, fun q hq => by cases hq; exact hr⟩
      | none =>
        cases hc : idx.constVal r with
        | some c =>
          have hr : (regs r).toModel = (SPoly.const c).eval env := by
            rw [SPoly.eval_const, idx.constVal_toModel hc hs]
          exact ⟨DagMemo.set_sound hm hr, fun q hq => by cases hq; exact hr⟩
        | none =>
          exact ⟨hm, fun _ hq => by cases hq⟩
  | fuel + 1, memo, r, hm => by
    dsimp only
    unfold evalDagSPolyGo
    cases hg : memo.get? r with
    | some p =>
      exact ⟨hm, fun q hq => by cases hq; exact DagMemo.get?_sound hm hg⟩
    | none =>
      cases ha : atoms r with
      | some v =>
        have hr : (regs r).toModel = (SPoly.var v).eval env := by
          rw [SPoly.eval_var, hatoms r v ha]
        exact ⟨DagMemo.set_sound hm hr, fun q hq => by cases hq; exact hr⟩
      | none =>
        cases hc : idx.constVal r with
        | some c =>
          have hr : (regs r).toModel = (SPoly.const c).eval env := by
            rw [SPoly.eval_const, idx.constVal_toModel hc hs]
          exact ⟨DagMemo.set_sound hm hr, fun q hq => by cases hq; exact hr⟩
        | none =>
          cases hf : idx.fma r with
          | none => exact ⟨hm, fun _ hq => by cases hq⟩
          | some g =>
            have h1 := evalDagSPolyGo_sound hs hatoms fuel memo g.ta hm
            cases hr1 : evalDagSPolyGo idx atoms fuel memo g.ta with
            | mk oa memo1 =>
              simp only [hr1] at h1 ⊢
              cases oa with
              | none => exact ⟨h1.1, fun _ hq => by cases hq⟩
              | some pa =>
                have hpa : (regs g.ta).toModel = pa.eval env := h1.2 pa rfl
                have h2 := evalDagSPolyGo_sound hs hatoms fuel memo1 g.tb h1.1
                cases hr2 : evalDagSPolyGo idx atoms fuel memo1 g.tb with
                | mk ob memo2 =>
                  simp only [hr2] at h2 ⊢
                  cases ob with
                  | none => exact ⟨h2.1, fun _ hq => by cases hq⟩
                  | some pb =>
                    have hpb : (regs g.tb).toModel = pb.eval env := h2.2 pb rfl
                    have h3 := evalDagSPolyGo_sound hs hatoms fuel memo2 g.td h2.1
                    cases hr3 : evalDagSPolyGo idx atoms fuel memo2 g.td with
                    | mk od memo3 =>
                      simp only [hr3] at h3 ⊢
                      cases od with
                      | none => exact ⟨h3.1, fun _ hq => by cases hq⟩
                      | some pd =>
                        have hpd : (regs g.td).toModel = pd.eval env := h3.2 pd rfl
                        have hr : (regs r).toModel = (SPoly.add (SPoly.mul pa pb) pd).eval env := by
                          rw [idx.fma_toModel hf hs, hpa, hpb, hpd, SPoly.eval_add, SPoly.eval_mul]
                        exact ⟨DagMemo.set_sound h3.1 hr, fun q hq => by cases hq; exact hr⟩

/-- Evaluate a single DAG register `r` to a canonical `SPoly` using a fresh memo table. -/
def evalDagSPoly (idx : DagIndex) (atoms : Nat → Option Nat) (fuel r : Nat) : Option SPoly :=
  (evalDagSPolyGo idx atoms fuel (DagMemo.init idx) r).1

theorem evalDagSPoly_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel r : Nat} {p : SPoly}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (heval : evalDagSPoly idx atoms fuel r = some p)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    (regs r).toModel = p.eval env :=
  (evalDagSPolyGo_sound hs hatoms fuel (DagMemo.init idx) r (memoSound_init idx regs env)).2 p heval

/-- Check that a single DAG register `r` evaluates to `expected : SPoly`. -/
def checkDagSPolyEq (idx : DagIndex) (atoms : Nat → Option Nat) (fuel r : Nat)
    (expected : SPoly) : Bool :=
  match evalDagSPoly idx atoms fuel r with
  | some p => p == expected
  | none => false

theorem checkDagSPolyEq_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel r : Nat} {expected : SPoly}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (h : checkDagSPolyEq idx atoms fuel r expected = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    (regs r).toModel = expected.eval env := by
  unfold checkDagSPolyEq at h
  cases he : evalDagSPoly idx atoms fuel r with
  | none => simp [he] at h
  | some p =>
    simp only [he] at h
    exact (evalDagSPoly_sound he hs hatoms).trans (SPoly.eval_eq_of_beq env h)

/-- Batch-evaluate a list of DAG registers against one shared `DagMemo`. -/
def evalDagSPolyManyGo (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (memo : DagMemo) : List Nat → Option (List SPoly) × DagMemo
  | [] => (some [], memo)
  | r :: rs =>
    match evalDagSPolyGo idx atoms fuel memo r with
    | (none, memo1) => (none, memo1)
    | (some p, memo1) =>
      match evalDagSPolyManyGo idx atoms fuel memo1 rs with
      | (none, memo2) => (none, memo2)
      | (some ps, memo2) => (some (p :: ps), memo2)

theorem evalDagSPolyManyGo_sound {idx : DagIndex} {atoms : Nat → Option Nat} (fuel : Nat)
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ (rs : List Nat) (memo : DagMemo),
      MemoSound regs env memo →
      let res := evalDagSPolyManyGo idx atoms fuel memo rs
      MemoSound regs env res.2 ∧
      (∀ ps, res.1 = some ps →
        ps.length = rs.length ∧
        ∀ (i : Nat) (hr : i < rs.length) (hp : i < ps.length),
          (regs rs[i]).toModel = ps[i].eval env)
  | [], memo, hm => by
    refine ⟨hm, fun ps hps => ?_⟩
    cases hps
    exact ⟨rfl, fun i hr _ => by cases hr⟩
  | r :: rs, memo, hm => by
    dsimp only
    unfold evalDagSPolyManyGo
    have h1 := evalDagSPolyGo_sound hs hatoms fuel memo r hm
    cases hr1 : evalDagSPolyGo idx atoms fuel memo r with
    | mk o1 memo1 =>
      simp only [hr1] at h1 ⊢
      cases o1 with
      | none => exact ⟨h1.1, fun _ hq => by cases hq⟩
      | some p =>
        have hp : (regs r).toModel = p.eval env := h1.2 p rfl
        have h2 := evalDagSPolyManyGo_sound fuel hs hatoms rs memo1 h1.1
        cases hr2 : evalDagSPolyManyGo idx atoms fuel memo1 rs with
        | mk o2 memo2 =>
          simp only [hr2] at h2 ⊢
          cases o2 with
          | none => exact ⟨h2.1, fun _ hq => by cases hq⟩
          | some ps =>
            obtain ⟨hlen, hall⟩ := h2.2 ps rfl
            refine ⟨h2.1, fun qs hqs => ?_⟩
            cases hqs
            refine ⟨by simp [hlen], fun i hr hq => ?_⟩
            cases i with
            | zero => simpa using hp
            | succ j => exact hall j (by simpa using hr) (by simpa using hq)

/-- Batch-evaluate a list of DAG registers against a single freshly-initialized `DagMemo`. -/
def evalDagSPolyMany (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (rs : List Nat) : Option (List SPoly) :=
  (evalDagSPolyManyGo idx atoms fuel (DagMemo.init idx) rs).1

theorem evalDagSPolyMany_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel : Nat} {rs : List Nat} {ps : List SPoly}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (heval : evalDagSPolyMany idx atoms fuel rs = some ps)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ps.length = rs.length ∧
    ∀ (i : Nat) (hr : i < rs.length) (hp : i < ps.length),
      (regs rs[i]).toModel = ps[i].eval env :=
  (evalDagSPolyManyGo_sound fuel hs hatoms rs (DagMemo.init idx)
    (memoSound_init idx regs env)).2 ps heval

/-- Check a list of `(reg, expectedSPoly)` obligations against one shared `DagMemo`. -/
def checkDagSPolyEqListGo (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (memo : DagMemo) : List (Nat × SPoly) → Bool × DagMemo
  | [] => (true, memo)
  | (r, exp) :: rest =>
    match evalDagSPolyGo idx atoms fuel memo r with
    | (none, memo1) => (false, memo1)
    | (some p, memo1) =>
      if p == exp then checkDagSPolyEqListGo idx atoms fuel memo1 rest
      else (false, memo1)

theorem checkDagSPolyEqListGo_sound {idx : DagIndex} {atoms : Nat → Option Nat} (fuel : Nat)
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ (pairs : List (Nat × SPoly)) (memo : DagMemo),
      MemoSound regs env memo →
      let res := checkDagSPolyEqListGo idx atoms fuel memo pairs
      MemoSound regs env res.2 ∧
      (res.1 = true → ∀ pair ∈ pairs, (regs pair.1).toModel = pair.2.eval env)
  | [], memo, hm => ⟨hm, fun _ _ hmem => by cases hmem⟩
  | (r, exp) :: rest, memo, hm => by
    dsimp only
    unfold checkDagSPolyEqListGo
    have h1 := evalDagSPolyGo_sound hs hatoms fuel memo r hm
    cases hr1 : evalDagSPolyGo idx atoms fuel memo r with
    | mk o1 memo1 =>
      simp only [hr1] at h1 ⊢
      cases o1 with
      | none => exact ⟨h1.1, fun h => by cases h⟩
      | some p =>
        dsimp only
        split_ifs with hbeq
        · have h2 := checkDagSPolyEqListGo_sound fuel hs hatoms rest memo1 h1.1
          refine ⟨h2.1, fun htrue pair hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact (h1.2 p rfl).trans (SPoly.eval_eq_of_beq env hbeq)
          · exact h2.2 htrue pair hrest
        · exact ⟨h1.1, fun h => by cases h⟩

/-- Check a list of `(reg, expectedSPoly)` pairs against a single shared memo table. -/
def checkDagSPolyEqList (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (pairs : List (Nat × SPoly)) : Bool :=
  (checkDagSPolyEqListGo idx atoms fuel (DagMemo.init idx) pairs).1

theorem checkDagSPolyEqList_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel : Nat} {pairs : List (Nat × SPoly)}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (h : checkDagSPolyEqList idx atoms fuel pairs = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ pair ∈ pairs, (regs pair.1).toModel = pair.2.eval env :=
  (checkDagSPolyEqListGo_sound fuel hs hatoms pairs (DagMemo.init idx)
    (memoSound_init idx regs env)).2 h

/-! ## 4. Reusable `eqEval` Checkers -/

/-- One factor `(1 - a)(1 - b) + a * b` of `Cryptix.CertiWHIR.eqEval`. -/
@[inline] def eqTermExt5 (a b : GoldilocksExt5) : GoldilocksExt5 :=
  ((GoldilocksExt5.one.sub a).mul (GoldilocksExt5.one.sub b)).add (a.mul b)

/-- Structural product `∏_{i=0}^{n-1} eqTermExt5 (regs (baseA + i)) (regs (baseB + i))`. -/
def eqProdExt5 (regs : Nat → GoldilocksExt5) (baseA baseB : Nat) : Nat → GoldilocksExt5
  | 0 => GoldilocksExt5.one
  | k + 1 => (eqProdExt5 regs baseA baseB k).mul (eqTermExt5 (regs (baseA + k)) (regs (baseB + k)))

private theorem eqEval_foldl_eq_eqProdExt5 (regs : Nat → GoldilocksExt5)
    (baseA baseB : Nat) (x y : Array GoldilocksExt5) :
    ∀ (k : Nat),
      (∀ i < k, x[i]! = regs (baseA + i) ∧ y[i]! = regs (baseB + i)) →
      (List.range k).foldl
        (fun acc i => acc.mul (eqTermExt5 x[i]! y[i]!)) GoldilocksExt5.one =
        eqProdExt5 regs baseA baseB k
  | 0, _ => rfl
  | k + 1, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := eqEval_foldl_eq_eqProdExt5 regs baseA baseB x y k
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk := h k (Nat.lt_succ_self k)
    rw [ih, hk.1, hk.2]
    rfl

theorem eqEval_ofFn_eq_eqProdExt5 (regs : Nat → GoldilocksExt5) (baseA baseB n : Nat) :
    eqEval (Array.ofFn (n := n) fun i => regs (baseA + i.val))
           (Array.ofFn (n := n) fun i => regs (baseB + i.val)) =
      some (eqProdExt5 regs baseA baseB n) := by
  unfold eqEval
  have hxSz : (Array.ofFn (n := n) fun i => regs (baseA + i.val)).size = n := by simp
  have hySz : (Array.ofFn (n := n) fun i => regs (baseB + i.val)).size = n := by simp
  simp only [hxSz, hySz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply congrArg some
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range']
  refine eqEval_foldl_eq_eqProdExt5 regs baseA baseB _ _ n ?_
  intro i hi
  constructor
  · rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]
  · rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]

private theorem eqProdExt5_shift (regs : Nat → GoldilocksExt5) (baseA baseB : Nat) :
    ∀ (n : Nat),
      (eqTermExt5 (regs baseA) (regs baseB)).mul (eqProdExt5 regs (baseA + 1) (baseB + 1) n) =
        eqProdExt5 regs baseA baseB (n + 1)
  | 0 => by
    apply toModel_injective
    simp only [eqProdExt5, Nat.add_zero, ext5_toModel_mul, ext5_toModel_one, mul_one, one_mul]
  | n + 1 => by
    have ih := eqProdExt5_shift regs baseA baseB n
    have him := congrArg GoldilocksExt5.toModel ih
    simp only [ext5_toModel_mul] at him
    apply toModel_injective
    unfold eqProdExt5
    simp only [ext5_toModel_mul]
    have hA : baseA + 1 + n = baseA + (n + 1) := by omega
    have hB : baseB + 1 + n = baseB + (n + 1) := by omega
    rw [hA, hB, ← mul_assoc, him]

/-- Canonical `SPoly` for one equality factor `1 - a - b + 2 * a * b` (handling `rA = rB`). -/
def eqBitSPoly (rA rB : Nat) : SPoly :=
  let pa := SPoly.var 0
  let pb := if rB == rA then SPoly.var 0 else SPoly.var 1
  (SPoly.one - pa) * (SPoly.one - pb) + pa * pb

/-- Atom map for `checkEqBit`: maps `rA ↦ 0` and `rB ↦ 1` (if `rB ≠ rA`). -/
@[inline] def eqBitAtoms (rA rB reg : Nat) : Option Nat :=
  if reg == rA then some 0
  else if reg == rB then some 1
  else none

/-- Verify that DAG register `r` computes `(1 - regs rA)(1 - regs rB) + regs rA * regs rB`
via `SPoly` equality (handles arbitrary FMA fusion, operand swaps, and copy buffers). -/
def checkEqBit (idx : DagIndex) (rA rB r : Nat) : Bool :=
  match evalDagSPolySmall idx (eqBitAtoms rA rB) 12 r with
  | some p => p == eqBitSPoly rA rB
  | none => false

theorem checkEqBit_toModel {idx : DagIndex} {rA rB r : Nat} {regs : Nat → GoldilocksExt5}
    (h : checkEqBit idx rA rB r = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = (eqTermExt5 (regs rA) (regs rB)).toModel := by
  unfold checkEqBit at h
  cases he : evalDagSPolySmall idx (eqBitAtoms rA rB) 12 r with
  | none => simp [he] at h
  | some p =>
    simp only [he] at h
    let env : Nat → Fp5Model := fun v => if v == 0 then (regs rA).toModel else (regs rB).toModel
    have hatoms : ∀ reg v, eqBitAtoms rA rB reg = some v → env v = (regs reg).toModel := by
      intro reg v hv
      unfold eqBitAtoms at hv
      split_ifs at hv with hA hB
      · cases hv
        have hr : reg = rA := beq_iff_eq.mp hA
        subst hr; rfl
      · cases hv
        have hr : reg = rB := beq_iff_eq.mp hB
        subst hr; rfl
    have hp := evalDagSPolySmall_sound hs hatoms he
    rw [hp, SPoly.eval_eq_of_beq env h]
    unfold eqBitSPoly eqTermExt5
    simp only [SPoly.eval_add_inst, SPoly.eval_mul_inst, SPoly.eval_sub_inst,
      SPoly.eval_one, SPoly.eval_var, ext5_toModel_add, ext5_toModel_mul,
      ext5_toModel_sub, ext5_toModel_one]
    split_ifs with hab
    · have heq : rB = rA := beq_iff_eq.mp hab
      subst heq
      simp [env]
    · simp [env]

theorem checkEqBit_sound {idx : DagIndex} {rA rB r : Nat} {regs : Nat → GoldilocksExt5}
    (h : checkEqBit idx rA rB r = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = eqTermExt5 (regs rA) (regs rB) :=
  toModel_injective (checkEqBit_toModel h hs)

/-- Peel a pure product gate `r = a * b + 0` (through an optional copy gate). -/
@[inline] def peelMul (idx : DagIndex) (r : Nat) : Option (Nat × Nat) :=
  let r' := idx.unboxCopy r
  match idx.fma r' with
  | some g =>
    if idx.literalThroughCopy g.td Goldilocks.zero then some (g.ta, g.tb)
    else none
  | none => none

theorem peelMul_toModel {idx : DagIndex} {r a b : Nat} {regs : Nat → GoldilocksExt5}
    (h : peelMul idx r = some (a, b)) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = (regs a).toModel * (regs b).toModel := by
  unfold peelMul at h
  dsimp only at h
  cases hf : idx.fma (idx.unboxCopy r) with
  | none => simp [hf] at h
  | some g =>
    simp only [hf] at h
    split at h
    · rename_i htd
      cases h
      rw [← idx.unboxCopy_toModel r hs, idx.fma_toModel hf hs,
        idx.literalThroughCopy_toModel htd hs, gl_toZMod_zero, map_zero, add_zero]
    · cases h

theorem peelMul_sound {idx : DagIndex} {r a b : Nat} {regs : Nat → GoldilocksExt5}
    (h : peelMul idx r = some (a, b)) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = (regs a).mul (regs b) := by
  apply toModel_injective
  rw [peelMul_toModel h hs, ext5_toModel_mul]

/-- Check a left-to-right `eqEval` product chain (`term_{n-1}` outermost, matching `sym_eq_eval`).
Handles both operand orders `(ta, tb)` and copy gates at every multiplication. -/
def checkEqEval (idx : DagIndex) (baseA baseB : Nat) : Nat → Nat → Bool
  | 0, r => idx.literalThroughCopy r Goldilocks.one
  | 1, r => checkEqBit idx baseA baseB r
  | k + 2, r =>
    match peelMul idx r with
    | none => false
    | some (a, b) =>
      (checkEqBit idx (baseA + (k + 1)) (baseB + (k + 1)) b &&
       checkEqEval idx baseA baseB (k + 1) a) ||
      (checkEqBit idx (baseA + (k + 1)) (baseB + (k + 1)) a &&
       checkEqEval idx baseA baseB (k + 1) b)

private theorem checkEqEval_eqProd {idx : DagIndex} {baseA baseB : Nat}
    {regs : Nat → GoldilocksExt5} (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ {n r : Nat},
      checkEqEval idx baseA baseB n r = true →
      regs r = eqProdExt5 regs baseA baseB n
  | 0, r, h => idx.literalThroughCopy_sound h hs
  | 1, r, h => by
    apply toModel_injective
    rw [checkEqBit_toModel h hs]
    simp [eqProdExt5, ext5_toModel_mul, ext5_toModel_one]
  | k + 2, r, h => by
    unfold checkEqEval at h
    cases hp : peelMul idx r with
    | none => simp [hp] at h
    | some ab =>
      rcases ab with ⟨a, b⟩
      simp only [hp, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · rw [peelMul_sound hp hs, checkEqEval_eqProd hs ha, checkEqBit_sound hb hs]
        rfl
      · apply toModel_injective
        rw [peelMul_toModel hp hs, checkEqBit_toModel ha hs,
          congrArg GoldilocksExt5.toModel (checkEqEval_eqProd hs hb)]
        simp [eqProdExt5, ext5_toModel_mul, mul_comm]

theorem checkEqEval_sound {idx : DagIndex} {baseA baseB n r : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : checkEqEval idx baseA baseB n r = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ v, eqEval (Array.ofFn (n := n) fun i => regs (baseA + i.val))
                (Array.ofFn (n := n) fun i => regs (baseB + i.val)) = some v ∧
         regs r = v :=
  ⟨eqProdExt5 regs baseA baseB n,
    eqEval_ofFn_eq_eqProdExt5 regs baseA baseB n,
    checkEqEval_eqProd hs h⟩

/-- Check a right-to-left `eqEval` product chain (`term_0` outermost, matching `sym_eq_succ`
suffix products `suf[k]`). Handles both operand orders and copy gates. -/
def checkEqEvalRev (idx : DagIndex) : Nat → Nat → Nat → Nat → Bool
  | _, _, 0, r => idx.literalThroughCopy r Goldilocks.one
  | baseA, baseB, 1, r => checkEqBit idx baseA baseB r
  | baseA, baseB, k + 2, r =>
    match peelMul idx r with
    | none => false
    | some (a, b) =>
      (checkEqBit idx baseA baseB b &&
       checkEqEvalRev idx (baseA + 1) (baseB + 1) (k + 1) a) ||
      (checkEqBit idx baseA baseB a &&
       checkEqEvalRev idx (baseA + 1) (baseB + 1) (k + 1) b)

private theorem checkEqEvalRev_eqProd {idx : DagIndex} {regs : Nat → GoldilocksExt5}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ {n baseA baseB r : Nat},
      checkEqEvalRev idx baseA baseB n r = true →
      regs r = eqProdExt5 regs baseA baseB n
  | 0, _, _, r, h => idx.literalThroughCopy_sound h hs
  | 1, baseA, baseB, r, h => by
    apply toModel_injective
    rw [checkEqBit_toModel h hs]
    simp [eqProdExt5, ext5_toModel_mul, ext5_toModel_one]
  | k + 2, baseA, baseB, r, h => by
    unfold checkEqEvalRev at h
    cases hp : peelMul idx r with
    | none => simp [hp] at h
    | some ab =>
      rcases ab with ⟨a, b⟩
      simp only [hp, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hb, ha⟩ | ⟨ha, hb⟩
      · have h1 : regs r = (eqTermExt5 (regs baseA) (regs baseB)).mul
            (eqProdExt5 regs (baseA + 1) (baseB + 1) (k + 1)) := by
          apply toModel_injective
          rw [peelMul_toModel hp hs,
            congrArg GoldilocksExt5.toModel (checkEqEvalRev_eqProd hs ha),
            checkEqBit_toModel hb hs, ext5_toModel_mul, mul_comm]
        exact h1.trans (eqProdExt5_shift regs baseA baseB (k + 1))
      · have h1 : regs r = (eqTermExt5 (regs baseA) (regs baseB)).mul
            (eqProdExt5 regs (baseA + 1) (baseB + 1) (k + 1)) := by
          rw [peelMul_sound hp hs, checkEqBit_sound ha hs, checkEqEvalRev_eqProd hs hb]
        exact h1.trans (eqProdExt5_shift regs baseA baseB (k + 1))

theorem checkEqEvalRev_sound {idx : DagIndex} {baseA baseB n r : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : checkEqEvalRev idx baseA baseB n r = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ v, eqEval (Array.ofFn (n := n) fun i => regs (baseA + i.val))
                (Array.ofFn (n := n) fun i => regs (baseB + i.val)) = some v ∧
         regs r = v :=
  ⟨eqProdExt5 regs baseA baseB n,
    eqEval_ofFn_eq_eqProdExt5 regs baseA baseB n,
    checkEqEvalRev_eqProd hs h⟩

/-- Check `eqEval` in either left-to-right or right-to-left multiplication order. -/
def checkEqEvalAny (idx : DagIndex) (baseA baseB n r : Nat) : Bool :=
  checkEqEval idx baseA baseB n r || checkEqEvalRev idx baseA baseB n r

theorem checkEqEvalAny_sound {idx : DagIndex} {baseA baseB n r : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : checkEqEvalAny idx baseA baseB n r = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ v, eqEval (Array.ofFn (n := n) fun i => regs (baseA + i.val))
                (Array.ofFn (n := n) fun i => regs (baseB + i.val)) = some v ∧
         regs r = v := by
  unfold checkEqEvalAny at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact checkEqEval_sound h1 hs
  · exact checkEqEvalRev_sound h2 hs

/-! ## 5. Reusable Linear-Chain & Power-Chain Peelers -/

/-- Verify that `r` computes `regs x * regs y` (in either operand order, through copy gates). -/
@[inline] def checkMulPair (idx : DagIndex) (x y r : Nat) : Bool :=
  match peelMul idx r with
  | none => false
  | some (a, b) =>
    (idx.reads a x && idx.reads b y) ||
    (idx.reads a y && idx.reads b x)

theorem checkMulPair_toModel {idx : DagIndex} {x y r : Nat} {regs : Nat → GoldilocksExt5}
    (h : checkMulPair idx x y r = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = (regs x).toModel * (regs y).toModel := by
  unfold checkMulPair at h
  cases hp : peelMul idx r with
  | none => simp [hp] at h
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [hp, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [peelMul_toModel hp hs]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [idx.reads_toModel ha hs, idx.reads_toModel hb hs]
    · rw [idx.reads_toModel ha hs, idx.reads_toModel hb hs, mul_comm]

theorem checkMulPair_sound {idx : DagIndex} {x y r : Nat} {regs : Nat → GoldilocksExt5}
    (h : checkMulPair idx x y r = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = (regs x).mul (regs y) := by
  apply toModel_injective
  rw [checkMulPair_toModel h hs, ext5_toModel_mul]

/-- Result of peeling one FMA gate at register `r` (through an optional `1 * src + 0` copy gate):
- `.sum x y`: `regs r = regs x + regs y` (unfused addition `1 * x + y` or `x * 1 + y`)
- `.fma a b d`: `regs r = regs a * regs b + regs d` (fused multiply-add)
- `.prod a b`: `regs r = regs a * regs b` (pure product `a * b + 0`). -/
inductive FmaAddStep where
  | sum  (x y : Nat)
  | fma  (a b d : Nat)
  | prod (a b : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a peeled `FmaAddStep` in `GoldilocksExt5`. -/
def FmaAddStep.evalExt5 (regs : Nat → GoldilocksExt5) : FmaAddStep → GoldilocksExt5
  | .sum x y   => (regs x).add (regs y)
  | .fma a b d => ((regs a).mul (regs b)).add (regs d)
  | .prod a b  => (regs a).mul (regs b)

/-- Evaluate a peeled `FmaAddStep` in `Fp5Model`. -/
noncomputable def FmaAddStep.evalModel (regs : Nat → GoldilocksExt5) : FmaAddStep → Fp5Model
  | .sum x y   => (regs x).toModel + (regs y).toModel
  | .fma a b d => (regs a).toModel * (regs b).toModel + (regs d).toModel
  | .prod a b  => (regs a).toModel * (regs b).toModel

/-- Peel one FMA gate at register `r` (stripping an optional `1 * src + 0` copy gate). -/
def peelFmaAdd (idx : DagIndex) (r : Nat) : Option FmaAddStep :=
  let r' := idx.unboxCopy r
  match idx.fma r' with
  | none => none
  | some g =>
    if idx.literalThroughCopy g.td Goldilocks.zero then
      some (.prod g.ta g.tb)
    else if idx.literalThroughCopy g.ta Goldilocks.one then
      some (.sum g.tb g.td)
    else if idx.literalThroughCopy g.tb Goldilocks.one then
      some (.sum g.ta g.td)
    else
      some (.fma g.ta g.tb g.td)

theorem peelFmaAdd_toModel {idx : DagIndex} {r : Nat} {step : FmaAddStep}
    {regs : Nat → GoldilocksExt5}
    (h : peelFmaAdd idx r = some step) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = step.evalModel regs := by
  unfold peelFmaAdd at h
  dsimp only at h
  cases hf : idx.fma (idx.unboxCopy r) with
  | none => simp [hf] at h
  | some g =>
    simp only [hf] at h
    have hbase : (regs r).toModel =
        (regs g.ta).toModel * (regs g.tb).toModel + (regs g.td).toModel := by
      rw [← idx.unboxCopy_toModel r hs, idx.fma_toModel hf hs]
    split at h
    · rename_i htd
      cases h
      rw [hbase, idx.literalThroughCopy_toModel htd hs, gl_toZMod_zero, map_zero, add_zero]
      rfl
    · split at h
      · rename_i hta
        cases h
        rw [hbase, idx.literalThroughCopy_toModel hta hs, gl_toZMod_one, map_one, one_mul]
        rfl
      · split at h
        · rename_i htb
          cases h
          rw [hbase, idx.literalThroughCopy_toModel htb hs, gl_toZMod_one, map_one, mul_one]
          rfl
        · cases h
          exact hbase

theorem peelFmaAdd_sound {idx : DagIndex} {r : Nat} {step : FmaAddStep}
    {regs : Nat → GoldilocksExt5}
    (h : peelFmaAdd idx r = some step) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = step.evalExt5 regs := by
  apply toModel_injective
  rw [peelFmaAdd_toModel h hs]
  cases step <;> simp [FmaAddStep.evalExt5, FmaAddStep.evalModel, ext5_toModel_add, ext5_toModel_mul]

/-- One additive term peeled from a DAG linear chain:
- `.reg r`: value `regs r`
- `.prod a b`: value `regs a * regs b` (arises from fused FMAs or pure product gates). -/
inductive LinTerm where
  | reg  (r : Nat)
  | prod (a b : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace LinTerm

/-- Evaluate a `LinTerm` in `GoldilocksExt5`. -/
def evalExt5 (regs : Nat → GoldilocksExt5) : LinTerm → GoldilocksExt5
  | .reg r    => regs r
  | .prod a b => (regs a).mul (regs b)

/-- Evaluate a `LinTerm` in `Fp5Model`. -/
noncomputable def evalModel (regs : Nat → GoldilocksExt5) : LinTerm → Fp5Model
  | .reg r    => (regs r).toModel
  | .prod a b => (regs a).toModel * (regs b).toModel

@[simp] theorem evalModel_reg (regs : Nat → GoldilocksExt5) (r : Nat) :
    (LinTerm.reg r).evalModel regs = (regs r).toModel := rfl

@[simp] theorem evalModel_prod (regs : Nat → GoldilocksExt5) (a b : Nat) :
    (LinTerm.prod a b).evalModel regs = (regs a).toModel * (regs b).toModel := rfl

@[simp] theorem toModel_evalExt5 (regs : Nat → GoldilocksExt5) (t : LinTerm) :
    (t.evalExt5 regs).toModel = t.evalModel regs := by
  cases t <;> simp [evalExt5, evalModel, ext5_toModel_mul]

/-- View a `LinTerm` as a product pair `(a, b)`, peeling a pure product gate if `.reg`. -/
@[inline] def toProd? (idx : DagIndex) : LinTerm → Option (Nat × Nat)
  | .prod a b => some (a, b)
  | .reg r    => peelMul idx r

theorem toProd?_sound {idx : DagIndex} {t : LinTerm} {a b : Nat} {regs : Nat → GoldilocksExt5}
    (h : t.toProd? idx = some (a, b)) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    t.evalModel regs = (regs a).toModel * (regs b).toModel := by
  cases t with
  | prod x y =>
    cases h
    rfl
  | reg r =>
    exact peelMul_toModel h hs

end LinTerm

/-- Sum of a list of `LinTerm`s in `Fp5Model`. -/
noncomputable def linTermsSum (regs : Nat → GoldilocksExt5) : List LinTerm → Fp5Model
  | [] => 0
  | t :: ts => t.evalModel regs + linTermsSum regs ts

@[simp] theorem linTermsSum_nil (regs : Nat → GoldilocksExt5) :
    linTermsSum regs [] = 0 := rfl

@[simp] theorem linTermsSum_cons (regs : Nat → GoldilocksExt5) (t : LinTerm) (ts : List LinTerm) :
    linTermsSum regs (t :: ts) = t.evalModel regs + linTermsSum regs ts := rfl

theorem linTermsSum_append (regs : Nat → GoldilocksExt5) (xs ys : List LinTerm) :
    linTermsSum regs (xs ++ ys) = linTermsSum regs xs + linTermsSum regs ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-- Evaluate a `LinTerm` (either `.reg r` or `.prod a b`) to `SPoly` using a shared `DagMemo`. -/
def evalLinTermSPolyGo (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (memo : DagMemo) : LinTerm → Option SPoly × DagMemo
  | .reg r => evalDagSPolyGo idx atoms fuel memo r
  | .prod a b =>
    match evalDagSPolyGo idx atoms fuel memo a with
    | (none, memo1) => (none, memo1)
    | (some pa, memo1) =>
      match evalDagSPolyGo idx atoms fuel memo1 b with
      | (none, memo2) => (none, memo2)
      | (some pb, memo2) => (some (SPoly.mul pa pb), memo2)

theorem evalLinTermSPolyGo_sound {idx : DagIndex} {atoms : Nat → Option Nat} (fuel : Nat)
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel)
    (memo : DagMemo) (t : LinTerm) (hm : MemoSound regs env memo) :
    let res := evalLinTermSPolyGo idx atoms fuel memo t
    MemoSound regs env res.2 ∧
    (∀ p, res.1 = some p → t.evalModel regs = p.eval env) := by
  cases t with
  | reg r =>
    exact evalDagSPolyGo_sound hs hatoms fuel memo r hm
  | prod a b =>
    dsimp only
    unfold evalLinTermSPolyGo
    have h1 := evalDagSPolyGo_sound hs hatoms fuel memo a hm
    cases hr1 : evalDagSPolyGo idx atoms fuel memo a with
    | mk oa memo1 =>
      simp only [hr1] at h1 ⊢
      cases oa with
      | none => exact ⟨h1.1, fun _ hq => by cases hq⟩
      | some pa =>
        have h2 := evalDagSPolyGo_sound hs hatoms fuel memo1 b h1.1
        cases hr2 : evalDagSPolyGo idx atoms fuel memo1 b with
        | mk ob memo2 =>
          simp only [hr2] at h2 ⊢
          cases ob with
          | none => exact ⟨h2.1, fun _ hq => by cases hq⟩
          | some pb =>
            refine ⟨h2.1, fun q hq => ?_⟩
            cases hq
            rw [LinTerm.evalModel, h1.2 pa rfl, h2.2 pb rfl, SPoly.eval_mul]

/-- Check a list of `(LinTerm, expectedSPoly)` pairs against one shared `DagMemo`. -/
def checkLinTermsSPolyEqGo (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (memo : DagMemo) : List (LinTerm × SPoly) → Bool × DagMemo
  | [] => (true, memo)
  | (t, exp) :: rest =>
    match evalLinTermSPolyGo idx atoms fuel memo t with
    | (none, memo1) => (false, memo1)
    | (some p, memo1) =>
      if p == exp then checkLinTermsSPolyEqGo idx atoms fuel memo1 rest
      else (false, memo1)

theorem checkLinTermsSPolyEqGo_sound {idx : DagIndex} {atoms : Nat → Option Nat} (fuel : Nat)
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ (pairs : List (LinTerm × SPoly)) (memo : DagMemo),
      MemoSound regs env memo →
      let res := checkLinTermsSPolyEqGo idx atoms fuel memo pairs
      MemoSound regs env res.2 ∧
      (res.1 = true → ∀ pair ∈ pairs, pair.1.evalModel regs = pair.2.eval env)
  | [], memo, hm => ⟨hm, fun _ _ hmem => by cases hmem⟩
  | (t, exp) :: rest, memo, hm => by
    dsimp only
    unfold checkLinTermsSPolyEqGo
    have h1 := evalLinTermSPolyGo_sound fuel hs hatoms memo t hm
    cases hr1 : evalLinTermSPolyGo idx atoms fuel memo t with
    | mk o1 memo1 =>
      simp only [hr1] at h1 ⊢
      cases o1 with
      | none => exact ⟨h1.1, fun h => by cases h⟩
      | some p =>
        dsimp only
        split_ifs with hbeq
        · have h2 := checkLinTermsSPolyEqGo_sound fuel hs hatoms rest memo1 h1.1
          refine ⟨h2.1, fun htrue pair hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact (h1.2 p rfl).trans (SPoly.eval_eq_of_beq env hbeq)
          · exact h2.2 htrue pair hrest
        · exact ⟨h1.1, fun h => by cases h⟩

/-- Check a list of `(LinTerm, expectedSPoly)` pairs against one freshly-initialized `DagMemo`. -/
def checkLinTermsSPolyEq (idx : DagIndex) (atoms : Nat → Option Nat) (fuel : Nat)
    (pairs : List (LinTerm × SPoly)) : Bool :=
  (checkLinTermsSPolyEqGo idx atoms fuel (DagMemo.init idx) pairs).1

theorem checkLinTermsSPolyEq_sound {idx : DagIndex} {atoms : Nat → Option Nat}
    {fuel : Nat} {pairs : List (LinTerm × SPoly)}
    {regs : Nat → GoldilocksExt5} {env : Nat → Fp5Model}
    (h : checkLinTermsSPolyEq idx atoms fuel pairs = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hatoms : ∀ reg v, atoms reg = some v → env v = (regs reg).toModel) :
    ∀ pair ∈ pairs, pair.1.evalModel regs = pair.2.eval env :=
  (checkLinTermsSPolyEqGo_sound fuel hs hatoms pairs (DagMemo.init idx)
    (memoSound_init idx regs env)).2 h

/-- Symmetric additive decomposition of a gate `r` into two summands `(t1, t2)` (unifying fused
`.fma a b d` as `(.prod a b, .reg d)` and unfused `.sum x y` as `(.reg x, .reg y)`). -/
def peelAddPair (idx : DagIndex) (r : Nat) : Option (LinTerm × LinTerm) :=
  match peelFmaAdd idx r with
  | some (.fma a b d) => some (.prod a b, .reg d)
  | some (.sum x y)   => some (.reg x, .reg y)
  | _ => none

theorem peelAddPair_toModel {idx : DagIndex} {r : Nat} {t1 t2 : LinTerm}
    {regs : Nat → GoldilocksExt5}
    (h : peelAddPair idx r = some (t1, t2)) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs r).toModel = t1.evalModel regs + t2.evalModel regs := by
  unfold peelAddPair at h
  cases hp : peelFmaAdd idx r with
  | none => simp [hp] at h
  | some step =>
    cases step with
    | prod _ _ => simp [hp] at h
    | fma a b d =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact peelFmaAdd_toModel hp hs
    | sum x y =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact peelFmaAdd_toModel hp hs

/-- Flatten a linear chain (any tree of `.sum` and fused `.fma` gates) rooted at `r` into a list of
`LinTerm`s, stopping at any register satisfying `stopAt r = true`, at pure product gates `.prod`,
at non-FMA leaves (`.const`, `.inv`, inputs), or when `fuel` reaches `0`. -/
def peelLinearChain (idx : DagIndex) (stopAt : Nat → Bool) : Nat → Nat → List LinTerm
  | 0, r => [.reg r]
  | fuel + 1, r =>
    if stopAt r then [.reg r]
    else
      match peelFmaAdd idx r with
      | some (.sum x y)   => peelLinearChain idx stopAt fuel x ++ peelLinearChain idx stopAt fuel y
      | some (.fma a b d) => .prod a b :: peelLinearChain idx stopAt fuel d
      | some (.prod a b)  => [.prod a b]
      | none              => [.reg r]

theorem peelLinearChain_sound {idx : DagIndex} {stopAt : Nat → Bool}
    {regs : Nat → GoldilocksExt5} (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ (fuel r : Nat), (regs r).toModel = linTermsSum regs (peelLinearChain idx stopAt fuel r)
  | 0, r => by simp [peelLinearChain, LinTerm.evalModel]
  | fuel + 1, r => by
    unfold peelLinearChain
    split_ifs
    · simp [LinTerm.evalModel]
    · cases hp : peelFmaAdd idx r with
      | none => simp [LinTerm.evalModel]
      | some step =>
        cases step with
        | sum x y =>
          rw [linTermsSum_append, ← peelLinearChain_sound hs fuel x,
            ← peelLinearChain_sound hs fuel y]
          exact peelFmaAdd_toModel hp hs
        | fma a b d =>
          rw [linTermsSum_cons, ← peelLinearChain_sound hs fuel d]
          exact peelFmaAdd_toModel hp hs
        | prod a b =>
          rw [linTermsSum_cons, linTermsSum_nil, add_zero]
          exact peelFmaAdd_toModel hp hs

/-- Verify that register `r` computes `(regs baseReg)^k` (handles `k = 0`, `k = 1`, both operand
orders `(ta, tb)` at every multiplication, and copy gates). -/
def checkPow (idx : DagIndex) (baseReg : Nat) : Nat → Nat → Bool
  | 0, r => idx.literalThroughCopy r Goldilocks.one
  | 1, r => idx.reads r baseReg
  | k + 2, r =>
    match peelMul idx r with
    | none => false
    | some (a, b) =>
      (idx.reads a baseReg && checkPow idx baseReg (k + 1) b) ||
      (idx.reads b baseReg && checkPow idx baseReg (k + 1) a)

theorem checkPow_toModel {idx : DagIndex} {baseReg : Nat} {regs : Nat → GoldilocksExt5}
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ {k r : Nat}, checkPow idx baseReg k r = true →
      (regs r).toModel = (regs baseReg).toModel ^ k
  | 0, r, h => by
    rw [idx.literalThroughCopy_toModel h hs, gl_toZMod_one, map_one, pow_zero]
  | 1, r, h => by
    rw [idx.reads_toModel h hs, pow_one]
  | k + 2, r, h => by
    unfold checkPow at h
    cases hp : peelMul idx r with
    | none => simp [hp] at h
    | some ab =>
      rcases ab with ⟨a, b⟩
      simp only [hp, Bool.or_eq_true, Bool.and_eq_true] at h
      rw [peelMul_toModel hp hs]
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [idx.reads_toModel ha hs, checkPow_toModel hs hb, ← pow_succ']
      · rw [idx.reads_toModel hb hs, checkPow_toModel hs ha, ← pow_succ]

theorem checkPow_sound {idx : DagIndex} {baseReg k r : Nat} {regs : Nat → GoldilocksExt5}
    (h : checkPow idx baseReg k r = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    regs r = powExt5 (regs baseReg) k := by
  apply toModel_injective
  rw [checkPow_toModel hs h, toModel_powExt5]

/-- Linear-time power-chain verifier helper starting from a pre-verified `prev` register. -/
def checkPowChainFrom (idx : DagIndex) (baseReg : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | prev, r :: rs => checkMulPair idx baseReg prev r && checkPowChainFrom idx baseReg r rs

private theorem checkPowChainFrom_toModel {idx : DagIndex} {baseReg : Nat}
    {regs : Nat → GoldilocksExt5} (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ (rs : List Nat) (prev k : Nat),
      (regs prev).toModel = (regs baseReg).toModel ^ k →
      checkPowChainFrom idx baseReg prev rs = true →
      ∀ (i : Nat) (hi : i < rs.length),
        (regs rs[i]).toModel = (regs baseReg).toModel ^ (k + i + 1)
  | [], _, _, _, _, i, hi => by cases hi
  | r :: rs, prev, k, hprev, h, i, hi => by
    unfold checkPowChainFrom at h
    obtain ⟨hstep, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hr : (regs r).toModel = (regs baseReg).toModel ^ (k + 1) := by
      rw [checkMulPair_toModel hstep hs, hprev, ← pow_succ']
    cases i with
    | zero => simpa using hr
    | succ j =>
      have hj := checkPowChainFrom_toModel hs rs r (k + 1) hr hrest j (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj

/-- O(n) verifier for a positive power chain `[r_1, r_2, ..., r_n]` where `r_i = baseReg^(i+1)`. -/
def checkPowChain (idx : DagIndex) (baseReg : Nat) : List Nat → Bool
  | [] => true
  | r1 :: rs => idx.reads r1 baseReg && checkPowChainFrom idx baseReg r1 rs

theorem checkPowChain_toModel {idx : DagIndex} {baseReg : Nat} {rs : List Nat}
    {regs : Nat → GoldilocksExt5}
    (h : checkPowChain idx baseReg rs = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ (i : Nat) (hi : i < rs.length),
      (regs rs[i]).toModel = (regs baseReg).toModel ^ (i + 1) := by
  cases rs with
  | nil => intro i hi; cases hi
  | cons r1 rs =>
    unfold checkPowChain at h
    obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hr1 : (regs r1).toModel = (regs baseReg).toModel ^ 1 := by
      rw [idx.reads_toModel h1 hs, pow_one]
    intro i hi
    cases i with
    | zero => simpa using hr1
    | succ j =>
      have hj := checkPowChainFrom_toModel hs rs r1 1 hr1 hrest j (by simpa using hi)
      simpa [Nat.add_comm, Nat.add_left_comm] using hj

/-- O(n) verifier for a 0-based power chain `[r_0, r_1, ..., r_{n-1}]` where `r_i = baseReg^i`. -/
def checkPowChainZero (idx : DagIndex) (baseReg : Nat) : List Nat → Bool
  | [] => true
  | r0 :: rs => idx.literalThroughCopy r0 Goldilocks.one && checkPowChain idx baseReg rs

theorem checkPowChainZero_toModel {idx : DagIndex} {baseReg : Nat} {rs : List Nat}
    {regs : Nat → GoldilocksExt5}
    (h : checkPowChainZero idx baseReg rs = true) (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ (i : Nat) (hi : i < rs.length),
      (regs rs[i]).toModel = (regs baseReg).toModel ^ i := by
  cases rs with
  | nil => intro i hi; cases hi
  | cons r0 rs =>
    unfold checkPowChainZero at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, pow_zero]
      rw [idx.literalThroughCopy_toModel h0 hs, gl_toZMod_one, map_one]
    | succ j =>
      exact checkPowChain_toModel hrest hs j (by simpa using hi)

/-! ### Power-Weighted Sum Peeler (`peelPowerSum`) & `foldResiduals` Bridge -/

/-- Exact `Fp5Model` mirror of `Ext5Air.foldResidualsGo` over a `List LinTerm`. -/
noncomputable def foldPowerSumGo (regs : Nat → GoldilocksExt5) (z : Fp5Model) :
    List LinTerm → Fp5Model → Fp5Model → Fp5Model
  | [], acc, _ => acc
  | t :: ts, acc, zp => foldPowerSumGo regs z ts (acc + zp * t.evalModel regs) (zp * z)

theorem foldPowerSumGo_append (regs : Nat → GoldilocksExt5) (z : Fp5Model) :
    ∀ (xs ys : List LinTerm) (acc zp : Fp5Model),
      foldPowerSumGo regs z (xs ++ ys) acc zp =
        foldPowerSumGo regs z ys (foldPowerSumGo regs z xs acc zp) (zp * z ^ xs.length)
  | [], ys, acc, zp => by simp [foldPowerSumGo]
  | t :: ts, ys, acc, zp => by
    simp only [List.cons_append, foldPowerSumGo, List.length_cons]
    rw [foldPowerSumGo_append regs z ts ys (acc + zp * t.evalModel regs) (zp * z),
      pow_succ', mul_assoc]

theorem foldPowerSumGo_eq_foldResidualsGo_toModel {regs : Nat → GoldilocksExt5}
    {zeta : GoldilocksExt5} :
    ∀ {terms : List LinTerm} {rs : List GoldilocksExt5} (acc zPow : GoldilocksExt5),
      terms.length = rs.length →
      (∀ (i : Nat) (h1 : i < terms.length) (h2 : i < rs.length),
        terms[i].evalModel regs = rs[i].toModel) →
      foldPowerSumGo regs zeta.toModel terms acc.toModel zPow.toModel =
        (foldResidualsGo zeta rs acc zPow).toModel
  | [], [], acc, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _ => by cases hlen
  | t :: ts, r :: rs, acc, zPow, hlen, heq => by
    have h0 : t.evalModel regs = r.toModel := heq 0 (by simp) (by simp)
    have hrest : ∀ (i : Nat) (h1 : i < ts.length) (h2 : i < rs.length),
        ts[i].evalModel regs = rs[i].toModel :=
      fun i h1 h2 => heq (i + 1) (by simpa using h1) (by simpa using h2)
    have hacc : acc.toModel + zPow.toModel * t.evalModel regs = (acc + zPow * r).toModel := by
      change acc.toModel + zPow.toModel * t.evalModel regs =
        (acc.add (zPow.mul r)).toModel
      rw [ext5_toModel_add, ext5_toModel_mul, h0]
    have hzp : zPow.toModel * zeta.toModel = (zPow * zeta).toModel := by
      change zPow.toModel * zeta.toModel = (zPow.mul zeta).toModel
      rw [ext5_toModel_mul]
    unfold foldPowerSumGo foldResidualsGo
    rw [hacc, hzp]
    exact foldPowerSumGo_eq_foldResidualsGo_toModel (acc + zPow * r) (zPow * zeta)
      (by simpa using hlen) hrest

theorem foldPowerSumGo_eq_foldResiduals_toModel {regs : Nat → GoldilocksExt5}
    {zeta : GoldilocksExt5} {terms : List LinTerm} {rs : List GoldilocksExt5}
    (hlen : terms.length = rs.length)
    (heq : ∀ (i : Nat) (h1 : i < terms.length) (h2 : i < rs.length),
      terms[i].evalModel regs = rs[i].toModel) :
    foldPowerSumGo regs zeta.toModel terms 0 1 = (foldResiduals zeta rs).toModel := by
  unfold foldResiduals
  have h := foldPowerSumGo_eq_foldResidualsGo_toModel (regs := regs) (zeta := zeta)
    GoldilocksExt5.zero GoldilocksExt5.one hlen heq
  rw [ext5_toModel_zero, ext5_toModel_one] at h
  exact h

/-- Extract `(zpowReg, exprReg)` from a `LinTerm` whose value is `baseReg * exprReg`
(in either operand order). -/
@[inline] private def extractBaseFactor (idx : DagIndex) (baseReg : Nat) (t : LinTerm) :
    Option (Nat × Nat) :=
  match t.toProd? idx with
  | none => none
  | some (a, b) =>
    if idx.reads a baseReg then some (a, b)
    else if idx.reads b baseReg then some (b, a)
    else none

private theorem extractBaseFactor_sound {idx : DagIndex} {baseReg z1 e1 : Nat} {t : LinTerm}
    {regs : Nat → GoldilocksExt5}
    (h : extractBaseFactor idx baseReg t = some (z1, e1))
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs z1).toModel = (regs baseReg).toModel ∧
    t.evalModel regs = (regs baseReg).toModel * (regs e1).toModel := by
  unfold extractBaseFactor at h
  cases hp : t.toProd? idx with
  | none => simp [hp] at h
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [hp] at h
    split at h
    · rename_i ha
      cases h
      have hza := idx.reads_toModel ha hs
      exact ⟨hza, (t.toProd?_sound hp hs).trans (by rw [hza])⟩
    · split at h
      · rename_i hb
        cases h
        have hzb := idx.reads_toModel hb hs
        exact ⟨hzb, (t.toProd?_sound hp hs).trans (by rw [hzb, mul_comm])⟩
      · cases h

/-- Match an unordered product pair `(a, b)` against `zpow = baseReg * zpowPrev`. -/
@[inline] private def matchNextPowPair (idx : DagIndex) (baseReg zpowPrev a b : Nat) :
    Option (Nat × Nat) :=
  if checkMulPair idx baseReg zpowPrev a then some (a, b)
  else if checkMulPair idx baseReg zpowPrev b then some (b, a)
  else none

private theorem matchNextPowPair_sound {idx : DagIndex} {baseReg zpowPrev a b zNext eNext : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : matchNextPowPair idx baseReg zpowPrev a b = some (zNext, eNext))
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs zNext).toModel = (regs baseReg).toModel * (regs zpowPrev).toModel ∧
    (regs a).toModel * (regs b).toModel = (regs zNext).toModel * (regs eNext).toModel := by
  unfold matchNextPowPair at h
  split at h
  · rename_i ha
    cases h
    exact ⟨checkMulPair_toModel ha hs, rfl⟩
  · split at h
    · rename_i hb
      cases h
      exact ⟨checkMulPair_toModel hb hs, mul_comm _ _⟩
    · cases h

/-- Recursive O(n) peeler for a power-weighted sum of `rem + 1` terms (`rem ≥ 1`):
returns `(zpow_rem, revTerms)` where `revTerms.length = rem + 1` and `revTerms.reverse` holds
`[t_0, t_1, ..., t_rem]`. Handles step-1 left/right FMA fusion, fused vs. unfused products,
and operand swaps at every step. -/
private def peelPowerSumGo (idx : DagIndex) (baseReg : Nat) :
    Nat → Nat → Option (Nat × List LinTerm)
  | 0, _ => none
  | 1, r =>
    match peelAddPair idx r with
    | none => none
    | some (t1, t2) =>
      match extractBaseFactor idx baseReg t1 with
      | some (z1, e1) => some (z1, [.reg e1, t2])
      | none =>
        match extractBaseFactor idx baseReg t2 with
        | some (z1, e1) => some (z1, [.reg e1, t1])
        | none => none
  | k + 2, r =>
    match peelFmaAdd idx r with
    | some (.fma a b d) =>
      match peelPowerSumGo idx baseReg (k + 1) d with
      | none => none
      | some (zPrev, revTerms) =>
        match matchNextPowPair idx baseReg zPrev a b with
        | none => none
        | some (zNext, eNext) => some (zNext, .reg eNext :: revTerms)
    | some (.sum x y) =>
      let trySplit (prodReg accReg : Nat) : Option (Nat × List LinTerm) :=
        match peelMul idx prodReg with
        | none => none
        | some (a, b) =>
          match peelPowerSumGo idx baseReg (k + 1) accReg with
          | none => none
          | some (zPrev, revTerms) =>
            match matchNextPowPair idx baseReg zPrev a b with
            | none => none
            | some (zNext, eNext) => some (zNext, .reg eNext :: revTerms)
      match trySplit x y with
      | some res => some res
      | none => trySplit y x
    | _ => none

private theorem peelPowerSumGo_sound {idx : DagIndex} {baseReg : Nat}
    {regs : Nat → GoldilocksExt5} (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∀ {rem r zLast : Nat} {revTerms : List LinTerm},
      peelPowerSumGo idx baseReg rem r = some (zLast, revTerms) →
      revTerms.length = rem + 1 ∧
      (regs zLast).toModel = (regs baseReg).toModel ^ rem ∧
      (regs r).toModel = foldPowerSumGo regs (regs baseReg).toModel revTerms.reverse 0 1
  | 0, _, _, _, h => by cases h
  | 1, r, zLast, revTerms, h => by
    unfold peelPowerSumGo at h
    cases hp : peelAddPair idx r with
    | none => simp [hp] at h
    | some t12 =>
      rcases t12 with ⟨t1, t2⟩
      simp only [hp] at h
      have hadd := peelAddPair_toModel hp hs
      cases he1 : extractBaseFactor idx baseReg t1 with
      | some ze =>
        rcases ze with ⟨z1, e1⟩
        simp only [he1, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hz1, ht1⟩ := extractBaseFactor_sound he1 hs
        refine ⟨rfl, by rw [hz1, pow_one], ?_⟩
        change (regs r).toModel =
          foldPowerSumGo regs (regs baseReg).toModel [t2, .reg e1] 0 1
        simp only [foldPowerSumGo, LinTerm.evalModel_reg]
        rw [hadd, ht1]; ring
      | none =>
        simp only [he1] at h
        cases he2 : extractBaseFactor idx baseReg t2 with
        | none => simp [he2] at h
        | some ze =>
          rcases ze with ⟨z1, e1⟩
          simp only [he2, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hz1, ht2⟩ := extractBaseFactor_sound he2 hs
          refine ⟨rfl, by rw [hz1, pow_one], ?_⟩
          change (regs r).toModel =
            foldPowerSumGo regs (regs baseReg).toModel [t1, .reg e1] 0 1
          simp only [foldPowerSumGo, LinTerm.evalModel_reg]
          rw [hadd, ht2]; ring
  | k + 2, r, zLast, revTerms, h => by
    unfold peelPowerSumGo at h
    have finish_step : ∀ {a b d zPrev eNext : Nat} {prevRev : List LinTerm},
        (regs r).toModel = (regs a).toModel * (regs b).toModel + (regs d).toModel →
        peelPowerSumGo idx baseReg (k + 1) d = some (zPrev, prevRev) →
        matchNextPowPair idx baseReg zPrev a b = some (zLast, eNext) →
        revTerms = .reg eNext :: prevRev →
        revTerms.length = k + 2 + 1 ∧
        (regs zLast).toModel = (regs baseReg).toModel ^ (k + 2) ∧
        (regs r).toModel = foldPowerSumGo regs (regs baseReg).toModel revTerms.reverse 0 1 := by
      intro a b d zPrev eNext prevRev hdecomp hrec hm hrev
      obtain ⟨hlen, hzPrev, hd⟩ := peelPowerSumGo_sound hs hrec
      obtain ⟨hzNext, hab⟩ := matchNextPowPair_sound hm hs
      subst hrev
      have hzPow : (regs zLast).toModel = (regs baseReg).toModel ^ (k + 2) := by
        rw [hzNext, hzPrev, ← pow_succ']
      refine ⟨by simp [hlen], hzPow, ?_⟩
      rw [List.reverse_cons, foldPowerSumGo_append, List.length_reverse, hlen]
      simp only [foldPowerSumGo, LinTerm.evalModel, one_mul]
      rw [← hd, hdecomp, hab, hzPow]; ring
    cases hf : peelFmaAdd idx r with
    | none => simp [hf] at h
    | some step =>
      cases step with
      | prod _ _ => simp [hf] at h
      | fma a b d =>
        simp only [hf] at h
        cases hrec : peelPowerSumGo idx baseReg (k + 1) d with
        | none => simp [hrec] at h
        | some pr =>
          rcases pr with ⟨zPrev, prevRev⟩
          simp only [hrec] at h
          cases hm : matchNextPowPair idx baseReg zPrev a b with
          | none => simp [hm] at h
          | some ze =>
            rcases ze with ⟨zN, eN⟩
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact finish_step (peelFmaAdd_toModel hf hs) hrec hm rfl
      | sum x y =>
        simp only [hf] at h
        have hsum : (regs r).toModel = (regs x).toModel + (regs y).toModel :=
          peelFmaAdd_toModel hf hs
        have step_sum : ∀ {pReg aReg : Nat},
            (regs r).toModel = (regs pReg).toModel + (regs aReg).toModel →
            (match peelMul idx pReg with
             | none => none
             | some (a, b) =>
               match peelPowerSumGo idx baseReg (k + 1) aReg with
               | none => none
               | some (zPrev, prevRev) =>
                 match matchNextPowPair idx baseReg zPrev a b with
                 | none => none
                 | some (zNext, eNext) => some (zNext, .reg eNext :: prevRev)) =
              some (zLast, revTerms) →
            revTerms.length = k + 2 + 1 ∧
            (regs zLast).toModel = (regs baseReg).toModel ^ (k + 2) ∧
            (regs r).toModel = foldPowerSumGo regs (regs baseReg).toModel revTerms.reverse 0 1 := by
          intro pReg aReg hrsum htry
          cases hpm : peelMul idx pReg with
          | none => simp [hpm] at htry
          | some ab =>
            rcases ab with ⟨a, b⟩
            simp only [hpm] at htry
            cases hrec : peelPowerSumGo idx baseReg (k + 1) aReg with
            | none => simp [hrec] at htry
            | some pr =>
              rcases pr with ⟨zPrev, prevRev⟩
              simp only [hrec] at htry
              cases hm : matchNextPowPair idx baseReg zPrev a b with
              | none => simp [hm] at htry
              | some ze =>
                rcases ze with ⟨zN, eN⟩
                simp only [hm, Option.some.injEq, Prod.mk.injEq] at htry
                rcases htry with ⟨rfl, rfl⟩
                have hdecomp : (regs r).toModel =
                    (regs a).toModel * (regs b).toModel + (regs aReg).toModel := by
                  rw [hrsum, peelMul_toModel hpm hs]
                exact finish_step hdecomp hrec hm rfl
        split at h
        · rename_i res h1
          cases h
          exact step_sum hsum h1
        · exact step_sum (hsum.trans (add_comm _ _)) h

/-- O(n) peeler for a power-weighted sum `∑_{i=0}^{n-1} (regs baseReg)^i * t_i`
(such as `foldResiduals zeta res` or `shiftBatchInitialClaim` over `gammaSh`). -/
def peelPowerSum (idx : DagIndex) (baseReg : Nat) : Nat → Nat → Option (List LinTerm)
  | 0, r => if idx.literalThroughCopy r Goldilocks.zero then some [] else none
  | 1, r => some [.reg r]
  | k + 2, r =>
    match peelPowerSumGo idx baseReg (k + 1) r with
    | none => none
    | some (_, revTerms) => some revTerms.reverse

theorem peelPowerSum_sound {idx : DagIndex} {baseReg n r : Nat} {terms : List LinTerm}
    {regs : Nat → GoldilocksExt5}
    (h : peelPowerSum idx baseReg n r = some terms)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    terms.length = n ∧
    (regs r).toModel = foldPowerSumGo regs (regs baseReg).toModel terms 0 1 := by
  cases n with
  | zero =>
    simp only [peelPowerSum] at h
    split_ifs at h with hz
    cases h
    refine ⟨rfl, ?_⟩
    rw [idx.literalThroughCopy_toModel hz hs, gl_toZMod_zero, map_zero]
    rfl
  | succ m =>
    cases m with
    | zero =>
      unfold peelPowerSum at h
      cases h
      refine ⟨rfl, ?_⟩
      simp [foldPowerSumGo, LinTerm.evalModel]
    | succ k =>
      unfold peelPowerSum at h
      cases hg : peelPowerSumGo idx baseReg (k + 1) r with
      | none => simp [hg] at h
      | some zr =>
        rcases zr with ⟨zLast, revTerms⟩
        simp only [hg, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, _, heq⟩ := peelPowerSumGo_sound hs hg
        exact ⟨by simpa using hlen, heq⟩

/-- One-shot bridge from `peelPowerSum` directly to `Ext5Air.foldResiduals` in `GoldilocksExt5`. -/
theorem peelPowerSum_foldResiduals_sound {idx : DagIndex} {zetaReg r : Nat}
    {terms : List LinTerm} {rs : List GoldilocksExt5} {regs : Nat → GoldilocksExt5}
    (hpeel : peelPowerSum idx zetaReg rs.length r = some terms)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs)
    (hmatch : ∀ (i : Nat) (h1 : i < terms.length) (h2 : i < rs.length),
      terms[i].evalModel regs = rs[i].toModel) :
    regs r = foldResiduals (regs zetaReg) rs := by
  obtain ⟨hlen, heq⟩ := peelPowerSum_sound hpeel hs
  apply toModel_injective
  rw [heq, foldPowerSumGo_eq_foldResiduals_toModel hlen hmatch]

/-! ## 6. Compile-Time API & Axiom Sanity Checks -/

section SanityTests

private def sanityCoreResiduals (inv2_32 inv2 inv256 : SPoly) (xHi : Array SPoly)
    (w : MacroRow SPoly) (sIn : ShiftIn SPoly) : List SPoly :=
  coreChipV2Residuals inv2_32 inv2 inv256 xHi w sIn

private def sanityWhirVerResiduals (inv2_32 inv2 inv256 : SPoly) (xHi : Array SPoly)
    (w : MacroRow SPoly) (sIn : ShiftIn SPoly) : List SPoly :=
  whirVerAirResiduals inv2_32 inv2 inv256 xHi w sIn

private def sanityDag : Array DagEntry := #[
  .const 10 Goldilocks.zero,
  .const 11 Goldilocks.one,
  .const 12 (Goldilocks.ofNat 18446744069414584320), -- -1
  -- eqBit(0, 1) at reg 22: (1 - r0)*(1 - r1) + r0*r1
  .ops ⟨12, 0, 11, 20⟩ ⟨12, 1, 11, 21⟩,
  .ops ⟨20, 21, 10, 23⟩ ⟨0, 1, 23, 22⟩,
  -- power chain zeta = reg 5: z^2 at 24, z^3 at 25
  .ops ⟨5, 5, 10, 24⟩ ⟨24, 5, 10, 25⟩,
  -- power sum of 3 terms: (0*1) + zeta*2 + zeta^2*3, with step-1 left fusion (0*1) fused!
  .ops ⟨5, 2, 10, 26⟩ ⟨0, 1, 26, 27⟩,
  .ops ⟨24, 3, 27, 28⟩ ⟨11, 28, 10, 29⟩,
  -- inversion gate: reg 30 = (reg 4)^{-1}
  .ops ⟨4, 0, dagInvSentinel, 30⟩ ⟨11, 30, 10, 31⟩
]

#guard checkEqEval (DagIndex.build sanityDag) 0 1 1 22 == true
#guard checkPowChain (DagIndex.build sanityDag) 5 [5, 24, 25] == true
#guard (DagIndex.build sanityDag).inv 30 == some 4
#guard (peelPowerSum (DagIndex.build sanityDag) 5 3 29).isSome == true
#guard (peelLinearChain (DagIndex.build sanityDag) (fun _ => false) 8 29).length == 3

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.DagIndex.inv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DagIndex.inv_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.SPoly.eval_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SPoly.eval_mul

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.SPoly.eval_fieldOfNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SPoly.eval_fieldOfNat

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.evalDagSPoly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalDagSPoly_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.evalDagSPolyMany_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalDagSPolyMany_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkDagSPolyEqList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkDagSPolyEqList_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkEqEval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEqEval_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkEqEvalAny_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEqEvalAny_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.peelLinearChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peelLinearChain_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkPowChain_toModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPowChain_toModel

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.peelPowerSum_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peelPowerSum_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.peelPowerSum_foldResiduals_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peelPowerSum_foldResiduals_sound

end SanityTests

end Cryptix.CertiWHIR.Exec.DagCheck
