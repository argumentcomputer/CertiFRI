import CryptixProofs.CertiWHIR.Qrom.WhirOracle

/-!
# Round-0 Coset Domain Hierarchy, Odd-Char 3-Step Folding Reconstruction & Deterministic DB Extraction (`P0-1.B`)

Builds the algebraic and Merkle-extraction bridge between `WhirXof` and `WhirQrom`:

1. **`bitRev` injectivity, `powBase` refinement, and the 3-level Round-0 coset hierarchy**
   `D₀ → D₁ → D₂ → D₃` (sizes `2^logDom, 2^(logDom-1), 2^(logDom-2), 2^(logDom-3) = 2^logLeaves`)
   matching executable `cosetLeafPoint` and `cosetLeafPoints xLeaf 3` bit-for-bit.
2. **Odd-characteristic polynomial folding (`foldPoly`, `unfoldPoly`)** with exact
   hypercube-table alignment `polyTable m (foldPoly α P) = foldFirst α (polyTable (m + 1) P)`,
   exact 1-step line-MCA backwards reconstruction (`whir_line_fold_reconstruct`), and
   exact 3-step backwards reconstruction (`whir_three_fold_reconstruct`) matching executable
   `foldCosetLeaf_three_steps_refines`!
3. **Canonical finite Johnson lists (`singleJohnsonList`, `tupleJohnsonList`)** bounded by
   `johnsonListBound` via `card_close_le_johnson` / `card_correlatedTuples_le_johnson`.
4. **Deterministic DB column & Round-1 word extraction (`dbExtractTransCols`, `dbExtractZkCols`,
   `dbExtractRound1Word`, `dbRound1JohnsonList`)** with exact invariance under fresh inserts
   `u 0 ∉ dbTouchedDigests D` and exact agreement with accepted `prunedMmcs` openings!
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. `bitRev` Injectivity, `powBase`, and 3-Level Round-0 Coset Domain -/

private theorem bitRev_go_eq (rem acc val : ℕ) :
    bitRev.go rem acc val = acc * 2 ^ rem + bitRev.go rem 0 val := by
  induction rem generalizing acc val with
  | zero => simp [bitRev.go]
  | succ r ih =>
    unfold bitRev.go
    have hshift : ∀ a b : ℕ, ((a <<< 1) ||| (b &&& 1)) = 2 * a + b % 2 := fun a b => by
      rw [Nat.shiftLeft_eq, Nat.and_one_is_mod]
      have hmod : b % 2 < 2 := Nat.mod_lt b (by decide)
      have hmul : a * 2 ^ 1 = 2 * a := by ring
      rw [hmul]
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · rw [h0, Nat.or_zero, add_zero]
      · rw [h1]
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_zero]
          have h2 : (2 * a) % 2 = 0 := by omega
          have h21 : (2 * a + 1) % 2 = 1 := by omega
          simp [h2, h21]
        | succ k =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have h1d : (1 : ℕ) / 2 = 0 := rfl
          have h2d : (2 * a) / 2 = a := by omega
          have h21d : (2 * a + 1) / 2 = a := by omega
          rw [h1d, h2d, h21d, Nat.zero_testBit, Bool.or_false]
    have h0 : ((0 <<< 1) ||| (val &&& 1)) = val % 2 := by
      rw [hshift]; omega
    rw [hshift, h0, ih, ih (val % 2)]
    ring

private theorem bitRev_go_lt (rem val : ℕ) : bitRev.go rem 0 val < 2 ^ rem := by
  induction rem generalizing val with
  | zero => simp [bitRev.go]
  | succ r ih =>
    unfold bitRev.go
    have h0 : ((0 <<< 1) ||| (val &&& 1)) = val % 2 := by
      rw [Nat.shiftLeft_eq, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one val with hv | hv <;> simp [hv]
    rw [h0, bitRev_go_eq]
    have hlt := ih (val >>> 1)
    have hmod : val % 2 ≤ 1 := by omega
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    nlinarith

/-- `bitRev n bits < 2 ^ bits`. -/
theorem bitRev_lt (n bits : ℕ) : bitRev n bits < 2 ^ bits :=
  bitRev_go_lt bits n

/-- `bitRev · bits` is injective on `[0, 2 ^ bits)`. -/
theorem bitRev_inj : ∀ {bits a b : ℕ}, a < 2 ^ bits → b < 2 ^ bits →
    bitRev a bits = bitRev b bits → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | r + 1, a, b, ha, hb, h => by
    unfold bitRev at h
    unfold bitRev.go at h
    have h0 : ∀ x : ℕ, ((0 <<< 1) ||| (x &&& 1)) = x % 2 := fun x => by
      rw [Nat.shiftLeft_eq, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx]
    rw [h0 a, h0 b, bitRev_go_eq r (a % 2), bitRev_go_eq r (b % 2)] at h
    have hra : bitRev.go r 0 (a >>> 1) < 2 ^ r := bitRev_go_lt r (a >>> 1)
    have hrb : bitRev.go r 0 (b >>> 1) < 2 ^ r := bitRev_go_lt r (b >>> 1)
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hmod : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
      · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · rw [ha0, hb0]
        · rw [ha0, hb1] at h; omega
      · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · rw [ha1, hb0] at h; omega
        · rw [ha1, hb1]
    have hrem : bitRev (a >>> 1) r = bitRev (b >>> 1) r := by
      unfold bitRev; rw [hmod] at h; omega
    have hshr : ∀ x : ℕ, x >>> 1 = x / 2 := fun x => by rw [Nat.shiftRight_eq_div_pow, pow_one]
    rw [hshr a, hshr b] at hrem
    have hdiv : a / 2 = b / 2 :=
      bitRev_inj (a := a / 2) (b := b / 2)
        (by rw [Nat.div_lt_iff_lt_mul two_pos]; simpa [pow_succ] using ha)
        (by rw [Nat.div_lt_iff_lt_mul two_pos]; simpa [pow_succ] using hb) hrem
    omega

private theorem fieldPowBits_toZMod (x : Goldilocks) :
    ∀ (bits n : ℕ), Goldilocks.toZMod (fieldPowBits x bits n) = (Goldilocks.toZMod x) ^ (n % 2 ^ bits)
  | 0, _ => by
    change Goldilocks.toZMod Goldilocks.one = _
    rw [pow_zero, Nat.mod_one, pow_zero]
    exact Goldilocks.toZMod_one
  | bits + 1, n => by
    unfold fieldPowBits
    have ih := fieldPowBits_toZMod x bits (n / 2)
    have hmod : n % 2 ^ (bits + 1) = 2 * ((n / 2) % 2 ^ bits) + n % 2 := by
      have h1 : n / 2 % 2 ^ bits = (n % (2 ^ bits * 2)) / 2 := by
        rw [Nat.mod_mul_left_div_self]
      have hpow : 2 ^ (bits + 1) = 2 ^ bits * 2 := by ring
      rw [hpow, h1]
      have := Nat.div_add_mod (n % (2 ^ bits * 2)) 2
      have hm2 : (n % (2 ^ bits * 2)) % 2 = n % 2 := Nat.mod_mod_of_dvd n ⟨2 ^ bits, by ring⟩
      omega
    split_ifs with hev
    · change Goldilocks.toZMod (fieldPowBits x bits (n / 2) * fieldPowBits x bits (n / 2)) = _
      rw [Goldilocks.toZMod_mul, ih, hmod, hev, add_zero, two_mul, pow_add]
    · have hodd : n % 2 = 1 := by omega
      change Goldilocks.toZMod ((fieldPowBits x bits (n / 2) * fieldPowBits x bits (n / 2)) * x) = _
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_mul, ih, hmod, hodd, two_mul, pow_add, pow_add,
        pow_one]

/-- Exact refinement of `Cryptix.CertiWHIR.powBase` in `GoldilocksField`. -/
theorem powBase_toZMod (x : Goldilocks) (n : ℕ) :
    Goldilocks.toZMod (powBase x n) = (Goldilocks.toZMod x) ^ n := by
  unfold powBase fieldPow
  rw [fieldPowBits_toZMod]
  have hlt : n < 2 ^ (Nat.log2 n + 1) := by
    by_cases h0 : n = 0
    · subst h0; decide
    · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
  rw [Nat.mod_eq_of_lt hlt]

/-- Squaring relation between Goldilocks two-adic roots of unity:
`ω_d ^ (2 ^ (d - k)) = ω_k` for `k ≤ d ≤ 32`. -/
theorem twoAdicGenerator_pow_two_pow : ∀ {k d : ℕ}, k ≤ d → d ≤ 32 →
    (Goldilocks.toZMod (Goldilocks.twoAdicGenerator d)) ^ (2 ^ (d - k)) =
      Goldilocks.toZMod (Goldilocks.twoAdicGenerator k) := by
  intro k d hkd
  obtain ⟨diff, rfl⟩ := Nat.exists_eq_add_of_le hkd
  clear hkd
  rw [Nat.add_sub_cancel_left]
  induction diff with
  | zero => intro _; simp
  | succ m ih =>
    intro hd
    have hsq : (Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + m + 1))) ^ 2 =
        Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + m)) :=
      goldilocks_twoAdicGenerator_sq (k + m) (by omega)
    rw [show k + (m + 1) = k + m + 1 by omega, pow_succ', pow_mul, hsq]
    exact ih (by omega)

/-- `ω_3 ^ 4 = -1` in `GoldilocksField` (since `ω_3` is a primitive 8th root of unity). -/
theorem omega3_pow4_eq_neg_one :
    (Goldilocks.toZMod (Goldilocks.twoAdicGenerator 3)) ^ 4 = (-1 : GoldilocksField) := by
  have hpr := goldilocks_twoAdicGenerator_isPrimitiveRoot 3 (by decide)
  set w := Goldilocks.toZMod (Goldilocks.twoAdicGenerator 3)
  have h8 : w ^ 8 = 1 := hpr.pow_eq_one
  have h4ne : w ^ 4 ≠ 1 := by
    intro h4
    have hdvd := hpr.dvd_of_pow_eq_one 4 h4
    omega
  have hsq : (w ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h8
  have hfac : (w ^ 4 - 1) * (w ^ 4 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact absurd (sub_eq_zero.mp hsub) h4ne
  · exact eq_neg_of_add_eq_zero_left hadd

/-- Base coset leaf starting point `g * ω_d^(bitRev idx logLeaves)` in `Goldilocks`. -/
def cosetLeafBasePt (logDom logLeaves idx : ℕ) : Goldilocks :=
  Goldilocks.generator.mul (powBase (Goldilocks.twoAdicGenerator logDom) (bitRev idx logLeaves))

theorem cosetLeafPoint_eq_some {logDom logLeaves idx : ℕ}
    (h1 : logLeaves ≤ logDom) (h2 : logDom ≤ 32) (h3 : idx < 2 ^ logLeaves) :
    cosetLeafPoint logDom logLeaves idx = some (cosetLeafBasePt logDom logLeaves idx) := by
  unfold cosetLeafPoint cosetLeafBasePt
  have hta : TwoAdicOps.twoAdicity Goldilocks = 32 := rfl
  have hb1 : (logLeaves > logDom || logDom > TwoAdicOps.twoAdicity Goldilocks) = false := by
    rw [hta]; simp [show ¬ logLeaves > logDom by omega, show ¬ logDom > 32 by omega]
  have hb2 : ¬ idx ≥ 2 ^ logLeaves := by omega
  simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2]

/-- Level-0 coset domain point at `(leafIdx, lane u)` in `Fp5Model`. -/
def cosetDom0Pt (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) (u : Fin 8) : Fp5Model :=
  Fp5Model.embedHom (Goldilocks.toZMod
    ((cosetLeafBasePt logDom logLeaves idx.val).mul
      (powBase (Goldilocks.twoAdicGenerator 3) (bitRev u.val 3))))

/-- Level-1 coset domain point (`x^2` for even lanes `2*j`). -/
noncomputable def cosetDom1Pt (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) (j : Fin 4) : Fp5Model :=
  (cosetDom0Pt logDom logLeaves idx ⟨2 * j.val, by omega⟩) ^ 2

/-- Level-2 coset domain point (`x^4` for `j = 0, 1`). -/
noncomputable def cosetDom2Pt (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) (j : Fin 2) : Fp5Model :=
  (cosetDom1Pt logDom logLeaves idx ⟨2 * j.val, by omega⟩) ^ 2

/-- Level-3 coset domain point (`xLeaf^8`). -/
noncomputable def cosetDom3Pt (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) : Fp5Model :=
  (cosetDom2Pt logDom logLeaves idx 0) ^ 2

private theorem cosetDom0Pt_pow_form {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (u : Fin 8) :
    cosetDom0Pt logDom logLeaves idx u =
      Fp5Model.embedHom (Goldilocks.toZMod Goldilocks.generator *
        (Goldilocks.toZMod (Goldilocks.twoAdicGenerator logDom)) ^
          (bitRev idx.val logLeaves + 2 ^ logLeaves * bitRev u.val 3)) := by
  unfold cosetDom0Pt cosetLeafBasePt
  rw [goldilocks_toZMod_mul_eq, goldilocks_toZMod_mul_eq, powBase_toZMod, powBase_toZMod]
  have hsub : logDom - 3 = logLeaves := by omega
  have hgen := twoAdicGenerator_pow_two_pow (k := 3) (d := logDom) (by omega) h32
  rw [hsub] at hgen
  rw [← hgen, ← pow_mul, mul_assoc, ← pow_add]

theorem cosetDom0Pt_ne_zero {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (u : Fin 8) :
    cosetDom0Pt logDom logLeaves idx u ≠ 0 := by
  rw [cosetDom0Pt_pow_form hdom h32]
  intro h
  have hb := Fp5Model.embedHom_injective (h.trans (map_zero Fp5Model.embedHom).symm)
  have hω : Goldilocks.toZMod (Goldilocks.twoAdicGenerator logDom) ≠ 0 :=
    (goldilocks_twoAdicGenerator_isPrimitiveRoot logDom h32).ne_zero (Nat.two_pow_pos _).ne'
  exact mul_ne_zero goldilocks_cosetShift_ne_zero (pow_ne_zero _ hω) hb

theorem cosetDom1Pt_ne_zero {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (j : Fin 4) :
    cosetDom1Pt logDom logLeaves idx j ≠ 0 :=
  pow_ne_zero 2 (cosetDom0Pt_ne_zero hdom h32 idx _)

theorem cosetDom2Pt_ne_zero {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (j : Fin 2) :
    cosetDom2Pt logDom logLeaves idx j ≠ 0 :=
  pow_ne_zero 2 (cosetDom1Pt_ne_zero hdom h32 idx _)

theorem cosetDom3Pt_ne_zero {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) :
    cosetDom3Pt logDom logLeaves idx ≠ 0 :=
  pow_ne_zero 2 (cosetDom2Pt_ne_zero hdom h32 idx 0)

theorem cosetDom3Pt_eq_base_pow8 (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) :
    cosetDom3Pt logDom logLeaves idx =
      (Fp5Model.embedHom (Goldilocks.toZMod (cosetLeafBasePt logDom logLeaves idx.val))) ^ 8 := by
  unfold cosetDom3Pt cosetDom2Pt cosetDom1Pt cosetDom0Pt
  have h0 : bitRev 0 3 = 0 := rfl
  simp only [Fin.val_zero, mul_zero, h0, goldilocks_toZMod_mul_eq, powBase_toZMod, pow_zero, mul_one]
  ring

/-- Injectivity of `cosetDom0Pt` on `Fin (2 ^ logLeaves) × Fin 8` when `logDom = logLeaves + 3 ≤ 32`. -/
theorem cosetDom0Pt_inj {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    Function.Injective (fun p : Fin (2 ^ logLeaves) × Fin 8 =>
      cosetDom0Pt logDom logLeaves p.1 p.2) := by
  rintro ⟨i1, u1⟩ ⟨i2, u2⟩ h
  dsimp only at h
  rw [cosetDom0Pt_pow_form hdom h32, cosetDom0Pt_pow_form hdom h32] at h
  have hb := mul_left_cancel₀ goldilocks_cosetShift_ne_zero (Fp5Model.embedHom_injective h)
  have hpr := goldilocks_twoAdicGenerator_isPrimitiveRoot logDom h32
  have he1 : bitRev i1.val logLeaves + 2 ^ logLeaves * bitRev u1.val 3 < 2 ^ logDom := by
    have ha := bitRev_lt i1.val logLeaves
    have hu := bitRev_lt u1.val 3
    rw [hdom, pow_add]; nlinarith
  have he2 : bitRev i2.val logLeaves + 2 ^ logLeaves * bitRev u2.val 3 < 2 ^ logDom := by
    have ha := bitRev_lt i2.val logLeaves
    have hu := bitRev_lt u2.val 3
    rw [hdom, pow_add]; nlinarith
  have heq : bitRev i1.val logLeaves + 2 ^ logLeaves * bitRev u1.val 3 =
      bitRev i2.val logLeaves + 2 ^ logLeaves * bitRev u2.val 3 :=
    hpr.pow_inj he1 he2 hb
  have hlt1 := bitRev_lt i1.val logLeaves
  have hlt2 := bitRev_lt i2.val logLeaves
  have hpos : 0 < 2 ^ logLeaves := Nat.two_pow_pos _
  have hmod : bitRev i1.val logLeaves = bitRev i2.val logLeaves := by
    have h1 := congrArg (· % 2 ^ logLeaves) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  have huEq : bitRev u1.val 3 = bitRev u2.val 3 := by
    rw [hmod] at heq; nlinarith
  exact Prod.ext (Fin.ext (bitRev_inj i1.isLt i2.isLt hmod))
    (Fin.ext (bitRev_inj u1.isLt u2.isLt huEq))

/-- Exact antipodal pairing at Level 0 (`u = 2*j` vs `u = 2*j + 1`). -/
theorem cosetDom0Pt_odd_eq_neg (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) (j : Fin 4) :
    cosetDom0Pt logDom logLeaves idx ⟨2 * j.val + 1, by omega⟩ =
      - cosetDom0Pt logDom logLeaves idx ⟨2 * j.val, by omega⟩ := by
  unfold cosetDom0Pt
  have hbr : bitRev (2 * j.val + 1) 3 = bitRev (2 * j.val) 3 + 4 := by
    fin_cases j <;> rfl
  rw [hbr, goldilocks_toZMod_mul_eq, goldilocks_toZMod_mul_eq, powBase_toZMod, powBase_toZMod,
    pow_add, omega3_pow4_eq_neg_one]
  rw [map_mul, map_mul, map_mul, map_neg, map_one]
  ring

/-- Exact antipodal pairing at Level 1 (`j = 2*k` vs `j = 2*k + 1`). -/
theorem cosetDom1Pt_odd_eq_neg (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) (k : Fin 2) :
    cosetDom1Pt logDom logLeaves idx ⟨2 * k.val + 1, by omega⟩ =
      - cosetDom1Pt logDom logLeaves idx ⟨2 * k.val, by omega⟩ := by
  unfold cosetDom1Pt cosetDom0Pt
  have hbr : 2 * bitRev (2 * (2 * k.val + 1)) 3 = 2 * bitRev (2 * (2 * k.val)) 3 + 4 := by
    fin_cases k <;> rfl
  set a := Fp5Model.embedHom (Goldilocks.toZMod (cosetLeafBasePt logDom logLeaves idx.val))
  set w := Goldilocks.toZMod (Goldilocks.twoAdicGenerator 3)
  have hsq : ∀ e : ℕ,
      (Fp5Model.embedHom (Goldilocks.toZMod
        ((cosetLeafBasePt logDom logLeaves idx.val).mul
          (powBase (Goldilocks.twoAdicGenerator 3) e)))) ^ 2 =
      a ^ 2 * Fp5Model.embedHom (w ^ (2 * e)) := fun e => by
    rw [goldilocks_toZMod_mul_eq, powBase_toZMod, map_mul, map_pow, map_pow, mul_pow, ← pow_mul,
      mul_comm e 2]
  rw [hsq, hsq, hbr, pow_add, omega3_pow4_eq_neg_one, map_mul, map_neg, map_one]
  ring

/-- Exact antipodal pairing at Level 2 (`j = 0` vs `j = 1`). -/
theorem cosetDom2Pt_one_eq_neg (logDom logLeaves : ℕ) (idx : Fin (2 ^ logLeaves)) :
    cosetDom2Pt logDom logLeaves idx 1 = - cosetDom2Pt logDom logLeaves idx 0 := by
  unfold cosetDom2Pt cosetDom1Pt cosetDom0Pt
  have hb0 : bitRev (2 * (2 * (0 : Fin 2).val)) 3 = 0 := rfl
  have hb1 : bitRev (2 * (2 * (1 : Fin 2).val)) 3 = 1 := rfl
  set a := Fp5Model.embedHom (Goldilocks.toZMod (cosetLeafBasePt logDom logLeaves idx.val))
  set w := Goldilocks.toZMod (Goldilocks.twoAdicGenerator 3)
  simp only [hb0, hb1, goldilocks_toZMod_mul_eq, powBase_toZMod, pow_zero, pow_one, mul_one,
    map_mul]
  have h1 : ((a * Fp5Model.embedHom w) ^ 2) ^ 2 = a ^ 4 * Fp5Model.embedHom (w ^ 4) := by
    rw [map_pow]; ring
  have h0 : (a ^ 2) ^ 2 = a ^ 4 := by ring
  rw [h1, h0, omega3_pow4_eq_neg_one, map_neg, map_one]
  ring

/-- Injectivity of `cosetDom1Pt`, `cosetDom2Pt`, and `cosetDom3Pt`. -/
theorem cosetDom1Pt_inj {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    Function.Injective (fun p : Fin (2 ^ logLeaves) × Fin 4 =>
      cosetDom1Pt logDom logLeaves p.1 p.2) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  change (cosetDom0Pt logDom logLeaves i1 ⟨2 * j1.val, by omega⟩) ^ 2 =
      (cosetDom0Pt logDom logLeaves i2 ⟨2 * j2.val, by omega⟩) ^ 2 at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with heq | hneg
  · have hp := @cosetDom0Pt_inj logDom logLeaves hdom h32
      (i1, ⟨2 * j1.val, by omega⟩) (i2, ⟨2 * j2.val, by omega⟩) heq
    have hi : i1 = i2 := congrArg Prod.fst hp
    have hj : 2 * j1.val = 2 * j2.val := congrArg (fun q => q.2.val) hp
    exact Prod.ext hi (Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos hj))
  · have hneg' : cosetDom0Pt logDom logLeaves i1 ⟨2 * j1.val, by omega⟩ =
        cosetDom0Pt logDom logLeaves i2 ⟨2 * j2.val + 1, by omega⟩ :=
      hneg.trans (cosetDom0Pt_odd_eq_neg logDom logLeaves i2 j2).symm
    have hp := @cosetDom0Pt_inj logDom logLeaves hdom h32
      (i1, ⟨2 * j1.val, by omega⟩) (i2, ⟨2 * j2.val + 1, by omega⟩) hneg'
    have hpar : 2 * j1.val = 2 * j2.val + 1 := congrArg (fun q => q.2.val) hp
    omega

theorem cosetDom2Pt_inj {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    Function.Injective (fun p : Fin (2 ^ logLeaves) × Fin 2 =>
      cosetDom2Pt logDom logLeaves p.1 p.2) := by
  rintro ⟨i1, k1⟩ ⟨i2, k2⟩ h
  change (cosetDom1Pt logDom logLeaves i1 ⟨2 * k1.val, by omega⟩) ^ 2 =
      (cosetDom1Pt logDom logLeaves i2 ⟨2 * k2.val, by omega⟩) ^ 2 at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with heq | hneg
  · have hp := @cosetDom1Pt_inj logDom logLeaves hdom h32
      (i1, ⟨2 * k1.val, by omega⟩) (i2, ⟨2 * k2.val, by omega⟩) heq
    have hi : i1 = i2 := congrArg Prod.fst hp
    have hk : 2 * k1.val = 2 * k2.val := congrArg (fun q => q.2.val) hp
    exact Prod.ext hi (Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos hk))
  · have hneg' : cosetDom1Pt logDom logLeaves i1 ⟨2 * k1.val, by omega⟩ =
        cosetDom1Pt logDom logLeaves i2 ⟨2 * k2.val + 1, by omega⟩ :=
      hneg.trans (cosetDom1Pt_odd_eq_neg logDom logLeaves i2 k2).symm
    have hp := @cosetDom1Pt_inj logDom logLeaves hdom h32
      (i1, ⟨2 * k1.val, by omega⟩) (i2, ⟨2 * k2.val + 1, by omega⟩) hneg'
    have hpar : 2 * k1.val = 2 * k2.val + 1 := congrArg (fun q => q.2.val) hp
    omega

theorem cosetDom3Pt_inj {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    Function.Injective (cosetDom3Pt logDom logLeaves) := by
  intro i1 i2 h
  change (cosetDom2Pt logDom logLeaves i1 0) ^ 2 = (cosetDom2Pt logDom logLeaves i2 0) ^ 2 at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with heq | hneg
  · exact congrArg Prod.fst (@cosetDom2Pt_inj logDom logLeaves hdom h32 (i1, 0) (i2, 0) heq)
  · have hneg' : cosetDom2Pt logDom logLeaves i1 0 = cosetDom2Pt logDom logLeaves i2 1 :=
      hneg.trans (cosetDom2Pt_one_eq_neg logDom logLeaves i2).symm
    have hp := @cosetDom2Pt_inj logDom logLeaves hdom h32 (i1, 0) (i2, 1) hneg'
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd hp
    cases h01

/-- The 4 coset domains `D₀, D₁, D₂, D₃ ⊆ Fp5Model`. -/
noncomputable def cosetDom0 (logDom logLeaves : ℕ) : Finset Fp5Model :=
  Finset.univ.image fun p : Fin (2 ^ logLeaves) × Fin 8 => cosetDom0Pt logDom logLeaves p.1 p.2

noncomputable def cosetDom1 (logDom logLeaves : ℕ) : Finset Fp5Model :=
  Finset.univ.image fun p : Fin (2 ^ logLeaves) × Fin 4 => cosetDom1Pt logDom logLeaves p.1 p.2

noncomputable def cosetDom2 (logDom logLeaves : ℕ) : Finset Fp5Model :=
  Finset.univ.image fun p : Fin (2 ^ logLeaves) × Fin 2 => cosetDom2Pt logDom logLeaves p.1 p.2

noncomputable def cosetDom3 (logDom logLeaves : ℕ) : Finset Fp5Model :=
  Finset.univ.image (cosetDom3Pt logDom logLeaves)

theorem cosetDom0_card {logDom logLeaves : ℕ} (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    (cosetDom0 logDom logLeaves).card = 2 ^ logDom := by
  unfold cosetDom0
  rw [Finset.card_image_of_injective _ (cosetDom0Pt_inj hdom h32), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdom, pow_add]
  rfl

theorem cosetDom1_card {logDom logLeaves : ℕ} (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    (cosetDom1 logDom logLeaves).card = 2 ^ logDom / 2 := by
  unfold cosetDom1
  rw [Finset.card_image_of_injective _ (cosetDom1Pt_inj hdom h32), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdom, pow_add]
  have h8 : 2 ^ 3 = 4 * 2 := rfl
  rw [h8, ← mul_assoc, Nat.mul_div_cancel _ two_pos]

theorem cosetDom2_card {logDom logLeaves : ℕ} (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    (cosetDom2 logDom logLeaves).card = 2 ^ logDom / 4 := by
  unfold cosetDom2
  rw [Finset.card_image_of_injective _ (cosetDom2Pt_inj hdom h32), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdom, pow_add]
  have h8 : 2 ^ 3 = 2 * 4 := rfl
  rw [h8, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 4)]

theorem cosetDom3_card {logDom logLeaves : ℕ} (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32) :
    (cosetDom3 logDom logLeaves).card = 2 ^ logDom / 8 := by
  unfold cosetDom3
  rw [Finset.card_image_of_injective _ (cosetDom3Pt_inj hdom h32), Finset.card_univ,
    Fintype.card_fin, hdom, pow_add]
  have h8 : (2 : ℕ) ^ 3 = 8 := rfl
  rw [h8, Nat.mul_div_cancel _ (by decide : 0 < 8)]

/-- Exact alignment between `cosetLeafPoints (cosetLeafBasePt ...) 3` and `cosetDom0Pt`. -/
theorem cosetLeafPoints_eq_cosetDom0Pt (logDom logLeaves : ℕ)
    (idx : Fin (2 ^ logLeaves)) (u : Fin 8) :
    Fp5Model.embedHom (Goldilocks.toZMod
      ((cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[u.val]!)) =
    cosetDom0Pt logDom logLeaves idx u := by
  unfold cosetDom0Pt
  congr 1
  rw [cosetLeafPoints_three]
  set xL := cosetLeafBasePt logDom logLeaves idx.val
  set ω3 := Goldilocks.twoAdicGenerator 3
  have hget : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Goldilocks) (k : ℕ) (hk : k < 8),
      (#[a0, a1, a2, a3, a4, a5, a6, a7])[k]! = ([a0, a1, a2, a3, a4, a5, a6, a7])[k]'hk :=
    fun a0 a1 a2 a3 a4 a5 a6 a7 k hk => getElem!_pos #[a0, a1, a2, a3, a4, a5, a6, a7] k hk
  fin_cases u
  · rw [hget _ _ _ _ _ _ _ _ 0 (by decide)]
    have h0 : bitRev 0 3 = 0 := rfl
    simp only [List.getElem_cons_zero, h0, goldilocks_toZMod_mul_eq, powBase_toZMod, pow_zero, mul_one]
  · rw [hget _ _ _ _ _ _ _ _ 1 (by decide)]; rfl
  · rw [hget _ _ _ _ _ _ _ _ 2 (by decide)]; rfl
  · rw [hget _ _ _ _ _ _ _ _ 3 (by decide)]; rfl
  · rw [hget _ _ _ _ _ _ _ _ 4 (by decide)]; rfl
  · rw [hget _ _ _ _ _ _ _ _ 5 (by decide)]; rfl
  · rw [hget _ _ _ _ _ _ _ _ 6 (by decide)]; rfl
  · rw [hget _ _ _ _ _ _ _ _ 7 (by decide)]; rfl

/-! ## 2. Odd-Characteristic Polynomial Folding & 3-Step Backwards MCA Reconstruction -/

/-- Even-indexed part of a polynomial: `(polyEven P).coeff i = P.coeff (2 * i)`. -/
noncomputable def polyEven (P : Fp5Model[X]) : Fp5Model[X] :=
  ∑ i ∈ Finset.range (P.natDegree / 2 + 1), Polynomial.C (P.coeff (2 * i)) * Polynomial.X ^ i

/-- Odd-indexed part of a polynomial: `(polyOdd P).coeff i = P.coeff (2 * i + 1)`. -/
noncomputable def polyOdd (P : Fp5Model[X]) : Fp5Model[X] :=
  ∑ i ∈ Finset.range (P.natDegree / 2 + 1), Polynomial.C (P.coeff (2 * i + 1)) * Polynomial.X ^ i

theorem coeff_polyEven (P : Fp5Model[X]) (i : ℕ) : (polyEven P).coeff i = P.coeff (2 * i) := by
  unfold polyEven
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hi : i ∈ Finset.range (P.natDegree / 2 + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_range] at hi
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j hj
      simp only [Finset.mem_range] at hi hj
      have hne : i ≠ j := by omega
      simp [hne]

theorem coeff_polyOdd (P : Fp5Model[X]) (i : ℕ) : (polyOdd P).coeff i = P.coeff (2 * i + 1) := by
  unfold polyOdd
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hi : i ∈ Finset.range (P.natDegree / 2 + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_range] at hi
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j hj
      simp only [Finset.mem_range] at hi hj
      have hne : i ≠ j := by omega
      simp [hne]

/-- Odd-characteristic univariate polynomial fold: `(1 - α) * P_even + α * P_odd`. -/
noncomputable def foldPoly (α : Fp5Model) (P : Fp5Model[X]) : Fp5Model[X] :=
  Polynomial.C (1 - α) * polyEven P + Polynomial.C α * polyOdd P

theorem coeff_foldPoly (α : Fp5Model) (P : Fp5Model[X]) (i : ℕ) :
    (foldPoly α P).coeff i = (1 - α) * P.coeff (2 * i) + α * P.coeff (2 * i + 1) := by
  unfold foldPoly
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_polyEven, coeff_polyOdd]

theorem degree_foldPoly_lt {d : ℕ} (α : Fp5Model) {P : Fp5Model[X]} (hP : P.degree < (2 * d : ℕ)) :
    (foldPoly α P).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hP ⊢
  intro i hi
  rw [coeff_foldPoly, hP (2 * i) (by omega), hP (2 * i + 1) (by omega)]
  ring

/-- Reconstruct a degree-`< 2 * d` polynomial from `(Q0, Q1)` of degree `< d`:
`unfoldPoly Q0 Q1 = Q0(X^2) + X * Q1(X^2)`. -/
noncomputable def unfoldPoly (Q0 Q1 : Fp5Model[X]) : Fp5Model[X] :=
  Q0.comp (Polynomial.X ^ 2) + Polynomial.X * Q1.comp (Polynomial.X ^ 2)

theorem unfoldPoly_eval (Q0 Q1 : Fp5Model[X]) (x : Fp5Model) :
    (unfoldPoly Q0 Q1).eval x = Q0.eval (x ^ 2) + x * Q1.eval (x ^ 2) := by
  unfold unfoldPoly
  simp [Polynomial.eval_comp]

private theorem coeff_comp_X_sq (Q : Fp5Model[X]) (k : ℕ) :
    (Q.comp (Polynomial.X ^ 2)).coeff k = if k % 2 = 0 then Q.coeff (k / 2) else 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  have hpt : ∀ j ∈ Q.support,
      (Polynomial.C (Q.coeff j) * (Polynomial.X ^ 2) ^ j).coeff k =
        if k = 2 * j then Q.coeff j else 0 := fun j _ => by
    rw [← pow_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hpt]
  by_cases hev : k % 2 = 0
  · rw [ite_eq_left hev]
    by_cases hm : k / 2 ∈ Q.support
    · rw [Finset.sum_eq_single (k / 2)]
      · rw [ite_eq_left (show k = 2 * (k / 2) by omega)]
      · intro j _ hne; rw [ite_eq_right (show k ≠ 2 * j by omega)]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.notMem_support_iff.mp hm).symm
      · intro j hj
        have hne : k ≠ 2 * j := by
          intro he; apply hm; convert hj using 1; omega
        rw [ite_eq_right hne]
  · rw [ite_eq_right hev, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (show k ≠ 2 * j by omega)]

theorem coeff_unfoldPoly_even (Q0 Q1 : Fp5Model[X]) (i : ℕ) :
    (unfoldPoly Q0 Q1).coeff (2 * i) = Q0.coeff i := by
  unfold unfoldPoly
  rw [coeff_add, coeff_comp_X_sq Q0 (2 * i)]
  simp only [show (2 * i) % 2 = 0 by omega, show 2 * i / 2 = i by omega, ↓reduceIte]
  cases i with
  | zero => simp
  | succ i' =>
    rw [show 2 * (i' + 1) = (2 * i' + 1) + 1 by omega, coeff_X_mul, coeff_comp_X_sq Q1 (2 * i' + 1)]
    simp

theorem coeff_unfoldPoly_odd (Q0 Q1 : Fp5Model[X]) (i : ℕ) :
    (unfoldPoly Q0 Q1).coeff (2 * i + 1) = Q1.coeff i := by
  unfold unfoldPoly
  rw [coeff_add, coeff_comp_X_sq Q0 (2 * i + 1), coeff_X_mul, coeff_comp_X_sq Q1 (2 * i)]
  simp [show (2 * i) % 2 = 0 by omega, show 2 * i / 2 = i by omega]

theorem degree_comp_X_sq_lt {d : ℕ} {Q : Fp5Model[X]} (hQ : Q.degree < d) :
    (Q.comp (Polynomial.X ^ 2)).degree < (2 * d : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hQ ⊢
  intro k hk
  rw [coeff_comp_X_sq]
  split_ifs
  · exact hQ (k / 2) (by omega)
  · rfl

theorem degree_unfoldPoly_lt {d : ℕ} {Q0 Q1 : Fp5Model[X]}
    (h0 : Q0.degree < d) (h1 : Q1.degree < d) :
    (unfoldPoly Q0 Q1).degree < (2 * d : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at h0 h1 ⊢
  intro k hk
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · rw [coeff_unfoldPoly_even]; exact h0 i (by omega)
  · rw [coeff_unfoldPoly_odd]; exact h1 i (by omega)

theorem foldPoly_unfoldPoly (α : Fp5Model) (Q0 Q1 : Fp5Model[X]) :
    foldPoly α (unfoldPoly Q0 Q1) = Polynomial.C (1 - α) * Q0 + Polynomial.C α * Q1 := by
  rw [AddMonoidAlgebra.ext_iff]
  apply Finsupp.ext
  intro i
  rw [coeff_foldPoly, coeff_unfoldPoly_even, coeff_unfoldPoly_odd, coeff_add, coeff_C_mul,
    coeff_C_mul]

/-- Exact hypercube-table folding alignment: `polyTable m (foldPoly α P) = foldFirst α (polyTable (m + 1) P)`. -/
theorem polyTable_foldPoly {m : ℕ} (α : Fp5Model) (P : Fp5Model[X]) :
    polyTable m (foldPoly α P) = foldFirst α (polyTable (m + 1) P) := by
  funext b
  unfold polyTable foldFirst
  rw [coeff_foldPoly]
  have h0 : natOfBits (Fin.cons false b : Fin (m + 1) → Bool) = 2 * natOfBits b := by
    simpa using natOfBits_cons false b
  have h1 : natOfBits (Fin.cons true b : Fin (m + 1) → Bool) = 2 * natOfBits b + 1 := by
    have := natOfBits_cons true b; simp at this; omega
  change (1 - α) * P.coeff (2 * natOfBits b) + α * P.coeff (2 * natOfBits b + 1) =
    (1 - α) * P.coeff (natOfBits (Fin.cons false b : Fin (m + 1) → Bool)) +
      α * P.coeff (natOfBits (Fin.cons true b : Fin (m + 1) → Bool))
  rw [h0, h1]

/-- Even/odd word extraction and 1-step odd-char domain fold on a paired domain `rep : D' → D`. -/
noncomputable def evenWord (w : Fp5Model → Fp5Model) (rep : Fp5Model → Fp5Model) (y : Fp5Model) : Fp5Model :=
  (w (rep y) + w (-(rep y))) * (2 : Fp5Model)⁻¹

noncomputable def oddWord (w : Fp5Model → Fp5Model) (rep : Fp5Model → Fp5Model) (y : Fp5Model) : Fp5Model :=
  ((w (rep y) - w (-(rep y))) * (2 : Fp5Model)⁻¹) * (rep y)⁻¹

noncomputable def foldWordStep (α : Fp5Model) (w : Fp5Model → Fp5Model) (rep : Fp5Model → Fp5Model)
    (y : Fp5Model) : Fp5Model :=
  (1 - α) * evenWord w rep y + α * oddWord w rep y

/-- **1-Step Backwards Line-MCA Polynomial Reconstruction (`whir_line_fold_reconstruct`):**
Given a paired domain `D'` (`|D'| = n'`), a square-root selector `rep : Fp5Model → Fp5Model`
with `(rep y)^2 = y` and `rep y ≠ 0` on `D'`, and a folded-word agreement `foldWordStep α w rep = Q`
on `B' ⊆ D'` (`|B'| ≥ A' ≥ d'`, `Q.degree < d'`), EITHER `α` triggers the line-MCA bad event on
`(D', evenWord w rep, oddWord w rep)` OR there exists `P : Fp5Model[X]` (`P.degree < 2 * d'`)
such that:
1. `P.eval (rep y) = w (rep y)` AND `P.eval (-(rep y)) = w (-(rep y))` for EVERY `y ∈ B'`, AND
2. `foldPoly α P = Q`! -/
theorem whir_line_fold_reconstruct {d' A' : ℕ} {D' : Finset Fp5Model}
    (hdA : d' ≤ A') {rep : Fp5Model → Fp5Model}
    (hsq : ∀ y ∈ D', (rep y) ^ 2 = y) (hnz : ∀ y ∈ D', rep y ≠ 0)
    (w : Fp5Model → Fp5Model) (α : Fp5Model)
    {Q : Fp5Model[X]} (hQ : Q.degree < d')
    {B' : Finset Fp5Model} (hBD : B' ⊆ D') (hBA : A' ≤ B'.card)
    (hagree : ∀ y ∈ B', foldWordStep α w rep y = Q.eval y) :
    (¬ ∃ v₀ v₁ : Fp5Model[X], v₀.degree < d' ∧ v₁.degree < d' ∧
        ∀ y ∈ B', evenWord w rep y = v₀.eval y ∧ oddWord w rep y = v₁.eval y) ∨
    ∃ P : Fp5Model[X], P.degree < (2 * d' : ℕ) ∧
      (∀ y ∈ B', w (rep y) = P.eval (rep y) ∧ w (-(rep y)) = P.eval (-(rep y))) ∧
      foldPoly α P = Q := by
  by_cases hex : ∃ v₀ v₁ : Fp5Model[X], v₀.degree < d' ∧ v₁.degree < d' ∧
      ∀ y ∈ B', evenWord w rep y = v₀.eval y ∧ oddWord w rep y = v₁.eval y
  · right
    obtain ⟨v₀, v₁, hv₀, hv₁, hvAg⟩ := hex
    refine ⟨unfoldPoly v₀ v₁, degree_unfoldPoly_lt hv₀ hv₁, ?_, ?_⟩
    · intro y hy
      have hyD := hBD hy
      have hx2 := hsq y hyD
      have hxnz := hnz y hyD
      have h2 := Fp5Model.two_ne_zero
      obtain ⟨he, ho⟩ := hvAg y hy
      rw [unfoldPoly_eval, unfoldPoly_eval, neg_sq, hx2, ← he, ← ho]
      unfold evenWord oddWord
      constructor <;> (field_simp [h2, hxnz]; ring)
    · rw [foldPoly_unfoldPoly]
      have hcombDeg : (Polynomial.C (1 - α) * v₀ + Polynomial.C α * v₁).degree < d' := by
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · by_cases h : (1 - α) = 0
          · rw [h]; simp
          · rw [Polynomial.degree_C_mul h]; exact hv₀
        · by_cases h : α = 0
          · rw [h]; simp
          · rw [Polynomial.degree_C_mul h]; exact hv₁
      refine poly_eq_of_agree_gt_deg hcombDeg hQ (hdA.trans hBA) fun y hy => ?_
      rw [eval_add, eval_mul, eval_C, eval_mul, eval_C, ← (hvAg y hy).1, ← (hvAg y hy).2]
      exact hagree y hy
  · exact Or.inl hex

/-- Canonical square-root selectors `rep1 : D₁ → D₀`, `rep2 : D₂ → D₁`, `rep3 : D₃ → D₂`. -/
noncomputable def cosetRep1 (logDom logLeaves : ℕ) (y : Fp5Model) : Fp5Model := by
  classical
  exact if h : ∃ p : Fin (2 ^ logLeaves) × Fin 4, cosetDom1Pt logDom logLeaves p.1 p.2 = y
    then cosetDom0Pt logDom logLeaves h.choose.1 ⟨2 * h.choose.2.val, by omega⟩
    else 1

noncomputable def cosetRep2 (logDom logLeaves : ℕ) (y : Fp5Model) : Fp5Model := by
  classical
  exact if h : ∃ p : Fin (2 ^ logLeaves) × Fin 2, cosetDom2Pt logDom logLeaves p.1 p.2 = y
    then cosetDom1Pt logDom logLeaves h.choose.1 ⟨2 * h.choose.2.val, by omega⟩
    else 1

noncomputable def cosetRep3 (logDom logLeaves : ℕ) (y : Fp5Model) : Fp5Model := by
  classical
  exact if h : ∃ idx : Fin (2 ^ logLeaves), cosetDom3Pt logDom logLeaves idx = y
    then cosetDom2Pt logDom logLeaves h.choose 0
    else 1

theorem cosetRep1_apply {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (j : Fin 4) :
    cosetRep1 logDom logLeaves (cosetDom1Pt logDom logLeaves idx j) =
      cosetDom0Pt logDom logLeaves idx ⟨2 * j.val, by omega⟩ := by
  classical
  have hex : ∃ p : Fin (2 ^ logLeaves) × Fin 4,
      cosetDom1Pt logDom logLeaves p.1 p.2 = cosetDom1Pt logDom logLeaves idx j := ⟨(idx, j), rfl⟩
  unfold cosetRep1
  rw [dite_eq_left hex]
  have hp : hex.choose = (idx, j) := cosetDom1Pt_inj hdom h32 hex.choose_spec
  have h1 : hex.choose.1 = idx := congrArg Prod.fst hp
  have h2 : hex.choose.2.val = j.val := congrArg (fun q => q.2.val) hp
  exact congrArg₂ (cosetDom0Pt logDom logLeaves) h1 (Fin.ext (congrArg (2 * ·) h2))

theorem cosetRep2_apply {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (k : Fin 2) :
    cosetRep2 logDom logLeaves (cosetDom2Pt logDom logLeaves idx k) =
      cosetDom1Pt logDom logLeaves idx ⟨2 * k.val, by omega⟩ := by
  classical
  have hex : ∃ p : Fin (2 ^ logLeaves) × Fin 2,
      cosetDom2Pt logDom logLeaves p.1 p.2 = cosetDom2Pt logDom logLeaves idx k := ⟨(idx, k), rfl⟩
  unfold cosetRep2
  rw [dite_eq_left hex]
  have hp : hex.choose = (idx, k) := cosetDom2Pt_inj hdom h32 hex.choose_spec
  have h1 : hex.choose.1 = idx := congrArg Prod.fst hp
  have h2 : hex.choose.2.val = k.val := congrArg (fun q => q.2.val) hp
  exact congrArg₂ (cosetDom1Pt logDom logLeaves) h1 (Fin.ext (congrArg (2 * ·) h2))

theorem cosetRep3_apply {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) :
    cosetRep3 logDom logLeaves (cosetDom3Pt logDom logLeaves idx) =
      cosetDom2Pt logDom logLeaves idx 0 := by
  classical
  have hex : ∃ i : Fin (2 ^ logLeaves),
      cosetDom3Pt logDom logLeaves i = cosetDom3Pt logDom logLeaves idx := ⟨idx, rfl⟩
  unfold cosetRep3
  rw [dite_eq_left hex]
  have hp : hex.choose = idx := cosetDom3Pt_inj hdom h32 hex.choose_spec
  rw [hp]

/-- Exact 3-step coset-fold alignment: if `vals` agrees with `w₀` on leaf `idx`'s 8 coset points
and `foldCosetLeaf vals xLeaf #[α0, α1, α2] = some (foldedVal, foldedPt)`, then `foldedVal`
equals the 3-fold domain evaluation `w₃ (cosetDom3Pt logDom logLeaves idx)`! -/
theorem foldCosetLeaf_eq_foldWord3 {logDom logLeaves : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (w₀ : Fp5Model → Fp5Model)
    {vals : Array GoldilocksExt5} {a0 a1 a2 foldedVal : GoldilocksExt5} {foldedPt : Goldilocks}
    (hvals : ∀ u : Fin 8, GoldilocksExt5.toModel vals[u.val]! =
      w₀ (cosetDom0Pt logDom logLeaves idx u))
    (hfold : foldCosetLeaf vals (cosetLeafBasePt logDom logLeaves idx.val) #[a0, a1, a2] =
      some (foldedVal, foldedPt)) :
    let α0 := GoldilocksExt5.toModel a0
    let α1 := GoldilocksExt5.toModel a1
    let α2 := GoldilocksExt5.toModel a2
    let w₁ := foldWordStep α0 w₀ (cosetRep1 logDom logLeaves)
    let w₂ := foldWordStep α1 w₁ (cosetRep2 logDom logLeaves)
    let w₃ := foldWordStep α2 w₂ (cosetRep3 logDom logLeaves)
    GoldilocksExt5.toModel foldedVal = w₃ (cosetDom3Pt logDom logLeaves idx) ∧
    Fp5Model.embedHom (Goldilocks.toZMod foldedPt) = cosetDom3Pt logDom logLeaves idx := by
  intro α0 α1 α2 w₁ w₂ w₃
  obtain ⟨_, _, _, _, hfv, _, hfpt⟩ := foldCosetLeaf_three_steps_refines (by rfl) hfold
  have hpt0 : ∀ u : Fin 8,
      Fp5Model.embedHom (Goldilocks.toZMod
        ((cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[u.val]!)) =
      cosetDom0Pt logDom logLeaves idx u :=
    cosetLeafPoints_eq_cosetDom0Pt logDom logLeaves idx
  have h1 : ∀ j : Fin 4,
      GoldilocksExt5.toModel (cosetFoldElem a0 vals[2 * j.val]! vals[2 * j.val + 1]!
        (cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[2 * j.val]!) =
      w₁ (cosetDom1Pt logDom logLeaves idx j) := fun j => by
    rw [cosetFoldElem_refines, hvals ⟨2 * j.val, by omega⟩, hvals ⟨2 * j.val + 1, by omega⟩,
      hpt0 ⟨2 * j.val, by omega⟩]
    dsimp only [w₁, foldWordStep, evenWord, oddWord, α0]
    rw [cosetRep1_apply hdom h32 idx j, cosetDom0Pt_odd_eq_neg]
  have h2 : ∀ k : Fin 2,
      GoldilocksExt5.toModel (cosetFoldElem a1
        (cosetFoldElem a0 vals[2 * (2 * k.val)]! vals[2 * (2 * k.val) + 1]!
          (cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[2 * (2 * k.val)]!)
        (cosetFoldElem a0 vals[2 * (2 * k.val + 1)]! vals[2 * (2 * k.val + 1) + 1]!
          (cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[2 * (2 * k.val + 1)]!)
        ((cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[2 * (2 * k.val)]!.mul
          (cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[2 * (2 * k.val)]!)) =
      w₂ (cosetDom2Pt logDom logLeaves idx k) := fun k => by
    rw [cosetFoldElem_refines, h1 ⟨2 * k.val, by omega⟩, h1 ⟨2 * k.val + 1, by omega⟩,
      goldilocks_toZMod_mul_eq, map_mul, hpt0 ⟨2 * (2 * k.val), by omega⟩]
    dsimp only [w₂, foldWordStep, evenWord, oddWord, α1]
    rw [cosetRep2_apply hdom h32 idx k, cosetDom1Pt_odd_eq_neg]
    have hsq : cosetDom0Pt logDom logLeaves idx ⟨2 * (2 * k.val), by omega⟩ *
        cosetDom0Pt logDom logLeaves idx ⟨2 * (2 * k.val), by omega⟩ =
        cosetDom1Pt logDom logLeaves idx ⟨2 * k.val, by omega⟩ := by
      unfold cosetDom1Pt; ring
    rw [hsq]
  constructor
  · have h20 := h2 0
    have h21 := h2 1
    dsimp only [Fin.val_zero, Fin.val_one] at h20 h21
    norm_num at h20 h21
    have hp00 : Fp5Model.embedHom (Goldilocks.toZMod
        ((cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[0]!)) =
        cosetDom0Pt logDom logLeaves idx 0 := hpt0 0
    have hpt20 : Fp5Model.embed (Goldilocks.toZMod
        (((cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[0]!.mul
          (cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[0]!).mul
         ((cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[0]!.mul
          (cosetLeafPoints (cosetLeafBasePt logDom logLeaves idx.val) 3)[0]!))) =
        cosetDom2Pt logDom logLeaves idx 0 := by
      change Fp5Model.embedHom _ = _
      simp only [goldilocks_toZMod_mul_eq, map_mul, hp00]
      unfold cosetDom2Pt cosetDom1Pt
      change (cosetDom0Pt logDom logLeaves idx 0 * cosetDom0Pt logDom logLeaves idx 0) *
        (cosetDom0Pt logDom logLeaves idx 0 * cosetDom0Pt logDom logLeaves idx 0) =
        ((cosetDom0Pt logDom logLeaves idx 0) ^ 2) ^ 2
      ring
    rw [hfv, cosetFoldElem_refines]
    dsimp only
    norm_num
    rw [h20, h21, hpt20]
    dsimp only [w₃, foldWordStep, evenWord, oddWord, α2]
    rw [cosetRep3_apply hdom h32 idx, cosetDom2Pt_one_eq_neg]
  · rw [hfpt, cosetDom3Pt_eq_base_pow8]

/-- Line-MCA bad event predicate on a domain `D'` of size `n'` for `(u₀, u₁, d', A')`. -/
def lineFoldMcaBad (D' : Finset Fp5Model) (d' A' : ℕ) (u₀ u₁ : Fp5Model → Fp5Model)
    (α : Fp5Model) : Prop :=
  ∃ Q : Fp5Model[X], Q.degree < d' ∧
    ∃ B' ⊆ D', A' ≤ B'.card ∧
      (∀ y ∈ B', (1 - α) * u₀ y + α * u₁ y = Q.eval y) ∧
      ¬ ∃ v₀ v₁ : Fp5Model[X], v₀.degree < d' ∧ v₁.degree < d' ∧
        ∀ y ∈ B', u₀ y = v₀.eval y ∧ u₁ y = v₁.eval y

/-- **3-Step Backwards Coset-Fold Reconstruction (`whir_three_fold_reconstruct`):**
Given `rc0` (`3 ≤ rc0.cert.κ`, `logDom = logLeaves + 3 ≤ 32`, `rc0.cert.n = 2 ^ logDom`),
a Round-0 word `w₀`, folding challenges `(α0, α1, α2)`, a degree-`< rc0.cert.d / 8` polynomial `P₁`,
and a set of agreeing Round-0 leaf indices `B_leaf ⊆ Fin (2 ^ logLeaves)` with
`rc0.cert.thrLo ≤ 8 * B_leaf.card`, EITHER one of `α0, α1, α2` triggers `lineFoldMcaBad` at
sub-step `1, 2, 3`, OR there exists `P₀ : Fp5Model[X]` (`P₀.degree < rc0.cert.d`) and
`B₀ ⊆ cosetDom0 logDom logLeaves` (`rc0.cert.thrLo ≤ B₀.card`) agreeing with `w₀` on `B₀` such that:
`foldPoly α2 (foldPoly α1 (foldPoly α0 P₀)) = P₁`! -/
theorem whir_three_fold_reconstruct {rc0 : WhirMCA.WhirRoundCert}
    {logDom logLeaves : ℕ} (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (hκ3 : 3 ≤ rc0.cert.κ)
    (hs1 : rc0.subFoldOK 1) (hs2 : rc0.subFoldOK 2) (hs3 : rc0.subFoldOK 3)
    (w₀ : Fp5Model → Fp5Model) (α0 α1 α2 : Fp5Model)
    {P₁ : Fp5Model[X]} (hP₁ : P₁.degree < (rc0.cert.d / 8 : ℕ))
    {B_leaf : Finset (Fin (2 ^ logLeaves))} (hBcard : rc0.cert.thrLo ≤ 8 * B_leaf.card)
    (hagree3 : ∀ idx ∈ B_leaf,
      foldWordStep α2 (foldWordStep α1 (foldWordStep α0 w₀ (cosetRep1 logDom logLeaves))
        (cosetRep2 logDom logLeaves)) (cosetRep3 logDom logLeaves)
        (cosetDom3Pt logDom logLeaves idx) = P₁.eval (cosetDom3Pt logDom logLeaves idx)) :
    let w₁ := foldWordStep α0 w₀ (cosetRep1 logDom logLeaves)
    let w₂ := foldWordStep α1 w₁ (cosetRep2 logDom logLeaves)
    lineFoldMcaBad (cosetDom1 logDom logLeaves) (rc0.cert.d / 2) ((rc0.cert.thrLo + 1) / 2)
      (evenWord w₀ (cosetRep1 logDom logLeaves)) (oddWord w₀ (cosetRep1 logDom logLeaves)) α0 ∨
    lineFoldMcaBad (cosetDom2 logDom logLeaves) (rc0.cert.d / 4) ((rc0.cert.thrLo + 3) / 4)
      (evenWord w₁ (cosetRep2 logDom logLeaves)) (oddWord w₁ (cosetRep2 logDom logLeaves)) α1 ∨
    lineFoldMcaBad (cosetDom3 logDom logLeaves) (rc0.cert.d / 8) ((rc0.cert.thrLo + 7) / 8)
      (evenWord w₂ (cosetRep3 logDom logLeaves)) (oddWord w₂ (cosetRep3 logDom logLeaves)) α2 ∨
    ∃ (P₀ : Fp5Model[X]) (B₀ : Finset Fp5Model),
      P₀.degree < rc0.cert.d ∧ B₀ ⊆ cosetDom0 logDom logLeaves ∧ rc0.cert.thrLo ≤ B₀.card ∧
      (∀ x ∈ B₀, w₀ x = P₀.eval x) ∧
      foldPoly α2 (foldPoly α1 (foldPoly α0 P₀)) = P₁ := by
  intro w₁ w₂
  have hd_div8 : 8 ∣ rc0.cert.d := by
    unfold WhirCert.d
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hκ3
    rw [hm, pow_add]; exact ⟨2 ^ m, by ring⟩
  have hd4 : 2 * (rc0.cert.d / 8) = rc0.cert.d / 4 := by obtain ⟨t, ht⟩ := hd_div8; omega
  have hd2 : 2 * (rc0.cert.d / 4) = rc0.cert.d / 2 := by obtain ⟨t, ht⟩ := hd_div8; omega
  have hd1 : 2 * (rc0.cert.d / 2) = rc0.cert.d := by obtain ⟨t, ht⟩ := hd_div8; omega
  -- Step 3: peel `α2` from `D₃` to `D₂`
  let B3 : Finset Fp5Model := B_leaf.image (cosetDom3Pt logDom logLeaves)
  have hB3_sub : B3 ⊆ cosetDom3 logDom logLeaves := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hB3_card : B3.card = B_leaf.card := Finset.card_image_of_injective _ (cosetDom3Pt_inj hdom h32)
  have hB3_ge : (rc0.cert.thrLo + 7) / 8 ≤ B3.card := by rw [hB3_card]; omega
  have hsq3 : ∀ y ∈ cosetDom3 logDom logLeaves, (cosetRep3 logDom logLeaves y) ^ 2 = y := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨idx, _, rfl⟩
    rw [cosetRep3_apply hdom h32 idx]; rfl
  have hnz3 : ∀ y ∈ cosetDom3 logDom logLeaves, cosetRep3 logDom logLeaves y ≠ 0 := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨idx, _, rfl⟩
    rw [cosetRep3_apply hdom h32 idx]; exact cosetDom2Pt_ne_zero hdom h32 idx 0
  have hA3 : rc0.cert.d / 8 ≤ (rc0.cert.thrLo + 7) / 8 := by
    have h := hs3.2.1
    change rc0.cert.d / 8 ≤ (rc0.cert.thrLo + 8 - 1) / 8 at h
    have heq : rc0.cert.thrLo + 8 - 1 = rc0.cert.thrLo + 7 := by omega
    rwa [heq] at h
  rcases whir_line_fold_reconstruct hA3 hsq3 hnz3 w₂ α2 hP₁ hB3_sub hB3_ge
      (fun y hy => by rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact hagree3 i hi) with
    hbad3 | ⟨P_mid2, hPm2Deg, hPm2Ag, hPm2Fold⟩
  · exact Or.inr (Or.inr (Or.inl ⟨P₁, hP₁, B3, hB3_sub, hB3_ge,
      fun y hy => by rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact hagree3 i hi, hbad3⟩))
  · rw [hd4] at hPm2Deg
    -- Step 2: lift `B_leaf` to `B2 ⊆ D₂` (size `2 * B_leaf.card`) and peel `α1`!
    let B2 : Finset Fp5Model := (B_leaf ×ˢ (Finset.univ : Finset (Fin 2))).image
      fun p => cosetDom2Pt logDom logLeaves p.1 p.2
    have hB2_sub : B2 ⊆ cosetDom2 logDom logLeaves := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    have hB2_card : B2.card = 2 * B_leaf.card := by
      rw [Finset.card_image_of_injective _ (cosetDom2Pt_inj hdom h32), Finset.card_product,
        Finset.card_univ, Fintype.card_fin, mul_comm]
    have hB2_ge : (rc0.cert.thrLo + 3) / 4 ≤ B2.card := by rw [hB2_card]; omega
    have hB2_ag : ∀ y ∈ B2, w₂ y = P_mid2.eval y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨idx, k⟩, hp, rfl⟩
      have hi : idx ∈ B_leaf := (Finset.mem_product.mp hp).1
      have h3m : cosetDom3Pt logDom logLeaves idx ∈ B3 := Finset.mem_image.mpr ⟨idx, hi, rfl⟩
      obtain ⟨h0, h1⟩ := hPm2Ag _ h3m
      rw [cosetRep3_apply hdom h32 idx] at h0 h1
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        rw [hk]; exact h0
      · have hk : k = 1 := Fin.ext (by omega)
        rw [hk, cosetDom2Pt_one_eq_neg]; exact h1
    have hsq2 : ∀ y ∈ cosetDom2 logDom logLeaves, (cosetRep2 logDom logLeaves y) ^ 2 = y := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, k⟩, _, rfl⟩
      rw [cosetRep2_apply hdom h32 idx k]; rfl
    have hnz2 : ∀ y ∈ cosetDom2 logDom logLeaves, cosetRep2 logDom logLeaves y ≠ 0 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, k⟩, _, rfl⟩
      rw [cosetRep2_apply hdom h32 idx k]; exact cosetDom1Pt_ne_zero hdom h32 idx _
    have hA2 : rc0.cert.d / 4 ≤ (rc0.cert.thrLo + 3) / 4 := by
      have h := hs2.2.1
      change rc0.cert.d / 4 ≤ (rc0.cert.thrLo + 4 - 1) / 4 at h
      have heq : rc0.cert.thrLo + 4 - 1 = rc0.cert.thrLo + 3 := by omega
      rwa [heq] at h
    rcases whir_line_fold_reconstruct hA2 hsq2 hnz2 w₁ α1 hPm2Deg hB2_sub hB2_ge hB2_ag with
      hbad2 | ⟨P_mid1, hPm1Deg, hPm1Ag, hPm1Fold⟩
    · exact Or.inr (Or.inl ⟨P_mid2, hPm2Deg, B2, hB2_sub, hB2_ge, hB2_ag, hbad2⟩)
    · rw [hd2] at hPm1Deg
      -- Step 1: lift `B_leaf` to `B1 ⊆ D₁` (size `4 * B_leaf.card`) and peel `α0`!
      let B1 : Finset Fp5Model := (B_leaf ×ˢ (Finset.univ : Finset (Fin 4))).image
        fun p => cosetDom1Pt logDom logLeaves p.1 p.2
      have hB1_sub : B1 ⊆ cosetDom1 logDom logLeaves := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      have hB1_card : B1.card = 4 * B_leaf.card := by
        rw [Finset.card_image_of_injective _ (cosetDom1Pt_inj hdom h32), Finset.card_product,
          Finset.card_univ, Fintype.card_fin, mul_comm]
      have hB1_ge : (rc0.cert.thrLo + 1) / 2 ≤ B1.card := by rw [hB1_card]; omega
      have hB1_ag : ∀ y ∈ B1, w₁ y = P_mid1.eval y := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨idx, j⟩, hp, rfl⟩
        have hi : idx ∈ B_leaf := (Finset.mem_product.mp hp).1
        let k : Fin 2 := ⟨j.val / 2, by omega⟩
        have h2m : cosetDom2Pt logDom logLeaves idx k ∈ B2 :=
          Finset.mem_image.mpr ⟨(idx, k), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
        obtain ⟨h0, h1⟩ := hPm1Ag _ h2m
        rw [cosetRep2_apply hdom h32 idx k] at h0 h1
        by_cases hpar : j.val % 2 = 0
        · have hj : j = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]; exact h0
        · have hj : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj, cosetDom1Pt_odd_eq_neg]; exact h1
      have hsq1 : ∀ y ∈ cosetDom1 logDom logLeaves, (cosetRep1 logDom logLeaves y) ^ 2 = y := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, j⟩, _, rfl⟩
        rw [cosetRep1_apply hdom h32 idx j]; rfl
      have hnz1 : ∀ y ∈ cosetDom1 logDom logLeaves, cosetRep1 logDom logLeaves y ≠ 0 := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨⟨idx, j⟩, _, rfl⟩
        rw [cosetRep1_apply hdom h32 idx j]; exact cosetDom0Pt_ne_zero hdom h32 idx _
      have hA1 : rc0.cert.d / 2 ≤ (rc0.cert.thrLo + 1) / 2 := by
        have h := hs1.2.1
        change rc0.cert.d / 2 ≤ (rc0.cert.thrLo + 2 - 1) / 2 at h
        have heq : rc0.cert.thrLo + 2 - 1 = rc0.cert.thrLo + 1 := by omega
        rwa [heq] at h
      rcases whir_line_fold_reconstruct hA1 hsq1 hnz1 w₀ α0 hPm1Deg hB1_sub hB1_ge hB1_ag with
        hbad1 | ⟨P₀, hP₀Deg, hP₀Ag, hP₀Fold⟩
      · exact Or.inl ⟨P_mid1, hPm1Deg, B1, hB1_sub, hB1_ge, hB1_ag, hbad1⟩
      · rw [hd1] at hP₀Deg
        -- Lift `B_leaf` to `B₀ ⊆ D₀` (size `8 * B_leaf.card ≥ rc0.cert.thrLo`)!
        let B₀ : Finset Fp5Model := (B_leaf ×ˢ (Finset.univ : Finset (Fin 8))).image
          fun p => cosetDom0Pt logDom logLeaves p.1 p.2
        have hB₀_sub : B₀ ⊆ cosetDom0 logDom logLeaves := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
        have hB₀_card : B₀.card = 8 * B_leaf.card := by
          rw [Finset.card_image_of_injective _ (cosetDom0Pt_inj hdom h32), Finset.card_product,
            Finset.card_univ, Fintype.card_fin, mul_comm]
        have hB₀_ag : ∀ x ∈ B₀, w₀ x = P₀.eval x := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨idx, u⟩, hp, rfl⟩
          have hi : idx ∈ B_leaf := (Finset.mem_product.mp hp).1
          let j : Fin 4 := ⟨u.val / 2, by omega⟩
          have h1m : cosetDom1Pt logDom logLeaves idx j ∈ B1 :=
            Finset.mem_image.mpr ⟨(idx, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
          obtain ⟨h0, h1⟩ := hP₀Ag _ h1m
          rw [cosetRep1_apply hdom h32 idx j] at h0 h1
          by_cases hpar : u.val % 2 = 0
          · have hu : u = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hu]; exact h0
          · have hu : u = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hu, cosetDom0Pt_odd_eq_neg]; exact h1
        refine Or.inr (Or.inr (Or.inr ⟨P₀, B₀, hP₀Deg, hB₀_sub, by rw [hB₀_card]; exact hBcard,
          hB₀_ag, ?_⟩))
        rw [hP₀Fold, hPm1Fold, hPm2Fold]

/-! ## 3. Canonical Finite Johnson Lists (`singleJohnsonList`, `tupleJohnsonList`) -/

/-- Canonical finite set of all polynomials in `Fp5Model[X]` of degree `< d`. -/
noncomputable def polyFinsetLt (d : ℕ) : Finset Fp5Model[X] := by
  classical
  exact (Finset.univ : Finset (Fin d → Fp5Model)).image fun coeffs =>
    ∑ i : Fin d, Polynomial.C (coeffs i) * Polynomial.X ^ i.val

theorem mem_polyFinsetLt {d : ℕ} {P : Fp5Model[X]} : P ∈ polyFinsetLt d ↔ P.degree < d := by
  classical
  unfold polyFinsetLt
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨coeffs, rfl⟩
    refine (degree_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    by_cases h0 : coeffs i = 0
    · rw [h0]; simp
    · rw [Polynomial.degree_C_mul_X_pow i.val h0]; exact_mod_cast i.isLt
  · intro hdeg
    refine ⟨fun i => P.coeff i.val, ?_⟩
    rw [AddMonoidAlgebra.ext_iff]
    apply Finsupp.ext
    intro k
    change (∑ i : Fin d, Polynomial.C (P.coeff i.val) * Polynomial.X ^ i.val).coeff k = P.coeff k
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hne; simp [show k ≠ i.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact ((Polynomial.degree_lt_iff_coeff_zero P d).mp hdeg k (Nat.le_of_not_lt hk)).symm
      · intro i _; simp [show k ≠ i.val by omega]

/-- Canonical finite Johnson list of all degree-`< d` polynomials agreeing with `w` on `≥ A`
points of `D`. -/
noncomputable def singleJohnsonList (D : Finset Fp5Model) (d A : ℕ) (w : Fp5Model → Fp5Model) :
    Finset Fp5Model[X] := by
  classical
  exact (polyFinsetLt d).filter fun P => A ≤ (D.filter fun x => w x = P.eval x).card

theorem mem_singleJohnsonList {D : Finset Fp5Model} {d A : ℕ} {w : Fp5Model → Fp5Model}
    {P : Fp5Model[X]} :
    P ∈ singleJohnsonList D d A w ↔
      P.degree < d ∧ A ≤ (D.filter fun x => w x = P.eval x).card := by
  classical
  unfold singleJohnsonList
  simp [Finset.mem_filter, mem_polyFinsetLt]

theorem singleJohnsonList_card_le {D : Finset Fp5Model} {d A : ℕ}
    (hJ : D.card * (d - 1) < A ^ 2) (w : Fp5Model → Fp5Model) :
    (singleJohnsonList D d A w).card ≤ johnsonListBound D.card d A :=
  card_close_le_johnson hJ
    (fun _ hP => (mem_singleJohnsonList.mp hP).1)
    (fun _ hP => (mem_singleJohnsonList.mp hP).2)

/-- Canonical finite interleaved Johnson list of all `m`-tuples of degree-`< d` polynomials
mutually agreeing with `u : Fin m → Fp5Model → Fp5Model` on `≥ A` points of `D`. -/
noncomputable def tupleJohnsonList (D : Finset Fp5Model) (d A m : ℕ)
    (u : Fin m → Fp5Model → Fp5Model) : Finset (Fin m → Fp5Model[X]) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m => polyFinsetLt d).filter fun v =>
    A ≤ (tupleAgreeSet D u v).card

theorem mem_tupleJohnsonList {D : Finset Fp5Model} {d A m : ℕ}
    {u : Fin m → Fp5Model → Fp5Model} {v : Fin m → Fp5Model[X]} :
    v ∈ tupleJohnsonList D d A m u ↔
      (∀ k, (v k).degree < d) ∧ A ≤ (tupleAgreeSet D u v).card := by
  classical
  unfold tupleJohnsonList
  simp [Finset.mem_filter, Fintype.mem_piFinset, mem_polyFinsetLt]

theorem tupleJohnsonList_card_le {D : Finset Fp5Model} {d A m : ℕ}
    (hJ : D.card * (d - 1) < A ^ 2) (u : Fin m → Fp5Model → Fp5Model) :
    (tupleJohnsonList D d A m u).card ≤ johnsonListBound D.card d A :=
  card_correlatedTuples_le_johnson hJ
    (fun _ hv => (mem_tupleJohnsonList.mp hv).1)
    (fun _ hv => (mem_tupleJohnsonList.mp hv).2)

/-! ## 4. Deterministic DB Column & Round-1 Word Extraction (`dbExtractBaseCols`, `dbRound1JohnsonList`) -/

/-- Decode one Round-0 Merkle leaf (stripping trailing `saltBytes` bytes) into `numBaseCols × 8`
`Goldilocks` columns. -/
def decodeRound0LeafBytes (leafBytes : ByteArray) (numBaseCols saltBytes : ℕ) :
    Option (Array (Array Goldilocks)) :=
  let payloadBytes := numBaseCols * 8 * 8
  if leafBytes.size == payloadBytes + saltBytes then
    decodeBaseColsLeaf (leafBytes.extract 0 payloadBytes) numBaseCols 8
  else none

/-- Deterministically extract base column `c` on `cosetDom0 logDom logLeaves` from `(D, leafDom,
root0, logLeaves, numBaseCols, saltBytes)`. -/
noncomputable def dbExtractBaseCol (D : WhirQromX → Option WhirQromY)
    (leafDom : Blake2bDomain) (root0 : Digest64) (logDom logLeaves numBaseCols saltBytes colIdx : ℕ)
    (x : Fp5Model) : Fp5Model := by
  classical
  exact if h : ∃ p : Fin (2 ^ logLeaves) × Fin 8, cosetDom0Pt logDom logLeaves p.1 p.2 = x then
    match dbExtractMerkleLeaf D leafDom root0 logLeaves h.choose.1.val with
    | some leafBytes =>
      match decodeRound0LeafBytes leafBytes numBaseCols saltBytes with
      | some cols =>
        Fp5Model.embedHom (Goldilocks.toZMod ((cols[colIdx]!)[h.choose.2.val]!))
      | none => 0
    | none => 0
  else 0

/-- Deterministically extract the `C = 20` transparent witness columns on `cosetDom0` from `D`. -/
noncomputable def dbExtractTransCols (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (root0 : Digest64) : Fin 20 → Fp5Model → Fp5Model :=
  fun c => dbExtractBaseCol D p.mode.leafDomain root0
    (p.roundDomain 0) (p.roundLeaves 0) p.numCols p.zkSaltBytes c.val

/-- Deterministically extract the `C = 20` MSB-blinded witness columns AND the `GoldilocksExt5`
ZOOK mask column `g` (from base columns `20..24`) on `cosetDom0` from `D`! -/
noncomputable def dbExtractZkMaskCol (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (root0 : Digest64) (x : Fp5Model) : Fp5Model := by
  classical
  let pAct := p.zkExtParams
  let logDom := pAct.roundDomain 0
  let logLeaves := pAct.roundLeaves 0
  exact if h : ∃ q : Fin (2 ^ logLeaves) × Fin 8, cosetDom0Pt logDom logLeaves q.1 q.2 = x then
    match dbExtractMerkleLeaf D p.mode.leafDomain root0 logLeaves h.choose.1.val with
    | some leafBytes =>
      match decodeRound0LeafBytes leafBytes (p.numCols + 5) p.zkSaltBytes with
      | some cols =>
        let u := h.choose.2.val
        let maskVal : GoldilocksExt5 :=
          ⟨(cols[p.numCols]!)[u]!, (cols[p.numCols + 1]!)[u]!, (cols[p.numCols + 2]!)[u]!,
           (cols[p.numCols + 3]!)[u]!, (cols[p.numCols + 4]!)[u]!⟩
        GoldilocksExt5.toModel maskVal
      | none => 0
    | none => 0
  else 0

noncomputable def dbExtractZkCols (D : WhirQromX → Option WhirQromY)
    (p : WhirParams) (root0 : Digest64) : Fin 20 → Fp5Model → Fp5Model :=
  let pAct := p.zkExtParams
  fun c => dbExtractBaseCol D p.mode.leafDomain root0
    (pAct.roundDomain 0) (pAct.roundLeaves 0) (p.numCols + 5) p.zkSaltBytes c.val

/-- Deterministically extract the Round-`r` (`r ≥ 1`) `GoldilocksExt5` received word on the
Round-`r` coset domain `cosetDom0 (pAct.roundDomain r) (pAct.roundLeaves r)` from `(D, root)`. -/
noncomputable def dbExtractRoundWord (D : WhirQromX → Option WhirQromY)
    (pAct : WhirParams) (r : ℕ) (root : Digest64) (x : Fp5Model) : Fp5Model := by
  classical
  let logDom := pAct.roundDomain r
  let logLeaves := pAct.roundLeaves r
  exact if h : ∃ q : Fin (2 ^ logLeaves) × Fin 8, cosetDom0Pt logDom logLeaves q.1 q.2 = x then
    match dbExtractMerkleLeaf D pAct.mode.leafDomain root logLeaves h.choose.1.val with
    | some leafBytes =>
      if leafBytes.size == 8 * 40 + pAct.zkSaltBytes then
        match decodeExt5Leaf (leafBytes.extract 0 (8 * 40)) 8 with
        | some vals => GoldilocksExt5.toModel vals[h.choose.2.val]!
        | none => 0
      else 0
    | none => 0
  else 0

/-- Canonical Round-`r` (`r ≥ 1`) Johnson list extracted deterministically from `(D, pAct, rc, root)`. -/
noncomputable def dbRoundJohnsonList (D : WhirQromX → Option WhirQromY)
    (pAct : WhirParams) (r : ℕ) (rc : WhirMCA.WhirRoundCert) (root : Digest64) :
    Finset Fp5Model[X] :=
  singleJohnsonList (cosetDom0 (pAct.roundDomain r) (pAct.roundLeaves r))
    rc.cert.d rc.cert.thrLo (dbExtractRoundWord D pAct r root)

/-- Round-1 specialization of `dbExtractRoundWord`. -/
noncomputable abbrev dbExtractRound1Word (D : WhirQromX → Option WhirQromY) (pAct : WhirParams) (root1 : Digest64) :=
  dbExtractRoundWord D pAct 1 root1

/-- Round-1 specialization of `dbRoundJohnsonList`. -/
noncomputable abbrev dbRound1JohnsonList (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (rc1 : WhirMCA.WhirRoundCert) (root1 : Digest64) :=
  dbRoundJohnsonList D pAct 1 rc1 root1

/-- Invariance of `dbExtractBaseCol`, `dbExtractZkMaskCol`, `dbExtractRoundWord`, and
`dbRoundJohnsonList` under fresh insert `u 0 ∉ dbTouchedDigests D` when root is mentioned in `D`! -/
theorem dbExtractBaseCol_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {leafDom : Blake2bDomain} {root0 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root0 ∈ dbMentionedDigests D)
    (logDom logLeaves numBaseCols saltBytes colIdx : ℕ) :
    dbExtractBaseCol (Function.update D xNew (some u)) leafDom root0 logDom logLeaves
      numBaseCols saltBytes colIdx =
    dbExtractBaseCol D leafDom root0 logDom logLeaves numBaseCols saltBytes colIdx := by
  classical
  funext x
  unfold dbExtractBaseCol
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_not_touched hNoCol hxNone hu hroot]
  · rfl

theorem dbExtractZkMaskCol_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {p : WhirParams} {root0 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root0 ∈ dbMentionedDigests D) :
    dbExtractZkMaskCol (Function.update D xNew (some u)) p root0 =
    dbExtractZkMaskCol D p root0 := by
  classical
  funext x
  unfold dbExtractZkMaskCol
  dsimp only
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_not_touched hNoCol hxNone hu hroot]
  · rfl

theorem dbExtractRoundWord_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {r : ℕ} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root ∈ dbMentionedDigests D) :
    dbExtractRoundWord (Function.update D xNew (some u)) pAct r root =
    dbExtractRoundWord D pAct r root := by
  classical
  funext x
  unfold dbExtractRoundWord
  dsimp only
  split_ifs with h
  · rw [dbExtractMerkleLeaf_update_of_not_touched hNoCol hxNone hu hroot]
  · rfl

theorem dbRoundJohnsonList_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {r : ℕ}
    {rc : WhirMCA.WhirRoundCert} {root : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root ∈ dbMentionedDigests D) :
    dbRoundJohnsonList (Function.update D xNew (some u)) pAct r rc root =
    dbRoundJohnsonList D pAct r rc root := by
  unfold dbRoundJohnsonList
  rw [dbExtractRoundWord_update_of_not_touched hNoCol hxNone hu hroot]

theorem dbExtractRound1Word_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {root1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root1 ∈ dbMentionedDigests D) :
    dbExtractRound1Word (Function.update D xNew (some u)) pAct root1 =
    dbExtractRound1Word D pAct root1 :=
  dbExtractRoundWord_update_of_not_touched hNoCol hxNone hu hroot

theorem dbRound1JohnsonList_update_of_not_touched {D : WhirQromX → Option WhirQromY}
    {xNew : WhirQromX} {u : WhirQromY} {pAct : WhirParams} {rc1 : WhirMCA.WhirRoundCert}
    {root1 : Digest64}
    (hNoCol : ¬ DbHasCollision whirObs D) (hxNone : D xNew = none)
    (hu : u 0 ∉ dbTouchedDigests D) (hroot : root1 ∈ dbMentionedDigests D) :
    dbRound1JohnsonList (Function.update D xNew (some u)) pAct rc1 root1 =
    dbRound1JohnsonList D pAct rc1 root1 :=
  dbRoundJohnsonList_update_of_not_touched hNoCol hxNone hu hroot

private theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < a.size := hi2
    change ((a ++ b).extract 0 a.size)[i]'hi1 = a[i]'hi2
    simp [ByteArray.getElem_append_left hi]

/-- Exact evaluation of `dbExtractRoundWord` at `cosetDom0Pt` for any round `r ≥ 1` when leaf `idx`
is extracted in `D` as `payload ++ salt` (`payload.size = 8 * 40`, `salt.size = pAct.zkSaltBytes`)
and decodes via `decodeExt5Leaf`. -/
theorem dbExtractRoundWord_at_leaf {D : WhirQromX → Option WhirQromY} {pAct : WhirParams}
    {r : ℕ} {root : Digest64}
    (hdom : pAct.roundDomain r = pAct.roundLeaves r + 3)
    (h32 : pAct.roundDomain r ≤ 32)
    (idx : Fin (2 ^ pAct.roundLeaves r)) (u : Fin 8)
    {payload salt : ByteArray} {vals : Array GoldilocksExt5}
    (hleaf : dbExtractMerkleLeaf D pAct.mode.leafDomain root (pAct.roundLeaves r) idx.val =
      some (payload ++ salt))
    (hpSz : payload.size = 8 * 40) (hsSz : salt.size = pAct.zkSaltBytes)
    (hdec : decodeExt5Leaf payload 8 = some vals) :
    dbExtractRoundWord D pAct r root
      (cosetDom0Pt (pAct.roundDomain r) (pAct.roundLeaves r) idx u) =
    GoldilocksExt5.toModel vals[u.val]! := by
  classical
  have hex : ∃ q : Fin (2 ^ pAct.roundLeaves r) × Fin 8,
      cosetDom0Pt (pAct.roundDomain r) (pAct.roundLeaves r) q.1 q.2 =
      cosetDom0Pt (pAct.roundDomain r) (pAct.roundLeaves r) idx u := ⟨(idx, u), rfl⟩
  unfold dbExtractRoundWord
  dsimp only
  rw [dite_eq_left hex]
  have hp : hex.choose = (idx, u) := cosetDom0Pt_inj hdom h32 hex.choose_spec
  rw [hp, hleaf]
  have hszEq : (payload ++ salt).size = 8 * 40 + pAct.zkSaltBytes := by
    rw [ByteArray.size_append, hpSz, hsSz]
  have hext : (payload ++ salt).extract 0 (8 * 40) = payload := by
    rw [← hpSz]; exact byteArray_extract_append_left payload salt
  simp only [hszEq, beq_self_eq_true, ↓reduceIte, hext, hdec]

/-- Exact evaluation of `dbExtractBaseCol` at `cosetDom0Pt logDom logLeaves idx u` when leaf `idx`
is extracted in `D` as `payload ++ salt` (`payload.size = numBaseCols * 8 * 8`, `salt.size = saltBytes`)
and decodes via `decodeBaseColsLeaf`. -/
theorem dbExtractBaseCol_at_leaf {D : WhirQromX → Option WhirQromY}
    {leafDom : Blake2bDomain} {root0 : Digest64} {logDom logLeaves numBaseCols saltBytes : ℕ}
    (hdom : logDom = logLeaves + 3) (h32 : logDom ≤ 32)
    (idx : Fin (2 ^ logLeaves)) (u : Fin 8) {payload salt : ByteArray}
    {cols : Array (Array Goldilocks)}
    (hleaf : dbExtractMerkleLeaf D leafDom root0 logLeaves idx.val = some (payload ++ salt))
    (hpSz : payload.size = numBaseCols * 8 * 8) (hsSz : salt.size = saltBytes)
    (hdec : decodeBaseColsLeaf payload numBaseCols 8 = some cols) (colIdx : ℕ) :
    dbExtractBaseCol D leafDom root0 logDom logLeaves numBaseCols saltBytes colIdx
      (cosetDom0Pt logDom logLeaves idx u) =
    Fp5Model.embedHom (Goldilocks.toZMod ((cols[colIdx]!)[u.val]!)) := by
  classical
  have hex : ∃ p : Fin (2 ^ logLeaves) × Fin 8,
      cosetDom0Pt logDom logLeaves p.1 p.2 = cosetDom0Pt logDom logLeaves idx u := ⟨(idx, u), rfl⟩
  unfold dbExtractBaseCol
  rw [dite_eq_left hex]
  have hp : hex.choose = (idx, u) := cosetDom0Pt_inj hdom h32 hex.choose_spec
  rw [hp, hleaf]
  have hszEq : (payload ++ salt).size = numBaseCols * 8 * 8 + saltBytes := by
    rw [ByteArray.size_append, hpSz, hsSz]
  have hext : (payload ++ salt).extract 0 (numBaseCols * 8 * 8) = payload := by
    rw [← hpSz]; exact byteArray_extract_append_left payload salt
  unfold decodeRound0LeafBytes
  simp only [hszEq, beq_self_eq_true, ↓reduceIte, hext, hdec]

/-- Exact refinement of `combineBaseColsLeaf` on `20` columns of length `8`:
lane `u` equals `∑ c : Fin 20, (toModel γ)^c * embed (toZMod cols[c][u])`! -/
theorem combineBaseColsLeaf_refines {cols : Array (Array Goldilocks)} {batchGamma : GoldilocksExt5}
    {baseComb : Array GoldilocksExt5} (hC : cols.size = 20)
    (h : combineBaseColsLeaf cols batchGamma 8 = some baseComb) :
    baseComb.size = 8 ∧
    ∀ u : Fin 8,
      GoldilocksExt5.toModel baseComb[u.val]! =
        ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val *
          Fp5Model.embedHom (Goldilocks.toZMod ((cols[c.val]!)[u.val]!)) := by
  unfold combineBaseColsLeaf at h
  have hne : cols.isEmpty = false := by simp [Array.isEmpty, hC]
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hall : (!(cols.all (fun col => col.size == 8))) = true
  · rw [ite_eq_left hall] at h; cases h
  · rw [ite_eq_right hall] at h
    injection h with hbc
    set gammas := powersExt5 batchGamma cols.size
    have hgam := powersExt5_refines batchGamma cols.size
    let innerStep (u : ℕ) (acc : GoldilocksExt5) (c : ℕ) : GoldilocksExt5 :=
      acc.add (gammas[c]!.mul (GoldilocksExt5.embed ((cols[c]!)[u]!)))
    let outerStep (out : Array GoldilocksExt5) (u : ℕ) : Array GoldilocksExt5 :=
      out.push ((List.range cols.size).foldl (innerStep u) GoldilocksExt5.zero)
    have hinner : ∀ (u n : ℕ) (hn : n ≤ cols.size),
        GoldilocksExt5.toModel ((List.range n).foldl (innerStep u) GoldilocksExt5.zero) =
        ∑ c : Fin n, (GoldilocksExt5.toModel batchGamma) ^ c.val *
          Fp5Model.embedHom (Goldilocks.toZMod ((cols[c.val]!)[u]!)) := by
      intro u n
      induction n with
      | zero => intro _; rw [List.range_zero, List.foldl_nil, Finset.univ_eq_empty, Finset.sum_empty]; exact GoldilocksExt5.toModel_zero
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Fin.sum_univ_castSucc]
        have hltg : n < gammas.size := by rw [hgam.1]; omega
        dsimp only [innerStep]
        change GoldilocksExt5.toModel (_ + gammas[n]! * GoldilocksExt5.embed ((cols[n]!)[u]!)) = _
        rw [GoldilocksExt5.toModel_add, ih (by omega), GoldilocksExt5.toModel_mul,
          getElem!_pos gammas n hltg, hgam.2 n hltg, goldilocksExt5_toModel_embed]
        simp only [Fin.val_castSucc, Fin.val_last]
    have hrun :
        (forIn (m := Id) [0:8] (Array.mkEmpty 8) fun u out =>
          pure (ForInStep.yield (out.push ((forIn (m := Id) [0:cols.size] GoldilocksExt5.zero
            fun c acc => pure (ForInStep.yield (innerStep u acc c))).run)))).run =
        (List.range 8).foldl outerStep (Array.mkEmpty 8) := by
      have hin : ∀ u, (forIn (m := Id) [0:cols.size] GoldilocksExt5.zero
          fun c acc => pure (ForInStep.yield (innerStep u acc c))).run =
          (List.range cols.size).foldl (innerStep u) GoldilocksExt5.zero := fun u => by
        rw [range_zero_forIn_eq_list]
        exact list_forIn_id_yield_eq_foldl _ _ _
      simp_rw [hin]
      rw [range_zero_forIn_eq_list]
      exact list_forIn_id_yield_eq_foldl _ _ _
    have hbaseEq : baseComb = (List.range 8).foldl outerStep (Array.mkEmpty 8) :=
      hbc.symm.trans hrun
    rw [hbaseEq]
    have houter : ∀ (k : ℕ),
        ((List.range k).foldl outerStep (Array.mkEmpty 8)).size = k ∧
        ∀ (u : ℕ) (hu : u < k),
          ((List.range k).foldl outerStep (Array.mkEmpty 8))[u]! =
            (List.range cols.size).foldl (innerStep u) GoldilocksExt5.zero := by
      intro k
      induction k with
      | zero => exact ⟨by simp, fun _ h => by omega⟩
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hsz, hget⟩ := ih
        dsimp only [outerStep]
        refine ⟨by rw [Array.size_push, hsz], fun u hu => ?_⟩
        by_cases hlt : u < k
        · rw [getElem!_pos _ u (by rw [Array.size_push, hsz]; omega),
            Array.getElem_push_lt (by rw [hsz]; exact hlt),
            ← getElem!_pos _ u (by rw [hsz]; exact hlt)]
          exact hget u hlt
        · have heq : u = k := by omega
          subst heq
          set arr := (List.range u).foldl outerStep (Array.mkEmpty 8)
          set elem := (List.range cols.size).foldl (innerStep u) GoldilocksExt5.zero
          rw [getElem!_pos (arr.push elem) u (by rw [Array.size_push, hsz]; omega)]
          have hidx : (arr.push elem)[u]'(by rw [Array.size_push, hsz]; omega) =
              (arr.push elem)[arr.size]'(by simp) := by
            congr 1; exact hsz.symm
          rw [hidx, Array.getElem_push_eq]
    obtain ⟨hsz8, hget8⟩ := houter 8
    refine ⟨hsz8, fun u => ?_⟩
    rw [hget8 u.val u.isLt, hinner u.val cols.size le_rfl]
    refine Fintype.sum_equiv (finCongr hC) _ _ fun c => by simp

/-- Exact evaluation of `dbExtractZkMaskCol` at `cosetDom0Pt logDom logLeaves idx u` when leaf `idx`
is extracted in `D` as `payload ++ salt` (`payload.size = (p.numCols + 5) * 8 * 8`,
`salt.size = p.zkSaltBytes`) and decodes via `decodeBaseColsLeaf`. -/
theorem dbExtractZkMaskCol_at_leaf {D : WhirQromX → Option WhirQromY} {p : WhirParams}
    {root0 : Digest64}
    (hdom : p.zkExtParams.roundDomain 0 = p.zkExtParams.roundLeaves 0 + 3)
    (h32 : p.zkExtParams.roundDomain 0 ≤ 32)
    (idx : Fin (2 ^ p.zkExtParams.roundLeaves 0)) (u : Fin 8)
    {payload salt : ByteArray} {cols : Array (Array Goldilocks)}
    (hleaf : dbExtractMerkleLeaf D p.mode.leafDomain root0 (p.zkExtParams.roundLeaves 0) idx.val =
      some (payload ++ salt))
    (hpSz : payload.size = (p.numCols + 5) * 8 * 8) (hsSz : salt.size = p.zkSaltBytes)
    (hdec : decodeBaseColsLeaf payload (p.numCols + 5) 8 = some cols) :
    dbExtractZkMaskCol D p root0
      (cosetDom0Pt (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0) idx u) =
    GoldilocksExt5.toModel
      ⟨(cols[p.numCols]!)[u.val]!, (cols[p.numCols + 1]!)[u.val]!, (cols[p.numCols + 2]!)[u.val]!,
       (cols[p.numCols + 3]!)[u.val]!, (cols[p.numCols + 4]!)[u.val]!⟩ := by
  classical
  have hex : ∃ q : Fin (2 ^ p.zkExtParams.roundLeaves 0) × Fin 8,
      cosetDom0Pt (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0) q.1 q.2 =
      cosetDom0Pt (p.zkExtParams.roundDomain 0) (p.zkExtParams.roundLeaves 0) idx u := ⟨(idx, u), rfl⟩
  unfold dbExtractZkMaskCol
  dsimp only
  rw [dite_eq_left hex]
  have hp : hex.choose = (idx, u) := cosetDom0Pt_inj hdom h32 hex.choose_spec
  rw [hp, hleaf]
  have hszEq : (payload ++ salt).size = (p.numCols + 5) * 8 * 8 + p.zkSaltBytes := by
    rw [ByteArray.size_append, hpSz, hsSz]
  have hext : (payload ++ salt).extract 0 ((p.numCols + 5) * 8 * 8) = payload := by
    rw [← hpSz]; exact byteArray_extract_append_left payload salt
  unfold decodeRound0LeafBytes
  simp only [hszEq, beq_self_eq_true, ↓reduceIte, hext, hdec]

/-- Exact refinement of `whirRound0CombinedVals` in ZK mode (`p.foldingFactor = 3`). -/
theorem whirRound0CombinedVals_zk_refines {p : WhirParams} (hk3 : p.foldingFactor = 3)
    (cols : Array (Array Goldilocks)) (baseComb : Array GoldilocksExt5)
    (zookRho : GoldilocksExt5) (u : Fin 8) :
    GoldilocksExt5.toModel
      ((whirRound0CombinedVals p cols baseComb (some zookRho))[u.val]!) =
    GoldilocksExt5.toModel baseComb[u.val]! +
      GoldilocksExt5.toModel zookRho *
        GoldilocksExt5.toModel
          ⟨(cols[p.numCols]!)[u.val]!, (cols[p.numCols + 1]!)[u.val]!,
           (cols[p.numCols + 2]!)[u.val]!, (cols[p.numCols + 3]!)[u.val]!,
           (cols[p.numCols + 4]!)[u.val]!⟩ := by
  unfold whirRound0CombinedVals
  rw [hk3]
  let f : Array GoldilocksExt5 → ℕ → Array GoldilocksExt5 := fun out j =>
    let maskVal : GoldilocksExt5 :=
      ⟨(cols[p.numCols]!)[j]!, (cols[p.numCols + 1]!)[j]!, (cols[p.numCols + 2]!)[j]!,
       (cols[p.numCols + 3]!)[j]!, (cols[p.numCols + 4]!)[j]!⟩
    out.push (baseComb[j]!.add (zookRho.mul maskVal))
  have hloop : ∀ k : ℕ,
      ((List.range k).foldl f (Array.mkEmpty 8)).size = k ∧
      ∀ j (hj : j < k),
        ((List.range k).foldl f (Array.mkEmpty 8))[j]! =
          baseComb[j]!.add (zookRho.mul
            ⟨(cols[p.numCols]!)[j]!, (cols[p.numCols + 1]!)[j]!, (cols[p.numCols + 2]!)[j]!,
             (cols[p.numCols + 3]!)[j]!, (cols[p.numCols + 4]!)[j]!⟩) := by
    intro k
    induction k with
    | zero => exact ⟨by simp, fun _ h => by omega⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hget⟩ := ih
      dsimp only [f]
      refine ⟨by rw [Array.size_push, hsz], fun j hj => ?_⟩
      by_cases hlt : j < k
      · rw [getElem!_pos _ j (by rw [Array.size_push, hsz]; omega),
          Array.getElem_push_lt (by rw [hsz]; exact hlt),
          ← getElem!_pos _ j (by rw [hsz]; exact hlt)]
        exact hget j hlt
      · have heq : j = k := by omega
        subst heq
        set arr := (List.range j).foldl f (Array.mkEmpty 8)
        set elem : GoldilocksExt5 := baseComb[j]!.add (zookRho.mul
          ⟨(cols[p.numCols]!)[j]!, (cols[p.numCols + 1]!)[j]!, (cols[p.numCols + 2]!)[j]!,
           (cols[p.numCols + 3]!)[j]!, (cols[p.numCols + 4]!)[j]!⟩)
        rw [getElem!_pos (arr.push elem) j (by rw [Array.size_push, hsz]; omega)]
        have hidx : (arr.push elem)[j]'(by rw [Array.size_push, hsz]; omega) =
            (arr.push elem)[arr.size]'(by simp) := by
          congr 1; exact hsz.symm
        rw [hidx, Array.getElem_push_eq]
  have h8 := (hloop 8).2 u.val u.isLt
  change GoldilocksExt5.toModel (((List.range 8).foldl f (Array.mkEmpty 8))[u.val]!) = _
  rw [h8]
  change GoldilocksExt5.toModel (baseComb[u.val]! + zookRho * _) = _
  rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul]

end Cryptix.CertiWHIR.Qrom
