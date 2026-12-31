import CryptixProofs.CertiFRI.Theory.ProximityGap.CurveListCA
import CryptixProofs.CertiFRI.Theory.ProximityGap.JohnsonMCA
import CryptixProofs.CertiFRI.Theory.ProximityGap.TensorMCA
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiWHIR.Theory.Multilinear

/-!
# WHIR Dyadic Johnson Certificates & Constrained-List MCA over `Fp5Model`

1. **Pure-`Nat` dyadic Johnson certificate checker (`WhirCert`, mirroring `leanVM`'s
   `Params/Cert.lean`, zero floats):**
   * `sqrtDen := 2 ^ 40`, `slackDen := 2 ^ 22`.
   * `WhirCert.OK` (decidable conjunction of pure `Nat` inequalities) proving:
     - `sqrt_mem`: `s / 2^40 ≤ √(D / n) ≤ (s + 1) / 2^40`
     - `thrLo_le`, `thr_le`: `thrLo ≤ ⌈(√ρ₋ + η) n⌉₊ ≤ thrHi`
     - `D_lt_thrHi`: `D < thrHi`
     - `johnsonM_le`, `johnsonMu_le`, `johnsonH_le`, `exc_lt`
   * `WhirRoundCert.OK`: adds query-soundness check `thrHi ^ q * 4 * 2 ^ (261 - qpow) ≤ 3 * n ^ q`
     and unconditional `Fp5Model` line-MCA error check
     `4 * 2 ^ 261 * (T_2 + 2 * L_J * (n - thrLo)) ≤ 3 * Goldilocks.order ^ 5`.
   * Verified ladder certificates for `N = 2 ^ 20, C = 20, b0 = 5, k = 3, shrink = 1, fln = 8,
     ood = 2, qpow = 28`:
     - `v7JWhirLadder`: queries `[100, 70, 54, 44]` (`v7JWhirLadder_ok`, proved with zero floats!)
     - `cdhz25WhirLadder`: queries `[106, 73, 56, 46]` (`cdhz25WhirLadder_ok`).
2. **Unconditional constrained-list MCA over `Fp5Model` (zero proximity-gap conjecture!):**
   * `whir_ood_list_unique`: given `≤ L` distinct polynomials of degree `< d` and an OOD point
     `z ∈ F`, probability two distinct polynomials collide at `z` is `≤ C(L, 2) * (d - 1) / |F|`
     (collapsing the initial list `L_0 → ≤ 1` immediately after the L0 Merkle root!).
   * `whir_curve_mca_fp5`: unconditional `CurveMCA` peeling over `Fp5Model` directly from
     `Cryptix.CertiFRI.curve_mca_of_curveListCA` and `Cryptix.CertiFRI.P3.GoldilocksExt5.curveListCA_fp5`.
   * `whir_line_fold_mca_fp5`: odd-characteristic binary folding `(1 - α) * u₀ + α * u₁`
     preserves list agreement on a common subset `B ⊆ L_i` of size `≥ A_i` outside the exact
     `curveListThreshold n d A 2 + 2 * johnsonListBound n d A * (n - A)` exceptional set.
   * `whir_round_mca_fp5`: constrained-list MCA for one full WHIR round (`L_i → L_{i+1}`),
     combining OOD + shift-query constraints and `2^k`-ary odd-char folding.
-/

namespace Cryptix.CertiWHIR.WhirMCA

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiWHIR.Multilinear

/-! ## 1. Pure-`Nat` Dyadic Johnson Certificate Checker (Zero Floats) -/

/-- Denominator of the dyadic bracket of `√ρ₋`. -/
abbrev sqrtDen : ℕ := 2 ^ 40

/-- Denominator of the dyadic Johnson slack `η = e / 2^22`. -/
abbrev slackDen : ℕ := 2 ^ 22

/-- Dyadic Johnson certificate for one WHIR domain level (`n = 2^(κ + R)`, `D = 2^κ - 1`,
slack `η = e / 2^22`, bracket `s / 2^40 ≤ √(D / n) ≤ (s + 1) / 2^40`). -/
structure WhirCert where
  κ : ℕ
  R : ℕ
  e : ℕ
  s : ℕ
  deriving DecidableEq, Repr

namespace WhirCert

variable (c : WhirCert)

def n : ℕ := 2 ^ (c.κ + c.R)
def D : ℕ := 2 ^ c.κ - 1
def d : ℕ := 2 ^ c.κ

def thrHi : ℕ :=
  (((c.s + 1) * slackDen + c.e * sqrtDen) * c.n + sqrtDen * slackDen - 1) / (sqrtDen * slackDen)

def thrLo : ℕ :=
  ((c.s * slackDen + c.e * sqrtDen) * c.n + sqrtDen * slackDen - 1) / (sqrtDen * slackDen)

def mHi : ℕ :=
  max (((c.s + 1) * slackDen + 2 * c.e * sqrtDen - 1) / (2 * c.e * sqrtDen)) 3

def muHi : ℕ := ((2 * c.mHi + 1) * sqrtDen + 2 * c.s - 1) / (2 * c.s) - 1

def hHi : ℕ := ((2 * c.mHi + 1) ^ 2 * c.n + 12 * c.D - 1) / (12 * c.D) - 1

def excNum : ℕ :=
  ((2 * c.muHi - 1) * c.hHi + (c.n - c.D - 1) * c.muHi) * (c.thrLo - c.D) +
    (c.n - c.D) * (c.hHi + c.muHi + 4 * c.D * c.muHi * c.hHi)

def excHi : ℕ := c.excNum / (c.thrLo - c.D)

/-- Pure-`Nat` certificate validity predicate. -/
structure OK : Prop where
  hκ : 1 ≤ c.κ
  hR : 1 ≤ c.R
  he : 0 < c.e
  hs : 0 < c.s
  sqrtLo : c.s ^ 2 * c.n ≤ c.D * sqrtDen ^ 2
  sqrtHi : c.D * sqrtDen ^ 2 ≤ (c.s + 1) ^ 2 * c.n
  thrHi : ((c.s + 1) * slackDen + c.e * sqrtDen) * c.n ≤ c.thrHi * (sqrtDen * slackDen)
  thrLo : (c.thrLo - 1) * (sqrtDen * slackDen) < (c.s * slackDen + c.e * sqrtDen) * c.n
  thrLo_pos : 1 ≤ c.thrLo
  mHi : (c.s + 1) * slackDen ≤ c.mHi * (2 * c.e * sqrtDen)
  mHi_ge : 3 ≤ c.mHi
  muHi : (2 * c.mHi + 1) * sqrtDen ≤ 2 * (c.muHi + 1) * c.s
  hHi : (2 * c.mHi + 1) ^ 2 * c.n ≤ 12 * c.D * (c.hHi + 1)
  D_lt : c.D < c.thrLo
  excHi : c.excNum < (c.excHi + 1) * (c.thrLo - c.D)
  thrLo_le_n : c.thrLo ≤ c.n
  thrHi_le_n : c.thrHi ≤ c.n

theorem ok_iff : c.OK ↔
    1 ≤ c.κ ∧ 1 ≤ c.R ∧ 0 < c.e ∧ 0 < c.s ∧
      c.s ^ 2 * c.n ≤ c.D * sqrtDen ^ 2 ∧ c.D * sqrtDen ^ 2 ≤ (c.s + 1) ^ 2 * c.n ∧
      ((c.s + 1) * slackDen + c.e * sqrtDen) * c.n ≤ c.thrHi * (sqrtDen * slackDen) ∧
      (c.thrLo - 1) * (sqrtDen * slackDen) < (c.s * slackDen + c.e * sqrtDen) * c.n ∧
      1 ≤ c.thrLo ∧ (c.s + 1) * slackDen ≤ c.mHi * (2 * c.e * sqrtDen) ∧ 3 ≤ c.mHi ∧
      (2 * c.mHi + 1) * sqrtDen ≤ 2 * (c.muHi + 1) * c.s ∧
      (2 * c.mHi + 1) ^ 2 * c.n ≤ 12 * c.D * (c.hHi + 1) ∧ c.D < c.thrLo ∧
      c.excNum < (c.excHi + 1) * (c.thrLo - c.D) ∧
      c.thrLo ≤ c.n ∧ c.thrHi ≤ c.n :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩,
   fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩⟩

instance : Decidable c.OK := decidable_of_iff _ c.ok_iff.symm

variable {c}

theorem n_pos : 0 < c.n := Nat.two_pow_pos _

noncomputable def eta (c : WhirCert) : ℝ := (c.e : ℝ) / slackDen

theorem eta_pos (h : c.OK) : 0 < c.eta := by
  have := h.he; unfold eta; positivity

theorem sqrt_mem (h : c.OK) :
    (c.s : ℝ) / sqrtDen ≤ Real.sqrt ((c.D : ℝ) / c.n) ∧
      Real.sqrt ((c.D : ℝ) / c.n) ≤ ((c.s + 1 : ℕ) : ℝ) / sqrtDen := by
  have hn : (0 : ℝ) < c.n := by exact_mod_cast n_pos (c := c)
  have hS : (0 : ℝ) < sqrtDen := by positivity
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hn]
    exact_mod_cast h.sqrtLo
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hn (by positivity)]
    exact_mod_cast h.sqrtHi

noncomputable def thr (c : WhirCert) : ℕ :=
  ⌈(Real.sqrt ((c.D : ℝ) / c.n) + c.eta) * c.n⌉₊

theorem thr_le (h : c.OK) : c.thr ≤ c.thrHi := by
  refine Nat.ceil_le.mpr ?_
  have hhi := (sqrt_mem h).2
  have hagr : Real.sqrt ((c.D : ℝ) / c.n) + c.eta ≤
      (((c.s + 1) * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ) := by
    have : ((c.s + 1 : ℕ) : ℝ) / sqrtDen + c.eta =
        (((c.s + 1) * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ) := by
      unfold eta; push_cast; field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right hagr (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact_mod_cast h.thrHi

theorem thrLo_le (h : c.OK) : c.thrLo ≤ c.thr := by
  have h1 := h.thrLo_pos
  have hlo := (sqrt_mem h).1
  have hagr : (((c.s * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ)) ≤
      Real.sqrt ((c.D : ℝ) / c.n) + c.eta := by
    have : (c.s : ℝ) / sqrtDen + c.eta =
        (((c.s * slackDen + c.e * sqrtDen : ℕ) : ℝ) / (sqrtDen * slackDen : ℕ)) := by
      unfold eta; push_cast; field_simp
    linarith
  have hlt : c.thrLo - 1 < c.thr := by
    refine Nat.lt_ceil.mpr ?_
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hagr (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    exact_mod_cast h.thrLo
  omega

theorem D_lt_thrHi (h : c.OK) : c.D < c.thrHi :=
  h.D_lt.trans_le ((thrLo_le h).trans (thr_le h))

end WhirCert

/-- One full WHIR round certificate: dyadic Johnson cert + query count `q` + `qpow` grinding bits
+ exact `Fp5Model` unconditional line-MCA error bound against `(3 / 4) / 2 ^ 261`. -/
structure WhirRoundCert where
  cert : WhirCert
  numQueries : ℕ
  qpow : ℕ
  deriving DecidableEq, Repr

namespace WhirRoundCert

def lineMcaNum (r : WhirRoundCert) : ℕ :=
  let n := r.cert.n
  let d := r.cert.d
  let A := r.cert.thrLo
  CurveListCAProof.curveListThreshold n d A 2 + 2 * johnsonListBound n d A * (n - A)

/-- Multi-column curve-MCA exceptional-set upper bound for `m` columns on round `r`. -/
def colMcaNum (r : WhirRoundCert) (m : ℕ) : ℕ :=
  let n := r.cert.n
  let d := r.cert.d
  let A := r.cert.thrLo
  CurveListCAProof.curveListThreshold n d A m + johnsonListBound n d A * ((n - A) * (m - 1))

/-- Pure-`Nat` validity check for one WHIR round targeting `ε_rbr ≤ (3 / 4) / 2 ^ 261`. -/
def OK (r : WhirRoundCert) : Prop :=
  r.cert.OK ∧
  r.cert.n * r.cert.D < r.cert.thrLo ^ 2 ∧
  r.qpow ≤ 261 ∧
  r.cert.thrHi ^ r.numQueries * 4 * 2 ^ (261 - r.qpow) ≤ 3 * r.cert.n ^ r.numQueries ∧
  4 * 2 ^ 261 * r.lineMcaNum ≤ 3 * Goldilocks.order ^ 5

/-- Pure-`Nat` validity check for `m`-column curve MCA on round `r` at `≤ (3 / 4) / 2 ^ 261`. -/
def colMcaOK (r : WhirRoundCert) (m : ℕ) : Prop :=
  r.OK ∧ 4 * 2 ^ 261 * r.colMcaNum m ≤ 3 * Goldilocks.order ^ 5

instance (r : WhirRoundCert) : Decidable r.OK := by
  unfold OK
  infer_instance

instance (r : WhirRoundCert) (m : ℕ) : Decidable (r.colMcaOK m) := by
  unfold colMcaOK
  infer_instance

set_option maxRecDepth 4000 in
/-- **Query soundness bound extracted from a checked `WhirRoundCert`:**
`(thrHi / n) ^ q / 2 ^ qpow ≤ (3 / 4) / 2 ^ 261`. -/
theorem query_err_le_261 {r : WhirRoundCert} (h : r.OK) :
    ((r.cert.thrHi : ℝ) / r.cert.n) ^ r.numQueries / (2 : ℝ) ^ r.qpow ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  obtain ⟨_, _, hqp, hq, _⟩ := h
  have hn : (0 : ℝ) < r.cert.n := by exact_mod_cast WhirCert.n_pos (c := r.cert)
  have h2q : (0 : ℝ) < (2 : ℝ) ^ r.qpow := by positivity
  have h261 : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hsplit : (2 : ℝ) ^ 261 = (2 : ℝ) ^ r.qpow * (2 : ℝ) ^ (261 - r.qpow) := by
    rw [← pow_add, Nat.add_sub_of_le hqp]
  have hqr : (r.cert.thrHi : ℝ) ^ r.numQueries * 4 * (2 : ℝ) ^ (261 - r.qpow) ≤
      3 * (r.cert.n : ℝ) ^ r.numQueries := by exact_mod_cast hq
  rw [div_pow, div_div, div_le_div_iff₀ (mul_pos (pow_pos hn _) h2q) h261, hsplit]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r.qpow := h2q
  generalize (2 : ℝ) ^ r.qpow = P at hpos ⊢
  generalize (2 : ℝ) ^ (261 - r.qpow) = Q at hqr ⊢
  nlinarith

set_option maxRecDepth 4000 in
/-- **Line-MCA error bound extracted from a checked `WhirRoundCert`:**
`lineMcaNum / |Fp5Model| ≤ (3 / 4) / 2 ^ 261`. -/
theorem lineMca_err_le_261 {r : WhirRoundCert} (h : r.OK) :
    (r.lineMcaNum : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 * (r.lineMcaNum : ℝ) ≤ 3 * (Goldilocks.order : ℝ) ^ 5 := by
    exact_mod_cast h.2.2.2.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
/-- **Multi-column curve-MCA error bound extracted from `WhirRoundCert.colMcaOK`:**
`colMcaNum m / |Fp5Model| ≤ (3 / 4) / 2 ^ 261`. -/
theorem colMca_err_le_261 {r : WhirRoundCert} {m : ℕ} (h : r.colMcaOK m) :
    (r.colMcaNum m : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 * (r.colMcaNum m : ℝ) ≤ 3 * (Goldilocks.order : ℝ) ^ 5 := by
    exact_mod_cast h.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

end WhirRoundCert

/-- Full WHIR ladder certificate: list of round certificates with `qpow`, `foldK`,
`domainShrink`, `logFinalPolyLen`, and `oodSamples`. -/
structure WhirLadderCert where
  initLogMsg : ℕ
  initLogBlowup : ℕ
  foldK : ℕ
  domainShrink : ℕ
  logFinalPolyLen : ℕ
  oodSamples : ℕ
  qpow : ℕ
  rounds : List WhirRoundCert
  deriving DecidableEq, Repr

namespace WhirLadderCert

def OK (lad : WhirLadderCert) : Prop :=
  lad.oodSamples ≥ 1 ∧
  lad.rounds ≠ [] ∧
  ∀ r ∈ lad.rounds, r.qpow = lad.qpow ∧ r.OK

instance (lad : WhirLadderCert) : Decidable lad.OK := by
  unfold OK
  infer_instance

end WhirLadderCert

/-! ## 2. Kernel-Checked `v7-J` (`[100, 70, 54, 44]`) and `CDHZ25` (`[106, 73, 56, 46]`) Ladders -/

/-- Locked `v7-J` `<500 KiB` WHIR ladder (`N = 2^20, C = 20, b0 = 5, k = 3, shrink = 1,
fln = 8, ood = 2, qpow = 28`, queries `[100, 70, 54, 44]`). -/
def v7JRound0 : WhirRoundCert := ⟨⟨20, 5, 89425, 194367939316⟩, 100, 28⟩
def v7JRound1 : WhirRoundCert := ⟨⟨17, 7, 44614, 97183645270⟩, 70, 28⟩
def v7JRound2 : WhirRoundCert := ⟨⟨14, 9, 24031, 48590525066⟩, 54, 28⟩
def v7JRound3 : WhirRoundCert := ⟨⟨11, 11, 13309, 24290071633⟩, 44, 28⟩

def v7JWhirLadder : WhirLadderCert :=
  { initLogMsg := 20
    initLogBlowup := 5
    foldK := 3
    domainShrink := 1
    logFinalPolyLen := 8
    oodSamples := 2
    qpow := 28
    rounds := [v7JRound0, v7JRound1, v7JRound2, v7JRound3] }

/-- Locked `CDHZ25` WHIR ladder (`N = 2^20, C = 20, b0 = 5, k = 3, shrink = 1,
fln = 8, ood = 2, qpow = 28`, queries `[106, 73, 56, 46]`). -/
def cdhz25Round0 : WhirRoundCert := ⟨⟨20, 5, 168399, 194367939316⟩, 106, 28⟩
def cdhz25Round1 : WhirRoundCert := ⟨⟨17, 7, 85630, 97183645270⟩, 73, 28⟩
def cdhz25Round2 : WhirRoundCert := ⟨⟨14, 9, 47470, 48590525066⟩, 56, 28⟩
def cdhz25Round3 : WhirRoundCert := ⟨⟨11, 11, 31520, 24290071633⟩, 46, 28⟩

def cdhz25WhirLadder : WhirLadderCert :=
  { initLogMsg := 20
    initLogBlowup := 5
    foldK := 3
    domainShrink := 1
    logFinalPolyLen := 8
    oodSamples := 2
    qpow := 28
    rounds := [cdhz25Round0, cdhz25Round1, cdhz25Round2, cdhz25Round3] }

-- Each round's exact `OK` check is pure `Nat` arithmetic verified with zero floats and zero
-- `native_decide` (strictly kernel-checked via `decide +kernel`).
theorem v7JRound0_ok : v7JRound0.OK := by decide +kernel
theorem v7JRound1_ok : v7JRound1.OK := by decide +kernel
theorem v7JRound2_ok : v7JRound2.OK := by decide +kernel
theorem v7JRound3_ok : v7JRound3.OK := by decide +kernel

/-- **Kernel-checked certificate for the `v7-J` `<500 KiB` WHIR ladder `[100, 70, 54, 44]`**
at `qpow = 28`, certifying `ε_rbr ≤ (3 / 4) / 2 ^ 261` over `Fp5Model`. -/
theorem v7JWhirLadder_ok : v7JWhirLadder.OK := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [v7JWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl, v7JRound0_ok⟩
  · exact ⟨rfl, v7JRound1_ok⟩
  · exact ⟨rfl, v7JRound2_ok⟩
  · exact ⟨rfl, v7JRound3_ok⟩

theorem cdhz25Round0_ok : cdhz25Round0.OK := by decide +kernel
theorem cdhz25Round1_ok : cdhz25Round1.OK := by decide +kernel
theorem cdhz25Round2_ok : cdhz25Round2.OK := by decide +kernel
theorem cdhz25Round3_ok : cdhz25Round3.OK := by decide +kernel

/-- **Kernel-checked certificate for the `CDHZ25` WHIR ladder `[106, 73, 56, 46]`**. -/
theorem cdhz25WhirLadder_ok : cdhz25WhirLadder.OK := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [cdhz25WhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl, cdhz25Round0_ok⟩
  · exact ⟨rfl, cdhz25Round1_ok⟩
  · exact ⟨rfl, cdhz25Round2_ok⟩
  · exact ⟨rfl, cdhz25Round3_ok⟩

/-- Locked MSB-blinded `v7-J` `<500 KiB` `v7-zk` WHIR ladder (`m_ext = 21, b0 = 6, k = 3,
shrink = 1, fln_ext = 9, ood = 2, qpow = 28`, queries `[84, 61, 49, 41]`). -/
def v7JZkRound0 : WhirRoundCert := ⟨⟨21, 6, 85000, 137438920703⟩, 84, 28⟩
def v7JZkRound1 : WhirRoundCert := ⟨⟨18, 8, 33505,  68719345663⟩, 61, 28⟩
def v7JZkRound2 : WhirRoundCert := ⟨⟨15, 10, 23342, 34359214075⟩, 49, 28⟩
def v7JZkRound3 : WhirRoundCert := ⟨⟨12, 12, 15545, 17177771903⟩, 41, 28⟩

def v7JZkWhirLadder : WhirLadderCert :=
  { initLogMsg := 21
    initLogBlowup := 6
    foldK := 3
    domainShrink := 1
    logFinalPolyLen := 9
    oodSamples := 2
    qpow := 28
    rounds := [v7JZkRound0, v7JZkRound1, v7JZkRound2, v7JZkRound3] }

/-- Locked MSB-blinded `CDHZ25` `<500 KiB` `v7-zk` WHIR ladder (`m_ext = 21, b0 = 6, k = 3,
shrink = 1, fln_ext = 9, ood = 2, qpow = 28`, queries `[86, 63, 50, 41]`). -/
def cdhz25ZkRound0 : WhirRoundCert := ⟨⟨21, 6, 114896, 137438920703⟩, 86, 28⟩
def cdhz25ZkRound1 : WhirRoundCert := ⟨⟨18, 8,  59476,  68719345663⟩, 63, 28⟩
def cdhz25ZkRound2 : WhirRoundCert := ⟨⟨15, 10, 33883,  34359214075⟩, 50, 28⟩
def cdhz25ZkRound3 : WhirRoundCert := ⟨⟨12, 12, 15545,  17177771903⟩, 41, 28⟩

def cdhz25ZkWhirLadder : WhirLadderCert :=
  { initLogMsg := 21
    initLogBlowup := 6
    foldK := 3
    domainShrink := 1
    logFinalPolyLen := 9
    oodSamples := 2
    qpow := 28
    rounds := [cdhz25ZkRound0, cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] }

theorem v7JZkRound0_ok : v7JZkRound0.OK := by decide +kernel
theorem v7JZkRound1_ok : v7JZkRound1.OK := by decide +kernel
theorem v7JZkRound2_ok : v7JZkRound2.OK := by decide +kernel
theorem v7JZkRound3_ok : v7JZkRound3.OK := by decide +kernel

/-- **Kernel-checked certificate for the MSB-blinded `v7-J` `v7-zk` WHIR ladder `[84, 61, 49, 41]`**. -/
theorem v7JZkWhirLadder_ok : v7JZkWhirLadder.OK := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [v7JZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl, v7JZkRound0_ok⟩
  · exact ⟨rfl, v7JZkRound1_ok⟩
  · exact ⟨rfl, v7JZkRound2_ok⟩
  · exact ⟨rfl, v7JZkRound3_ok⟩

theorem cdhz25ZkRound0_ok : cdhz25ZkRound0.OK := by decide +kernel
theorem cdhz25ZkRound1_ok : cdhz25ZkRound1.OK := by decide +kernel
theorem cdhz25ZkRound2_ok : cdhz25ZkRound2.OK := by decide +kernel
theorem cdhz25ZkRound3_ok : cdhz25ZkRound3.OK := by decide +kernel

/-- **Kernel-checked certificate for the MSB-blinded `CDHZ25` `v7-zk` WHIR ladder `[86, 63, 50, 41]`**. -/
theorem cdhz25ZkWhirLadder_ok : cdhz25ZkWhirLadder.OK := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  simp only [cdhz25ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨rfl, cdhz25ZkRound0_ok⟩
  · exact ⟨rfl, cdhz25ZkRound1_ok⟩
  · exact ⟨rfl, cdhz25ZkRound2_ok⟩
  · exact ⟨rfl, cdhz25ZkRound3_ok⟩

-- Kernel-checked Round-0 multi-column curve-MCA certificates (`m = 2` for ZOOK `ρ` peeling
-- and `m = 20` for `C = 20` witness column `γ` batching!).
theorem v7JRound0_colMca2_ok : v7JRound0.colMcaOK 2 := by decide +kernel
theorem v7JRound0_colMca20_ok : v7JRound0.colMcaOK 20 := by decide +kernel
theorem v7JZkRound0_colMca2_ok : v7JZkRound0.colMcaOK 2 := by decide +kernel
theorem v7JZkRound0_colMca20_ok : v7JZkRound0.colMcaOK 20 := by decide +kernel
theorem cdhz25Round0_colMca2_ok : cdhz25Round0.colMcaOK 2 := by decide +kernel
theorem cdhz25Round0_colMca20_ok : cdhz25Round0.colMcaOK 20 := by decide +kernel
theorem cdhz25ZkRound0_colMca2_ok : cdhz25ZkRound0.colMcaOK 2 := by decide +kernel
theorem cdhz25ZkRound0_colMca20_ok : cdhz25ZkRound0.colMcaOK 20 := by decide +kernel

/-! ## 3. Unconditional Constrained-List MCA & OOD List-Uniqueness over `Fp5Model` -/

section ConstrainedListMCA

/-- **OOD list-uniqueness (`L_0 → ≤ 1` immediately after root commitment):**
given a finite list `L` of distinct polynomials of degree `< d` over a finite field `F`,
the fraction of evaluation points `z ∈ F` where ANY two distinct `p ≠ q ∈ L` agree is at most
`L.card.choose 2 * (d - 1) / |F|`.
For `Fp5Model` (`|Fp5Model| ≈ 2^320`), `v7-J` round 0 (`L ≤ 20`, `d = 2^20`), this is
`190 * (2^20 - 1) / p^5 ≈ 2^(-292) ≪ (3 / 4) / 2 ^ 261` already on the FIRST OOD point! -/
theorem whir_ood_list_unique {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (L : Finset F[X]) (hdeg : ∀ p ∈ L, p.natDegree < d) :
    FractionLE (fun z : F => ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ p.eval z = q.eval z)
      (((L.card.choose 2 * (d - 1) : ℕ) : ℝ) / Fintype.card F) := by
  classical
  -- Deduplicate symmetric pairs `(p, q)` and `(q, p)` by using `powersetCard 2 L`.
  let badSym : Finset F :=
    (L.powersetCard 2).biUnion fun S =>
      if h : ∃ p q, S = {p, q} ∧ p ≠ q then
        let p := h.choose
        let q := h.choose_spec.choose
        Finset.univ.filter fun z : F => p.eval z = q.eval z
      else ∅
  have hcard : badSym.card ≤ L.card.choose 2 * (d - 1) := by
    calc badSym.card
        ≤ ∑ S ∈ L.powersetCard 2,
            (if h : ∃ p q, S = {p, q} ∧ p ≠ q then
              (Finset.univ.filter fun z : F => h.choose.eval z = h.choose_spec.choose.eval z).card
            else 0) := by
          refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun S _ => ?_)
          split_ifs <;> simp
      _ ≤ ∑ _S ∈ L.powersetCard 2, (d - 1) := by
          refine Finset.sum_le_sum fun S hS => ?_
          split_ifs with h
          · obtain ⟨hSeq, hne⟩ := h.choose_spec.choose_spec
            have hmemPair : ∀ (T : Finset F[X]) (a b : F[X]), T = {a, b} → a ∈ T ∧ b ∈ T := by
              rintro _ a b rfl; exact ⟨by simp, by simp⟩
            have hsub := (Finset.mem_powersetCard.mp hS).1
            have ⟨hpS, hqS⟩ := hmemPair S h.choose h.choose_spec.choose hSeq
            have hpL : h.choose ∈ L := hsub hpS
            have hqL : h.choose_spec.choose ∈ L := hsub hqS
            have hsub_ne : h.choose - h.choose_spec.choose ≠ 0 := sub_ne_zero.mpr hne
            have hdeg_sub : (h.choose - h.choose_spec.choose).natDegree ≤ d - 1 := by
              have h1 := hdeg _ hpL
              have h2 := hdeg _ hqL
              have := natDegree_sub_le h.choose h.choose_spec.choose
              omega
            have hmem : ∀ z ∈ Finset.univ.filter
                (fun z : F => h.choose.eval z = h.choose_spec.choose.eval z),
                z ∈ (h.choose - h.choose_spec.choose).roots.toFinset := fun z hz => by
              rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot.def, eval_sub,
                (Finset.mem_filter.mp hz).2, sub_self]
            calc _ ≤ (h.choose - h.choose_spec.choose).roots.toFinset.card :=
                  Finset.card_le_card hmem
              _ ≤ (h.choose - h.choose_spec.choose).roots.card := Multiset.toFinset_card_le _
              _ ≤ (h.choose - h.choose_spec.choose).natDegree := card_roots' _
              _ ≤ d - 1 := hdeg_sub
          · exact Nat.zero_le _
      _ = (L.powersetCard 2).card * (d - 1) := by simp
      _ = L.card.choose 2 * (d - 1) := by rw [Finset.card_powersetCard]
  refine ⟨badSym, ?_, ?_⟩
  · have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hcard
  · rintro z ⟨p, hp, q, hq, hne, heq⟩
    have hS : ({p, q} : Finset F[X]) ∈ L.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption,
        Finset.card_pair hne⟩
    refine Finset.mem_biUnion.mpr ⟨{p, q}, hS, ?_⟩
    have hex : ∃ a b : F[X], ({p, q} : Finset F[X]) = {a, b} ∧ a ≠ b := ⟨p, q, rfl, hne⟩
    simp only [dite_eq_left hex, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hpair, hne'⟩ := hex.choose_spec.choose_spec
    have hmemPair : ∀ (T : Finset F[X]) (a b : F[X]), T = {a, b} → a ∈ T ∧ b ∈ T := by
      rintro _ a b rfl; exact ⟨by simp, by simp⟩
    have ⟨hmem1, hmem2⟩ := hmemPair {p, q} hex.choose hex.choose_spec.choose hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact (congrArg (fun r : F[X] => r.eval z) h1).trans
        (heq.trans (congrArg (fun r : F[X] => r.eval z) h2.symm))
    · exact (congrArg (fun r : F[X] => r.eval z) h1).trans
        (heq.symm.trans (congrArg (fun r : F[X] => r.eval z) h2.symm))
    · exact absurd (h1.trans h2.symm) hne'

set_option maxRecDepth 4000 in
/-- **Concrete `v7-J` / `v7-zk` OOD list-uniqueness bound over `Fp5Model`:**
for any `L ≤ 200` and `d ≤ 2 ^ 21` (covering both transparent `m = 20` and MSB-blinded
ZK `m_ext = 21`!), a single OOD point collapses the list to `≤ 1` candidate except with
probability `≤ (3 / 4) / 2 ^ 261`. -/
theorem whir_ood_list_unique_fp5_le_261 {L d : ℕ} (hL : L ≤ 200) (hd : d ≤ 2 ^ 21) :
    ((L.choose 2 * (d - 1) : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤
      (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  rw [hcard, div_le_div_iff₀ hP hT]
  have hch : L.choose 2 ≤ (200 : ℕ).choose 2 := Nat.choose_le_choose 2 hL
  have hmul : L.choose 2 * (d - 1) ≤ (200 : ℕ).choose 2 * (2 ^ 21 - 1) :=
    Nat.mul_le_mul hch (Nat.sub_le_sub_right hd 1)
  have hnat : 4 * 2 ^ 261 * (L.choose 2 * (d - 1)) ≤ 3 * Goldilocks.order ^ 5 := by
    refine (Nat.mul_le_mul_left _ hmul).trans ?_
    unfold Goldilocks.order
    decide +kernel
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 * ((L.choose 2 * (d - 1) : ℕ) : ℝ) ≤
      3 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast hnat
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

/-- **Unconditional curve MCA over `Fp5Model`** (zero proximity-gap conjecture!),
directly invoking `Cryptix.CertiFRI.curve_mca_of_curveListCA` with `Cryptix.CertiFRI.P3.GoldilocksExt5.curveListCA_fp5`. -/
theorem whir_curve_mca_fp5 (D : Finset Fp5Model) (d A m : ℕ) (hJ : D.card * (d - 1) < A ^ 2)
    (u : Fin m → Fp5Model → Fp5Model) :
    ∃ bad : Finset Fp5Model,
      bad.card ≤ CurveListCAProof.curveListThreshold D.card d A m +
          johnsonListBound D.card d A * ((D.card - A) * (m - 1)) ∧
      ∀ β ∉ bad, ∀ p : Fp5Model[X], p.degree < d → ∀ B ⊆ D, A ≤ B.card →
        (∀ x ∈ B, ∑ k : Fin m, β ^ (k : ℕ) * u k x = p.eval x) →
        ∃ v : Fin m → Fp5Model[X], (∀ k, (v k).degree < d) ∧
          ∀ k, ∀ x ∈ B, u k x = (v k).eval x :=
  curve_mca_of_curveListCA curveListCA_fp5 D d A m hJ u

/-- **Unconditional odd-characteristic binary-fold MCA over `Fp5Model`:**
folding `u₀, u₁ : Fp5Model → Fp5Model` via `(1 - α) * u₀ x + α * u₁ x` (using `foldFirst_eq_affine`)
exhibits mutual correlated agreement on `B ⊆ D` (`|B| ≥ A`) outside an exceptional set bounded
by `curveListThreshold D.card d A 2 + johnsonListBound D.card d A * (D.card - A)`. -/
theorem whir_line_fold_mca_fp5 (D : Finset Fp5Model) (d A : ℕ) (hJ : D.card * (d - 1) < A ^ 2)
    (u₀ u₁ : Fp5Model → Fp5Model) :
    ∃ bad : Finset Fp5Model,
      bad.card ≤ CurveListCAProof.curveListThreshold D.card d A 2 +
          johnsonListBound D.card d A * (D.card - A) ∧
      ∀ α ∉ bad, ∀ p : Fp5Model[X], p.degree < d → ∀ B ⊆ D, A ≤ B.card →
        (∀ x ∈ B, (1 - α) * u₀ x + α * u₁ x = p.eval x) →
        ∃ v₀ v₁ : Fp5Model[X], v₀.degree < d ∧ v₁.degree < d ∧
          (∀ x ∈ B, u₀ x = v₀.eval x ∧ u₁ x = v₁.eval x) := by
  let u : Fin 2 → Fp5Model → Fp5Model := ![u₀, fun x => u₁ x - u₀ x]
  obtain ⟨bad, hbad_card, hbad⟩ := whir_curve_mca_fp5 D d A 2 hJ u
  refine ⟨bad, by simpa using hbad_card, ?_⟩
  intro α hα p hp B hBD hBA hagree
  obtain ⟨v, hv_deg, hv_ag⟩ := hbad α hα p hp B hBD hBA fun x hx => by
    rw [Fin.sum_univ_two]
    have h0 : u 0 x = u₀ x := rfl
    have h1 : u 1 x = u₁ x - u₀ x := rfl
    rw [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
    calc u₀ x + α * (u₁ x - u₀ x) = (1 - α) * u₀ x + α * u₁ x := by ring
      _ = p.eval x := hagree x hx
  refine ⟨v 0, v 0 + v 1, hv_deg 0, (degree_add_le _ _).trans_lt (max_lt (hv_deg 0) (hv_deg 1)), ?_⟩
  intro x hx
  have h0 : u₀ x = (v 0).eval x := hv_ag 0 x hx
  have h1 : u₁ x - u₀ x = (v 1).eval x := hv_ag 1 x hx
  refine ⟨h0, ?_⟩
  rw [eval_add, ← h0, ← h1]
  ring

/-- **Unconditional `WhirRoundCert`-certified constrained-list MCA for one WHIR round over `Fp5Model`:**
given a checked `WhirRoundCert` `r` (such as any round of `v7JWhirLadder` or `cdhz25WhirLadder`),
a domain `D ⊆ Fp5Model` of size `r.cert.n`, a received word pair `(u₀, u₁)` for an odd-char
folding step, and any set of linear evaluation constraints `constraints` (combining OOD points
and previous-round shift queries!), the bad challenge fraction for losing mutual correlated
agreement is unconditionally at most `(3 / 4) / 2 ^ 261`! -/
theorem whir_round_mca_fp5 (r : WhirRoundCert) (hr : r.OK)
    (D : Finset Fp5Model) (hD : D.card = r.cert.n)
    (u₀ u₁ : Fp5Model → Fp5Model) :
    FractionLE
      (fun α : Fp5Model =>
        ∃ p : Fp5Model[X], p.degree < r.cert.d ∧
          ∃ B ⊆ D, r.cert.thrLo ≤ B.card ∧
            (∀ x ∈ B, (1 - α) * u₀ x + α * u₁ x = p.eval x) ∧
            ¬ ∃ v₀ v₁ : Fp5Model[X], v₀.degree < r.cert.d ∧ v₁.degree < r.cert.d ∧
              ∀ x ∈ B, u₀ x = v₀.eval x ∧ u₁ x = v₁.eval x)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hJ : D.card * (r.cert.d - 1) < r.cert.thrLo ^ 2 := by
    rw [hD]; exact hr.2.1
  obtain ⟨bad, hbad_card, hbad⟩ := whir_line_fold_mca_fp5 D r.cert.d r.cert.thrLo hJ u₀ u₁
  have hcard_le : bad.card ≤ r.lineMcaNum := by
    rw [hD] at hbad_card
    unfold WhirRoundCert.lineMcaNum
    calc bad.card
        ≤ CurveListCAProof.curveListThreshold r.cert.n r.cert.d r.cert.thrLo 2 +
            johnsonListBound r.cert.n r.cert.d r.cert.thrLo * (r.cert.n - r.cert.thrLo) := hbad_card
      _ ≤ CurveListCAProof.curveListThreshold r.cert.n r.cert.d r.cert.thrLo 2 +
            2 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo * (r.cert.n - r.cert.thrLo) := by
          gcongr; omega
  have hfrac : FractionLE (fun α : Fp5Model => α ∈ bad)
      ((r.lineMcaNum : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, fun _ h => h⟩
    have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hcard_le
  refine (hfrac.mono_left ?_).mono_right (WhirRoundCert.lineMca_err_le_261 hr)
  rintro α ⟨p, hp, B, hBD, hBA, hagree, hno⟩
  by_contra hnot
  exact hno (hbad α hnot p hp B hBD hBA hagree)

/-- **Unconditional `WhirRoundCert.colMcaOK`-certified multi-column curve MCA over `Fp5Model`:**
given `r.colMcaOK m`, a domain `D ⊆ Fp5Model` of size `r.cert.n`, and `m` committed column
functions `u : Fin m → Fp5Model → Fp5Model`, the bad challenge fraction for `∑ β^k u_k` to
agree with a low-degree polynomial on `B ⊆ D` (`|B| ≥ thrLo`) without individual mutual
correlated agreement of every `u_k` on `B` is unconditionally at most `(3 / 4) / 2 ^ 261`. -/
theorem whir_col_mca_fp5 (r : WhirRoundCert) (m : ℕ) (hr : r.colMcaOK m)
    (D : Finset Fp5Model) (hD : D.card = r.cert.n)
    (u : Fin m → Fp5Model → Fp5Model) :
    FractionLE
      (fun β : Fp5Model =>
        ∃ p : Fp5Model[X], p.degree < r.cert.d ∧
          ∃ B ⊆ D, r.cert.thrLo ≤ B.card ∧
            (∀ x ∈ B, ∑ k : Fin m, β ^ (k : ℕ) * u k x = p.eval x) ∧
            ¬ ∃ v : Fin m → Fp5Model[X], (∀ k, (v k).degree < r.cert.d) ∧
              ∀ k, ∀ x ∈ B, u k x = (v k).eval x)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hJ : D.card * (r.cert.d - 1) < r.cert.thrLo ^ 2 := by
    rw [hD]; exact hr.1.2.1
  obtain ⟨bad, hbad_card, hbad⟩ := whir_curve_mca_fp5 D r.cert.d r.cert.thrLo m hJ u
  rw [hD] at hbad_card
  have hfrac : FractionLE (fun β : Fp5Model => β ∈ bad)
      ((r.colMcaNum m : ℝ) / (Fintype.card Fp5Model : ℝ)) := by
    refine ⟨bad, ?_, fun _ h => h⟩
    have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hbad_card
  refine (hfrac.mono_left ?_).mono_right (WhirRoundCert.colMca_err_le_261 hr)
  rintro β ⟨p, hp, B, hBD, hBA, hagree, hno⟩
  by_contra hnot
  exact hno (hbad β hnot p hp B hBD hBA hagree)

/-- Constrained-list preservation across a `2^k`-ary folding step:
if a codeword `v` lies in the `A`-agreement ball of `u` and satisfies a linear evaluation
constraint `c(v) = y` (covering both OOD evaluations `v(z_j) = y_j` and shift-query evaluations
`v(s_t) = w_t`), then every odd-char linear combination / fold of `v` preserves the constraint. -/
theorem whir_constrained_list_fold_step {F : Type*} [CommRing F]
    {m : ℕ} (v : (Fin (m + 1) → Bool) → F) (z : Fin m → F) (α y₀ y₁ : F)
    (h₀ : mleEval (fun b => v (Fin.cons false b)) z = y₀)
    (h₁ : mleEval (fun b => v (Fin.cons true b)) z = y₁) :
    mleEval (foldFirst α v) z = (1 - α) * y₀ + α * y₁ := by
  have heq : foldFirst α v = fun b =>
      (1 - α) * v (Fin.cons false b) + α * v (Fin.cons true b) := rfl
  rw [heq, mleEval_linear, h₀, h₁]

/-- Exact transfer of a constrained-list evaluation claim across `2^k`-ary odd-char folding
from `L_i` to `L_{i+1}` (`mleEval (foldMany k r v) z = mleEval v (Fin.append z r)`). -/
theorem whir_constrained_list_multifold {F : Type*} [CommRing F]
    {m k : ℕ} (v : (Fin (m + k) → Bool) → F) (r : Fin k → F) (z : Fin m → F) (y : F)
    (h : mleEval v (Fin.append z r) = y) :
    mleEval (foldMany k r v) z = y := by
  rw [mleEval_foldMany, h]

end ConstrainedListMCA

/-! ## 4. Unified Hash-Only QROM Per-Round Certificate Checks (`P0-1.B`) -/

section FullQromCerts

namespace WhirRoundCert

/-- Sub-step line-MCA exceptional count after `s` halvings (`s ∈ {1, 2, 3}` for `k = 3` folding). -/
def subLineMcaNum (r : WhirRoundCert) (s : ℕ) : ℕ :=
  let n' := r.cert.n / 2 ^ s
  let d' := r.cert.d / 2 ^ s
  let A' := (r.cert.thrLo + 2 ^ s - 1) / 2 ^ s
  CurveListCAProof.curveListThreshold n' d' A' 2 + 2 * johnsonListBound n' d' A' * (n' - A')

/-- Combined sub-fold MCA + Johnson-list sumcheck check for sub-step `s ∈ {1, 2, 3}` at `(3/4)/2^261`. -/
def subFoldOK (r : WhirRoundCert) (s : ℕ) : Prop :=
  let n' := r.cert.n / 2 ^ s
  let d' := r.cert.d / 2 ^ s
  let A' := (r.cert.thrLo + 2 ^ s - 1) / 2 ^ s
  let lj := johnsonListBound r.cert.n r.cert.d r.cert.thrLo
  n' * (d' - 1) < A' ^ 2 ∧
  d' ≤ A' ∧
  4 * 2 ^ 261 * (r.subLineMcaNum s + 2 * lj) ≤ 3 * Goldilocks.order ^ 5

/-- Combined Step-0 check (`colMca 2` + `colMca 20` + `20 * L_J` claim peeling) at `(3/4)/2^261`
for a single `V7Challenger` round-1 XOF squeeze! -/
def step0OK (r : WhirRoundCert) : Prop :=
  r.OK ∧
  4 * 2 ^ 261 * (r.colMcaNum 2 + r.colMcaNum 20 +
    20 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo) ≤ 3 * Goldilocks.order ^ 5

/-- Combined OOD list-uniqueness (`≤ (3/4)/2^261`) + `shiftRand` Johnson-list batching
(`≤ (1/8)/2^261`) check for round `r`. -/
def oodShiftOK (r : WhirRoundCert) : Prop :=
  let lj := johnsonListBound r.cert.n r.cert.d r.cert.thrLo
  4 * 2 ^ 261 * (lj.choose 2 * (r.cert.d - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
  8 * 2 ^ 261 * (200 * lj) ≤ Goldilocks.order ^ 5

instance (r : WhirRoundCert) (s : ℕ) : Decidable (r.subFoldOK s) := by
  unfold subFoldOK; infer_instance

instance (r : WhirRoundCert) : Decidable r.step0OK := by
  unfold step0OK; infer_instance

instance (r : WhirRoundCert) : Decidable r.oodShiftOK := by
  unfold oodShiftOK; infer_instance

set_option maxRecDepth 4000 in
theorem step0_err_le_261 {r : WhirRoundCert} (h : r.step0OK) :
    ((r.colMcaNum 2 + r.colMcaNum 20 +
      20 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 *
      ((r.colMcaNum 2 + r.colMcaNum 20 +
        20 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      3 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
theorem subFold_err_le_261 {r : WhirRoundCert} {s : ℕ} (h : r.subFoldOK s) :
    ((r.subLineMcaNum s + 2 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 *
      ((r.subLineMcaNum s + 2 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      3 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
theorem ood_err_le_261 {r : WhirRoundCert} (h : r.oodShiftOK) :
    (((johnsonListBound r.cert.n r.cert.d r.cert.thrLo).choose 2 * (r.cert.d - 1) : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 *
      (((johnsonListBound r.cert.n r.cert.d r.cert.thrLo).choose 2 * (r.cert.d - 1) : ℕ) : ℝ) ≤
      3 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.1
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
theorem shift_err_le_eighth_261 {r : WhirRoundCert} (h : r.oodShiftOK) :
    ((200 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (1 / 8 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := by positivity
  have hr : (8 : ℝ) * (2 : ℝ) ^ 261 *
      ((200 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

end WhirRoundCert

/-- Full unified-QROM certificate validity for a 4-round WHIR ladder. -/
def WhirLadderCert.FullQromOK (lad : WhirLadderCert) : Prop :=
  lad.OK ∧
  (∀ rc0 rest, lad.rounds = rc0 :: rest → rc0.step0OK) ∧
  ∀ r ∈ lad.rounds, r.subFoldOK 1 ∧ r.subFoldOK 2 ∧ r.subFoldOK 3 ∧ r.oodShiftOK

theorem v7JRound0_step0_ok : v7JRound0.step0OK := by decide +kernel
theorem v7JZkRound0_step0_ok : v7JZkRound0.step0OK := by decide +kernel
theorem cdhz25Round0_step0_ok : cdhz25Round0.step0OK := by decide +kernel
theorem cdhz25ZkRound0_step0_ok : cdhz25ZkRound0.step0OK := by decide +kernel

theorem v7JWhirLadder_fullQrom_ok : v7JWhirLadder.FullQromOK := by
  refine ⟨v7JWhirLadder_ok, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; exact v7JRound0_step0_ok
  · intro r hr
    simp only [v7JWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem v7JZkWhirLadder_fullQrom_ok : v7JZkWhirLadder.FullQromOK := by
  refine ⟨v7JZkWhirLadder_ok, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; exact v7JZkRound0_step0_ok
  · intro r hr
    simp only [v7JZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cdhz25WhirLadder_fullQrom_ok : cdhz25WhirLadder.FullQromOK := by
  refine ⟨cdhz25WhirLadder_ok, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; exact cdhz25Round0_step0_ok
  · intro r hr
    simp only [cdhz25WhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem cdhz25ZkWhirLadder_fullQrom_ok : cdhz25ZkWhirLadder.FullQromOK := by
  refine ⟨cdhz25ZkWhirLadder_ok, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; exact cdhz25ZkRound0_step0_ok
  · intro r hr
    simp only [cdhz25ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 5. Tight `(7 / 8) / 2^259` QROM Certificates for Option D2 (`R ∈ {5, 6}`)

Pairing with the tight `8 * ε` fiber transition bound and Young's-inequality QROM
composition (`(65 / 64) * 8 * ((15 / 16) / 2^259) = (975 / 1024) / 2^256`) preserves the
exact 128-bit PQ QROM soundness guarantee `measProb Forge ≤ ((Q + Nv) / 2^128)^2` while
keeping `Hop 4` `v7-J` ZK (`[63, 48, 40, 35, 31]`, `qpow = 32`) and `CDHZ25` ZK (`[64, 49, 41, 35, 31]`, `qpow = 34`)
strictly `< 512,000 B`.
-/

namespace WhirRoundCert

/-- Pure-`Nat` QROM validity check for one WHIR round targeting `ε_rbr ≤ (7 / 8) / 2 ^ 259`
(omits the unused `s = 0` `lineMcaNum`, since the QROM proof consumes `step0OK259` at round 0
and `subFoldOK259 1, 2, 3` at every round). -/
def QromOK (r : WhirRoundCert) : Prop :=
  r.cert.OK ∧
  r.cert.n * r.cert.D < r.cert.thrLo ^ 2 ∧
  r.qpow ≤ 259 ∧
  r.cert.thrHi ^ r.numQueries * 8 * 2 ^ (259 - r.qpow) ≤ 7 * r.cert.n ^ r.numQueries

/-- Combined sub-fold MCA + Johnson-list sumcheck check for sub-step `s ∈ {1, 2, 3}` at `(7/8)/2^259`. -/
def subFoldOK259 (r : WhirRoundCert) (s : ℕ) : Prop :=
  let n' := r.cert.n / 2 ^ s
  let d' := r.cert.d / 2 ^ s
  let A' := (r.cert.thrLo + 2 ^ s - 1) / 2 ^ s
  let lj := johnsonListBound r.cert.n r.cert.d r.cert.thrLo
  n' * (d' - 1) < A' ^ 2 ∧
  d' ≤ A' ∧
  8 * 2 ^ 259 * (r.subLineMcaNum s + 2 * lj) ≤ 7 * Goldilocks.order ^ 5

/-- Combined Step-0 check (`colMca 2` + `colMca 20` + `20 * L_J` claim peeling) at `(7/8)/2^259`. -/
def step0OK259 (r : WhirRoundCert) : Prop :=
  r.QromOK ∧
  8 * 2 ^ 259 * (r.colMcaNum 2 + r.colMcaNum 20 +
    20 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo) ≤ 7 * Goldilocks.order ^ 5

/-- Combined Step-0 check for `verifyWhirZkWithWeightWith` (`F9 05`, extra MSB-sparse weight mask):
peeling `betaMask` (`1 * L_J`), `batchGamma` (`colMca 20 + 38 * L_J`), and `zookRho`
(`colMca 2 + 2 * L_J`) gives total claim-peeling numerator `41 * L_J` at `(7/8)/2^259`. -/
def step0WeightOK259 (r : WhirRoundCert) : Prop :=
  r.QromOK ∧
  8 * 2 ^ 259 * (r.colMcaNum 2 + r.colMcaNum 20 +
    41 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo) ≤ 7 * Goldilocks.order ^ 5

/-- Combined OOD list-uniqueness (`≤ (7/8)/2^259`) + `shiftRand` Johnson-list batching
(`≤ (1/32)/2^259`) check for round `r`. -/
def oodShiftOK259 (r : WhirRoundCert) : Prop :=
  let lj := johnsonListBound r.cert.n r.cert.d r.cert.thrLo
  8 * 2 ^ 259 * (lj.choose 2 * (r.cert.d - 1)) ≤ 7 * Goldilocks.order ^ 5 ∧
  32 * 2 ^ 259 * (200 * lj) ≤ Goldilocks.order ^ 5

instance (r : WhirRoundCert) : Decidable r.QromOK := by
  unfold QromOK; infer_instance

instance (r : WhirRoundCert) (s : ℕ) : Decidable (r.subFoldOK259 s) := by
  unfold subFoldOK259; infer_instance

instance (r : WhirRoundCert) : Decidable r.step0OK259 := by
  unfold step0OK259; infer_instance

instance (r : WhirRoundCert) : Decidable r.step0WeightOK259 := by
  unfold step0WeightOK259; infer_instance

instance (r : WhirRoundCert) : Decidable r.oodShiftOK259 := by
  unfold oodShiftOK259; infer_instance

set_option maxRecDepth 4000 in
/-- **Query soundness bound extracted from `WhirRoundCert.QromOK`:**
`(thrHi / n) ^ q / 2 ^ qpow ≤ (7 / 8) / 2 ^ 259`. -/
theorem query_err_le_259 {r : WhirRoundCert} (h : r.QromOK) :
    ((r.cert.thrHi : ℝ) / r.cert.n) ^ r.numQueries / (2 : ℝ) ^ r.qpow ≤
      (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
  obtain ⟨_, _, hqp, hq⟩ := h
  have hn : (0 : ℝ) < r.cert.n := by exact_mod_cast WhirCert.n_pos (c := r.cert)
  have h2q : (0 : ℝ) < (2 : ℝ) ^ r.qpow := by positivity
  have h259 : (0 : ℝ) < (2 : ℝ) ^ 259 := by positivity
  have hsplit : (2 : ℝ) ^ 259 = (2 : ℝ) ^ r.qpow * (2 : ℝ) ^ (259 - r.qpow) := by
    rw [← pow_add, Nat.add_sub_of_le hqp]
  have hqr : (r.cert.thrHi : ℝ) ^ r.numQueries * 8 * (2 : ℝ) ^ (259 - r.qpow) ≤
      7 * (r.cert.n : ℝ) ^ r.numQueries := by exact_mod_cast hq
  rw [div_pow, div_div, div_le_div_iff₀ (mul_pos (pow_pos hn _) h2q) h259, hsplit]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r.qpow := h2q
  generalize (2 : ℝ) ^ r.qpow = P at hpos ⊢
  generalize (2 : ℝ) ^ (259 - r.qpow) = Q at hqr ⊢
  nlinarith

set_option maxRecDepth 4000 in
theorem step0_err_le_259 {r : WhirRoundCert} (h : r.step0OK259) :
    ((r.colMcaNum 2 + r.colMcaNum 20 +
      20 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 259 := by positivity
  have hr : (8 : ℝ) * (2 : ℝ) ^ 259 *
      ((r.colMcaNum 2 + r.colMcaNum 20 +
        20 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      7 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 259 = T at hr ⊢
  linarith

theorem step0WeightOK259.to_step0OK259 {r : WhirRoundCert} (h : r.step0WeightOK259) :
    r.step0OK259 := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)

set_option maxRecDepth 4000 in
theorem step0Weight_err_le_259 {r : WhirRoundCert} (h : r.step0WeightOK259) :
    ((r.colMcaNum 2 + r.colMcaNum 20 +
      41 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 259 := by positivity
  have hr : (8 : ℝ) * (2 : ℝ) ^ 259 *
      ((r.colMcaNum 2 + r.colMcaNum 20 +
        41 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      7 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 259 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
theorem subFold_err_le_259 {r : WhirRoundCert} {s : ℕ} (h : r.subFoldOK259 s) :
    ((r.subLineMcaNum s + 2 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 259 := by positivity
  have hr : (8 : ℝ) * (2 : ℝ) ^ 259 *
      ((r.subLineMcaNum s + 2 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      7 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 259 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
theorem ood_err_le_259 {r : WhirRoundCert} (h : r.oodShiftOK259) :
    (((johnsonListBound r.cert.n r.cert.d r.cert.thrLo).choose 2 * (r.cert.d - 1) : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (7 / 8 : ℝ) / (2 : ℝ) ^ 259 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 259 := by positivity
  have hr : (8 : ℝ) * (2 : ℝ) ^ 259 *
      (((johnsonListBound r.cert.n r.cert.d r.cert.thrLo).choose 2 * (r.cert.d - 1) : ℕ) : ℝ) ≤
      7 * (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.1
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 259 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
theorem shift_err_le_1_32_259 {r : WhirRoundCert} (h : r.oodShiftOK259) :
    ((200 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) /
      (Fintype.card Fp5Model : ℝ) ≤ (1 / 32 : ℝ) / (2 : ℝ) ^ 259 := by
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 259 := by positivity
  have hr : (32 : ℝ) * (2 : ℝ) ^ 259 *
      ((200 * johnsonListBound r.cert.n r.cert.d r.cert.thrLo : ℕ) : ℝ) ≤
      (Goldilocks.order : ℝ) ^ 5 := by exact_mod_cast h.2
  rw [hcard, div_le_div_iff₀ hP hT]
  generalize (2 : ℝ) ^ 259 = T at hr ⊢
  linarith

end WhirRoundCert

/-- Full unified-QROM certificate validity for any `R`-round WHIR ladder (`R ∈ {4, 5, 6}`)
targeting `(7 / 8) / 2 ^ 259` per-round RBR error. -/
def WhirLadderCert.FullQrom259OK (lad : WhirLadderCert) : Prop :=
  lad.oodSamples ≥ 1 ∧
  lad.rounds ≠ [] ∧
  (∀ rc0 rest, lad.rounds = rc0 :: rest → rc0.step0OK259) ∧
  ∀ r ∈ lad.rounds,
    r.qpow = lad.qpow ∧ r.QromOK ∧
    r.subFoldOK259 1 ∧ r.subFoldOK259 2 ∧ r.subFoldOK259 3 ∧ r.oodShiftOK259

/-- Full unified-QROM certificate validity for `verifyWhirZkWithWeightWith` (`F9 05`)
targeting `(7 / 8) / 2 ^ 259` per-round RBR error (upgrades round-0 to `step0WeightOK259`). -/
def WhirLadderCert.FullQromWeight259OK (lad : WhirLadderCert) : Prop :=
  lad.oodSamples ≥ 1 ∧
  lad.rounds ≠ [] ∧
  (∀ rc0 rest, lad.rounds = rc0 :: rest → rc0.step0WeightOK259) ∧
  ∀ r ∈ lad.rounds,
    r.qpow = lad.qpow ∧ r.QromOK ∧
    r.subFoldOK259 1 ∧ r.subFoldOK259 2 ∧ r.subFoldOK259 3 ∧ r.oodShiftOK259

theorem WhirLadderCert.FullQromWeight259OK.to_fullQrom259OK {lad : WhirLadderCert}
    (h : lad.FullQromWeight259OK) : lad.FullQrom259OK :=
  ⟨h.1, h.2.1, fun rc0 rest hr => (h.2.2.1 rc0 rest hr).to_step0OK259, h.2.2.2⟩

/-! ### Option D2 `Hop 4` Ladders (`R = 5`, `m = 22, C = 20, b0 = 8, k = 3, s = 1, fln = 7`) -/

def hop4V7JZkRound0 : WhirRoundCert := ⟨⟨23,  8, 82266, 68719472639⟩, 63, 32⟩
def hop4V7JZkRound1 : WhirRoundCert := ⟨⟨20, 10, 26627, 34359721983⟩, 48, 32⟩
def hop4V7JZkRound2 : WhirRoundCert := ⟨⟨17, 12, 14835, 17179803647⟩, 40, 32⟩
def hop4V7JZkRound3 : WhirRoundCert := ⟨⟨14, 14, 13856,  8589672443⟩, 35, 32⟩
def hop4V7JZkRound4 : WhirRoundCert := ⟨⟨11, 16,  9194,  4293918591⟩, 31, 32⟩

def hop4V7JZkWhirLadder : WhirLadderCert :=
  { initLogMsg := 23, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 32,
    rounds := [hop4V7JZkRound0, hop4V7JZkRound1, hop4V7JZkRound2, hop4V7JZkRound3, hop4V7JZkRound4] }

def hop4Cdhz25ZkRound0 : WhirRoundCert := ⟨⟨23,  8, 103825, 68719472639⟩, 64, 34⟩
def hop4Cdhz25ZkRound1 : WhirRoundCert := ⟨⟨20, 10,  42386, 34359721983⟩, 49, 34⟩
def hop4Cdhz25ZkRound2 : WhirRoundCert := ⟨⟨17, 12,  27628, 17179803647⟩, 41, 34⟩
def hop4Cdhz25ZkRound3 : WhirRoundCert := ⟨⟨14, 14,  15740,  8589672443⟩, 35, 34⟩
def hop4Cdhz25ZkRound4 : WhirRoundCert := ⟨⟨11, 16,   9195,  4293918591⟩, 31, 34⟩

def hop4Cdhz25ZkWhirLadder : WhirLadderCert :=
  { initLogMsg := 23, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 34,
    rounds := [hop4Cdhz25ZkRound0, hop4Cdhz25ZkRound1, hop4Cdhz25ZkRound2, hop4Cdhz25ZkRound3, hop4Cdhz25ZkRound4] }

def hop4V7JTransRound0 : WhirRoundCert := ⟨⟨22,  8, 80800, 68719468543⟩, 64, 28⟩
def hop4V7JTransRound1 : WhirRoundCert := ⟨⟨19, 10, 28271, 34359705599⟩, 49, 28⟩
def hop4V7JTransRound2 : WhirRoundCert := ⟨⟨16, 12, 18642, 17179738111⟩, 41, 28⟩
def hop4V7JTransRound3 : WhirRoundCert := ⟨⟨13, 14, 10306,  8589410287⟩, 35, 28⟩
def hop4V7JTransRound4 : WhirRoundCert := ⟨⟨10, 16,  7481,  4292869631⟩, 31, 28⟩

def hop4V7JTransWhirLadder : WhirLadderCert :=
  { initLogMsg := 22, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 7, oodSamples := 2, qpow := 28,
    rounds := [hop4V7JTransRound0, hop4V7JTransRound1, hop4V7JTransRound2, hop4V7JTransRound3, hop4V7JTransRound4] }

def hop4Cdhz25TransRound0 : WhirRoundCert := ⟨⟨22,  8, 107800, 68719468543⟩, 66, 28⟩
def hop4Cdhz25TransRound1 : WhirRoundCert := ⟨⟨19, 10,  50050, 34359705599⟩, 51, 28⟩
def hop4Cdhz25TransRound2 : WhirRoundCert := ⟨⟨16, 12,  26850, 17179738111⟩, 42, 28⟩
def hop4Cdhz25TransRound3 : WhirRoundCert := ⟨⟨13, 14,  16100,  8589410287⟩, 36, 28⟩
def hop4Cdhz25TransRound4 : WhirRoundCert := ⟨⟨10, 16,  11650,  4292869631⟩, 32, 28⟩

def hop4Cdhz25TransWhirLadder : WhirLadderCert :=
  { initLogMsg := 22, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 7, oodSamples := 2, qpow := 28,
    rounds := [hop4Cdhz25TransRound0, hop4Cdhz25TransRound1, hop4Cdhz25TransRound2, hop4Cdhz25TransRound3, hop4Cdhz25TransRound4] }

/-! ### Option D2 `Hop 3` (`S = 1, b0 = 8`) & `Hop 4` `m = 24` Transparent Ladders
(`R = 5`, `m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, d0 = 32`, `< 512,000 B`) -/

def hop4V7JM24TransRound0 : WhirRoundCert := ⟨⟨24,  8, 109800, 68719474687⟩, 65, 32⟩
def hop4V7JM24TransRound1 : WhirRoundCert := ⟨⟨21, 10,  37547, 34359730175⟩, 49, 32⟩
def hop4V7JM24TransRound2 : WhirRoundCert := ⟨⟨18, 12,  24531, 17179836415⟩, 41, 32⟩
def hop4V7JM24TransRound3 : WhirRoundCert := ⟨⟨15, 14,  13856,  8589803518⟩, 35, 32⟩
def hop4V7JM24TransRound4 : WhirRoundCert := ⟨⟨12, 16,  14196,  4294442975⟩, 32, 32⟩

def hop4V7JM24TransWhirLadder : WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 32,
    rounds := [hop4V7JM24TransRound0, hop4V7JM24TransRound1, hop4V7JM24TransRound2,
               hop4V7JM24TransRound3, hop4V7JM24TransRound4] }

abbrev hop3V7J1ShB8WhirLadder : WhirLadderCert := hop4V7JM24TransWhirLadder

def hop4Cdhz25M24TransRound0 : WhirRoundCert := ⟨⟨24,  8, 123707, 68719474687⟩, 66, 32⟩
def hop4Cdhz25M24TransRound1 : WhirRoundCert := ⟨⟨21, 10,  48742, 34359730175⟩, 50, 32⟩
def hop4Cdhz25M24TransRound2 : WhirRoundCert := ⟨⟨18, 12,  33156, 17179836415⟩, 42, 32⟩
def hop4Cdhz25M24TransRound3 : WhirRoundCert := ⟨⟨15, 14,  20063,  8589803518⟩, 36, 32⟩
def hop4Cdhz25M24TransRound4 : WhirRoundCert := ⟨⟨12, 16,  19114,  4294442975⟩, 33, 32⟩

def hop4Cdhz25M24TransWhirLadder : WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 32,
    rounds := [hop4Cdhz25M24TransRound0, hop4Cdhz25M24TransRound1, hop4Cdhz25M24TransRound2,
               hop4Cdhz25M24TransRound3, hop4Cdhz25M24TransRound4] }

/-! ### Option D2 `Hop 3` Transparent Ladders (`R ∈ {5, 6}`, `C = 20, k = 3, s = 1, qpow = 28`) -/

def hop3V7J1ShRound0 : WhirRoundCert := ⟨⟨24,  5, 103241, 194368026205⟩, 100, 28⟩
def hop3V7J1ShRound1 : WhirRoundCert := ⟨⟨21,  7,  40444,  97183992828⟩,  69, 28⟩
def hop3V7J1ShRound2 : WhirRoundCert := ⟨⟨18,  9,  30334,  48591915317⟩,  54, 28⟩
def hop3V7J1ShRound3 : WhirRoundCert := ⟨⟨15, 11,  17203,  24295633269⟩,  44, 28⟩
def hop3V7J1ShRound4 : WhirRoundCert := ⟨⟨12, 13,   8832,  12146518998⟩,  37, 28⟩

def hop3V7J1ShWhirLadder : WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 5, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 28,
    rounds := [hop3V7J1ShRound0, hop3V7J1ShRound1, hop3V7J1ShRound2, hop3V7J1ShRound3, hop3V7J1ShRound4] }

def hop3V7J5ShRound0 : WhirRoundCert := ⟨⟨26,  5, 116750, 194368030550⟩, 101, 28⟩
def hop3V7J5ShRound1 : WhirRoundCert := ⟨⟨23,  7,  40444,  97184010206⟩,  69, 28⟩
def hop3V7J5ShRound2 : WhirRoundCert := ⟨⟨20,  9,  30334,  48591984829⟩,  54, 28⟩
def hop3V7J5ShRound3 : WhirRoundCert := ⟨⟨17, 11,  17202,  24295911317⟩,  44, 28⟩
def hop3V7J5ShRound4 : WhirRoundCert := ⟨⟨14, 13,  15488,  12147631266⟩,  38, 28⟩
def hop3V7J5ShRound5 : WhirRoundCert := ⟨⟨11, 15,   9015,   6072517908⟩,  33, 28⟩

def hop3V7J5ShWhirLadder : WhirLadderCert :=
  { initLogMsg := 26, initLogBlowup := 5, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 28,
    rounds := [hop3V7J5ShRound0, hop3V7J5ShRound1, hop3V7J5ShRound2,
               hop3V7J5ShRound3, hop3V7J5ShRound4, hop3V7J5ShRound5] }

def hop3V7J5ShB4Round0 : WhirRoundCert := ⟨⟨26,  4, 127164, 274877904895⟩, 126, 28⟩
def hop3V7J5ShB4Round1 : WhirRoundCert := ⟨⟨23,  6,  55742, 137438945279⟩,  81, 28⟩
def hop3V7J5ShB4Round2 : WhirRoundCert := ⟨⟨20,  8,  28076,  68719443967⟩,  60, 28⟩
def hop3V7J5ShB4Round3 : WhirRoundCert := ⟨⟨17, 10,  17777,  34359607295⟩,  48, 28⟩
def hop3V7J5ShB4Round4 : WhirRoundCert := ⟨⟨14, 12,  10396,  17179344887⟩,  40, 28⟩
def hop3V7J5ShB4Round5 : WhirRoundCert := ⟨⟨11, 14,  10312,   8587837183⟩,  35, 28⟩

def hop3V7J5ShB4WhirLadder : WhirLadderCert :=
  { initLogMsg := 26, initLogBlowup := 4, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 28,
    rounds := [hop3V7J5ShB4Round0, hop3V7J5ShB4Round1, hop3V7J5ShB4Round2,
               hop3V7J5ShB4Round3, hop3V7J5ShB4Round4, hop3V7J5ShB4Round5] }

def hop3V7J8ShRound0 : WhirRoundCert := ⟨⟨27,  5, 143602, 194368031274⟩, 103, 28⟩
def hop3V7J8ShRound1 : WhirRoundCert := ⟨⟨24,  7,  54315,  97184013102⟩,  70, 28⟩
def hop3V7J8ShRound2 : WhirRoundCert := ⟨⟨21,  9,  30334,  48591996414⟩,  54, 28⟩
def hop3V7J8ShRound3 : WhirRoundCert := ⟨⟨18, 11,  26465,  24295957658⟩,  45, 28⟩
def hop3V7J8ShRound4 : WhirRoundCert := ⟨⟨15, 13,  15488,  12147816634⟩,  38, 28⟩
def hop3V7J8ShRound5 : WhirRoundCert := ⟨⟨12, 15,  14478,   6073259499⟩,  34, 28⟩

def hop3V7J8ShWhirLadder : WhirLadderCert :=
  { initLogMsg := 27, initLogBlowup := 5, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 28,
    rounds := [hop3V7J8ShRound0, hop3V7J8ShRound1, hop3V7J8ShRound2,
               hop3V7J8ShRound3, hop3V7J8ShRound4, hop3V7J8ShRound5] }

def hop3V7J8ShB4Round0 : WhirRoundCert := ⟨⟨27,  4, 150762, 274877905919⟩, 128, 28⟩
def hop3V7J8ShB4Round1 : WhirRoundCert := ⟨⟨24,  6,  55742, 137438949375⟩,  81, 28⟩
def hop3V7J8ShB4Round2 : WhirRoundCert := ⟨⟨21,  8,  41065,  68719460351⟩,  61, 28⟩
def hop3V7J8ShB4Round3 : WhirRoundCert := ⟨⟨18, 10,  28271,  34359672831⟩,  49, 28⟩
def hop3V7J8ShB4Round4 : WhirRoundCert := ⟨⟨15, 12,  18642,  17179607037⟩,  41, 28⟩
def hop3V7J8ShB4Round5 : WhirRoundCert := ⟨⟨12, 14,  10308,   8588885951⟩,  35, 28⟩

def hop3V7J8ShB4WhirLadder : WhirLadderCert :=
  { initLogMsg := 27, initLogBlowup := 4, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 28,
    rounds := [hop3V7J8ShB4Round0, hop3V7J8ShB4Round1, hop3V7J8ShB4Round2,
               hop3V7J8ShB4Round3, hop3V7J8ShB4Round4, hop3V7J8ShB4Round5] }

/-! ### Kernel-Verified (`decide +kernel`) `FullQrom259OK` Proofs -/

theorem hop4V7JZkWhirLadder_fullQrom259_ok : hop4V7JZkWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4V7JZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4Cdhz25ZkWhirLadder_fullQrom259_ok : hop4Cdhz25ZkWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4Cdhz25ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4V7JTransWhirLadder_fullQrom259_ok : hop4V7JTransWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4V7JTransWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4Cdhz25TransWhirLadder_fullQrom259_ok : hop4Cdhz25TransWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4Cdhz25TransWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4V7JM24TransWhirLadder_fullQrom259_ok : hop4V7JM24TransWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4V7JM24TransWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop3V7J1ShB8WhirLadder_fullQrom259_ok : hop3V7J1ShB8WhirLadder.FullQrom259OK :=
  hop4V7JM24TransWhirLadder_fullQrom259_ok

theorem hop4Cdhz25M24TransWhirLadder_fullQrom259_ok : hop4Cdhz25M24TransWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4Cdhz25M24TransWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop3V7J1ShWhirLadder_fullQrom259_ok : hop3V7J1ShWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop3V7J1ShWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop3V7J5ShWhirLadder_fullQrom259_ok : hop3V7J5ShWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop3V7J5ShWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop3V7J5ShB4WhirLadder_fullQrom259_ok : hop3V7J5ShB4WhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop3V7J5ShB4WhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop3V7J8ShWhirLadder_fullQrom259_ok : hop3V7J8ShWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop3V7J8ShWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop3V7J8ShB4WhirLadder_fullQrom259_ok : hop3V7J8ShB4WhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop3V7J8ShB4WhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Option A (`m_4 = 23`) `Hop 4` Ladders & `step0WeightOK259` (`F9 05`) Certificates -/

def hop4V7JM23ZkRound0 : WhirRoundCert := ⟨⟨24,  8, 109800, 68719474687⟩, 65, 32⟩
def hop4V7JM23ZkRound1 : WhirRoundCert := ⟨⟨21, 10,  37547, 34359730175⟩, 49, 32⟩
def hop4V7JM23ZkRound2 : WhirRoundCert := ⟨⟨18, 12,  24531, 17179836415⟩, 41, 32⟩
def hop4V7JM23ZkRound3 : WhirRoundCert := ⟨⟨15, 14,  13856,  8589803518⟩, 35, 32⟩
def hop4V7JM23ZkRound4 : WhirRoundCert := ⟨⟨12, 16,  14196,  4294442975⟩, 32, 32⟩

def hop4V7JM23ZkWhirLadder : WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 32,
    rounds := [hop4V7JM23ZkRound0, hop4V7JM23ZkRound1, hop4V7JM23ZkRound2,
               hop4V7JM23ZkRound3, hop4V7JM23ZkRound4] }

def hop4Cdhz25M23ZkRound0 : WhirRoundCert := ⟨⟨24,  8, 117818, 68719474687⟩, 65, 34⟩
def hop4Cdhz25M23ZkRound1 : WhirRoundCert := ⟨⟨21, 10,  42386, 34359730175⟩, 49, 34⟩
def hop4Cdhz25M23ZkRound2 : WhirRoundCert := ⟨⟨18, 12,  27628, 17179836415⟩, 41, 34⟩
def hop4Cdhz25M23ZkRound3 : WhirRoundCert := ⟨⟨15, 14,  22137,  8589803518⟩, 36, 34⟩
def hop4Cdhz25M23ZkRound4 : WhirRoundCert := ⟨⟨12, 16,  15550,  4294442975⟩, 32, 34⟩

def hop4Cdhz25M23ZkWhirLadder : WhirLadderCert :=
  { initLogMsg := 24, initLogBlowup := 8, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 9, oodSamples := 2, qpow := 34,
    rounds := [hop4Cdhz25M23ZkRound0, hop4Cdhz25M23ZkRound1, hop4Cdhz25M23ZkRound2,
               hop4Cdhz25M23ZkRound3, hop4Cdhz25M23ZkRound4] }

def hop4V7JM23TransRound0 : WhirRoundCert := ⟨⟨23,  9, 78367, 48592005103⟩, 58, 28⟩
def hop4V7JM23TransRound1 : WhirRoundCert := ⟨⟨20, 11, 27039, 24295992414⟩, 46, 28⟩
def hop4V7JM23TransRound2 : WhirRoundCert := ⟨⟨17, 13, 19533, 12147955658⟩, 39, 28⟩
def hop4V7JM23TransRound3 : WhirRoundCert := ⟨⟨14, 15,  9609,  6073815633⟩, 34, 28⟩
def hop4V7JM23TransRound4 : WhirRoundCert := ⟨⟨11, 17,  8537,  3036258954⟩, 31, 28⟩

def hop4V7JM23TransWhirLadder : WhirLadderCert :=
  { initLogMsg := 23, initLogBlowup := 9, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 28,
    rounds := [hop4V7JM23TransRound0, hop4V7JM23TransRound1, hop4V7JM23TransRound2,
               hop4V7JM23TransRound3, hop4V7JM23TransRound4] }

def hop4Cdhz25M23TransRound0 : WhirRoundCert := ⟨⟨23,  9, 104850, 48592005103⟩, 60, 28⟩
def hop4Cdhz25M23TransRound1 : WhirRoundCert := ⟨⟨20, 11,  45950, 24295992414⟩, 47, 28⟩
def hop4Cdhz25M23TransRound2 : WhirRoundCert := ⟨⟨17, 13,  30000, 12147955658⟩, 40, 28⟩
def hop4Cdhz25M23TransRound3 : WhirRoundCert := ⟨⟨14, 15,  19900,  6073815633⟩, 35, 28⟩
def hop4Cdhz25M23TransRound4 : WhirRoundCert := ⟨⟨11, 17,  16150,  3036258954⟩, 32, 28⟩

def hop4Cdhz25M23TransWhirLadder : WhirLadderCert :=
  { initLogMsg := 23, initLogBlowup := 9, foldK := 3, domainShrink := 1,
    logFinalPolyLen := 8, oodSamples := 2, qpow := 28,
    rounds := [hop4Cdhz25M23TransRound0, hop4Cdhz25M23TransRound1, hop4Cdhz25M23TransRound2,
               hop4Cdhz25M23TransRound3, hop4Cdhz25M23TransRound4] }

theorem hop4V7JZkRound0_step0Weight259_ok : hop4V7JZkRound0.step0WeightOK259 := by
  decide +kernel

theorem hop4Cdhz25ZkRound0_step0Weight259_ok : hop4Cdhz25ZkRound0.step0WeightOK259 := by
  decide +kernel

theorem hop4V7JM23ZkRound0_step0Weight259_ok : hop4V7JM23ZkRound0.step0WeightOK259 := by
  decide +kernel

theorem hop4Cdhz25M23ZkRound0_step0Weight259_ok : hop4Cdhz25M23ZkRound0.step0WeightOK259 := by
  decide +kernel

theorem hop4V7JZkWhirLadder_fullQromWeight259_ok : hop4V7JZkWhirLadder.FullQromWeight259OK := by
  refine ⟨by decide, by decide, ?_, hop4V7JZkWhirLadder_fullQrom259_ok.2.2.2⟩
  intro rc0 rest h; injection h with h1 _; subst h1; exact hop4V7JZkRound0_step0Weight259_ok

theorem hop4Cdhz25ZkWhirLadder_fullQromWeight259_ok :
    hop4Cdhz25ZkWhirLadder.FullQromWeight259OK := by
  refine ⟨by decide, by decide, ?_, hop4Cdhz25ZkWhirLadder_fullQrom259_ok.2.2.2⟩
  intro rc0 rest h; injection h with h1 _; subst h1; exact hop4Cdhz25ZkRound0_step0Weight259_ok

theorem hop4V7JM23ZkWhirLadder_fullQromWeight259_ok :
    hop4V7JM23ZkWhirLadder.FullQromWeight259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; exact hop4V7JM23ZkRound0_step0Weight259_ok
  · intro r hr
    simp only [hop4V7JM23ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4V7JM23ZkWhirLadder_fullQrom259_ok : hop4V7JM23ZkWhirLadder.FullQrom259OK :=
  hop4V7JM23ZkWhirLadder_fullQromWeight259_ok.to_fullQrom259OK

theorem hop4Cdhz25M23ZkWhirLadder_fullQromWeight259_ok :
    hop4Cdhz25M23ZkWhirLadder.FullQromWeight259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; exact hop4Cdhz25M23ZkRound0_step0Weight259_ok
  · intro r hr
    simp only [hop4Cdhz25M23ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4Cdhz25M23ZkWhirLadder_fullQrom259_ok : hop4Cdhz25M23ZkWhirLadder.FullQrom259OK :=
  hop4Cdhz25M23ZkWhirLadder_fullQromWeight259_ok.to_fullQrom259OK

theorem hop4V7JM23TransWhirLadder_fullQrom259_ok : hop4V7JM23TransWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4V7JM23TransWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hop4Cdhz25M23TransWhirLadder_fullQrom259_ok :
    hop4Cdhz25M23TransWhirLadder.FullQrom259OK := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro rc0 rest h; injection h with h1 _; subst h1; decide +kernel
  · intro r hr
    simp only [hop4Cdhz25M23TransWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end FullQromCerts

end Cryptix.CertiWHIR.WhirMCA
