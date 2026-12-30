import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.ChallengerObs

/-!
# WHIR, GKR & Algebraic Subroutine Specs (`WhirSubs`)

Proves O(1)-composable forward-elimination Hoare specifications and exact algebraic bridges for
the 6 remaining algebraic/transcript subroutines of `WhirVerFsm`:
1. `sub_buildBitrev_spec` + `bitrevTables_mul_eq_cosetLeafPoint` (matches `cosetLeafPoint` bit-for-bit!),
2. `sub_whirScRnd_spec` + `recvSumcheckPolyWith` / `runSumcheckRoundsWith` 1-step equivalence
   (unconditional disjunction, ZERO `hSample64`!),
3. `sub_eqEval_spec` (matches `Cryptix.CertiWHIR.eqEval`!),
4. `sub_sampReadOod_spec` (matches `readOodSamplesWith`, unconditional disjunction!),
5. `sub_glueOod_spec` (matches OOD gluing in `verifyTransparentMultiWith` & `verifyWhirCoreWith`!),
6. `sub_foldBfly_spec` + `foldCosetLeaf_k3_eq` (matches 3-stage `foldCosetLeaf` bit-for-bit!).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Algebraic Bridges (`powBase`, `bitRev`, `cosetLeafPoint`, `eqEval`, `Horner`, `foldCosetLeaf`) -/

theorem toZMod_fieldPowBits (x : Goldilocks) :
    ∀ (bits n : Nat), n < 2 ^ bits → (fieldPowBits x bits n).toZMod = x.toZMod ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | bits + 1, n, hn => by
    have hdiv : n / 2 < 2 ^ bits := by
      have : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [Nat.pow_succ]; omega
      omega
    have ih := toZMod_fieldPowBits x bits (n / 2) hdiv
    unfold fieldPowBits
    change (let half := fieldPowBits x bits (n / 2)
      if n % 2 = 0 then half.mul half else (half.mul half).mul x).toZMod = x.toZMod ^ n
    dsimp only
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [gl_toZMod_mul, ih, ← pow_add, show n / 2 + n / 2 = n by omega]
    · simp only [hev, ↓reduceIte]
      rw [gl_toZMod_mul, gl_toZMod_mul, ih, ← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]

theorem toZMod_powBase (x : Goldilocks) (n : Nat) :
    (powBase x n).toZMod = x.toZMod ^ n := by
  unfold powBase fieldPow
  apply toZMod_fieldPowBits
  by_cases hn0 : n = 0
  · subst hn0; decide
  · exact (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)

theorem powBase_zero (x : Goldilocks) : powBase x 0 = Goldilocks.one := by
  apply toZMod_injective; rw [toZMod_powBase, pow_zero, gl_toZMod_one]

theorem powBase_one (x : Goldilocks) : powBase x 1 = x := by
  apply toZMod_injective; rw [toZMod_powBase, pow_one]

theorem powBase_add (x : Goldilocks) (a b : Nat) :
    powBase x (a + b) = (powBase x a).mul (powBase x b) := by
  apply toZMod_injective; rw [toZMod_powBase, gl_toZMod_mul, toZMod_powBase, toZMod_powBase, pow_add]

theorem powBase_mul (x : Goldilocks) (a b : Nat) :
    powBase (powBase x a) b = powBase x (a * b) := by
  apply toZMod_injective; rw [toZMod_powBase, toZMod_powBase, toZMod_powBase, ← pow_mul]

theorem twoAdicGenerator_sq (b : Nat) (hb : b < 32) :
    (Goldilocks.twoAdicGenerator (b + 1)).mul (Goldilocks.twoAdicGenerator (b + 1)) =
      Goldilocks.twoAdicGenerator b := by
  interval_cases b <;> decide

theorem twoAdicGenerator_pow2 (d : Nat) (hd : d ≤ 32) :
    powBase (Goldilocks.twoAdicGenerator 32) (2 ^ (32 - d)) = Goldilocks.twoAdicGenerator d := by
  have hgo : ∀ k, k ≤ 32 →
      powBase (Goldilocks.twoAdicGenerator 32) (2 ^ k) = Goldilocks.twoAdicGenerator (32 - k) := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.pow_zero, powBase_one, Nat.sub_zero]
    | succ k' ih =>
      intro hk
      rw [Nat.pow_succ, show 2 ^ k' * 2 = 2 ^ k' + 2 ^ k' by omega, powBase_add, ih (by omega)]
      have hsq := twoAdicGenerator_sq (32 - (k' + 1)) (by omega)
      rw [show 32 - (k' + 1) + 1 = 32 - k' by omega] at hsq
      exact hsq
  have h := hgo (32 - d) (by omega)
  rwa [show 32 - (32 - d) = d by omega] at h

/-- Product of `om b` over set bits `b < nbits` of `idx`: `∏_{b < nbits, bit_b(idx) = 1} om b`. -/
def prodBits (om : Nat → Goldilocks) : Nat → Nat → Goldilocks
  | 0, _ => Goldilocks.one
  | b + 1, idx =>
    let rest := prodBits om b idx
    if (idx / 2 ^ b) % 2 = 1 then rest.mul (om b) else rest

theorem prodBits_lt_half (om : Nat → Goldilocks) (b idx : Nat) (h : idx < 2 ^ b) :
    prodBits om (b + 1) idx = prodBits om b idx := by
  conv_lhs => unfold prodBits
  have h0 : idx / 2 ^ b = 0 := Nat.div_eq_of_lt h
  simp only [h0, Nat.zero_mod, show ¬((0 : Nat) = 1) by decide, ↓reduceIte]

theorem prodBits_add_half (om : Nat → Goldilocks) (b idx : Nat) (h : idx < 2 ^ b) :
    prodBits om (b + 1) (2 ^ b + idx) = (prodBits om b idx).mul (om b) := by
  have hlow : ∀ k ≤ b, prodBits om k (2 ^ b + idx) = prodBits om k idx := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro hk
      unfold prodBits
      rw [ih (by omega)]
      have hpow : 2 ^ b = 2 * 2 ^ k' * 2 ^ (b - (k' + 1)) := by
        rw [show 2 * 2 ^ k' = 2 ^ (k' + 1) by rw [Nat.pow_succ]; omega, ← Nat.pow_add,
          show k' + 1 + (b - (k' + 1)) = b by omega]
      have hdiv : (2 ^ b + idx) / 2 ^ k' = 2 * 2 ^ (b - (k' + 1)) + idx / 2 ^ k' := by
        rw [hpow, show 2 * 2 ^ k' * 2 ^ (b - (k' + 1)) = 2 ^ k' * (2 * 2 ^ (b - (k' + 1))) by ring,
          Nat.mul_add_div (Nat.two_pow_pos _)]
      rw [hdiv, show (2 * 2 ^ (b - (k' + 1)) + idx / 2 ^ k') % 2 = (idx / 2 ^ k') % 2 by omega]
  conv_lhs => unfold prodBits
  rw [hlow b (le_refl _)]
  have hdiv : (2 ^ b + idx) / 2 ^ b = 1 := by
    rw [show 2 ^ b + idx = 2 ^ b * 1 + idx by omega, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt h]
  simp only [hdiv, show (1 % 2 = 1) from rfl, ↓reduceIte]

theorem bitRev_go_eq : ∀ (rem acc val : Nat),
    bitRev.go rem acc val = acc * 2 ^ rem + bitRev.go rem 0 val
  | 0, acc, _ => by simp [bitRev.go]
  | r + 1, acc, val => by
    unfold bitRev.go
    rw [bitRev_go_eq r ((acc <<< 1) ||| (val &&& 1)) (val >>> 1),
      bitRev_go_eq r ((0 <<< 1) ||| (val &&& 1)) (val >>> 1)]
    have hbit : val &&& 1 = val % 2 := Nat.and_one_is_mod val
    have h1 : (acc <<< 1) ||| (val &&& 1) = 2 * acc + val % 2 := by
      rw [Nat.shiftLeft_eq, hbit]; change (acc * 2) ||| (val % 2) = 2 * acc + val % 2
      rcases Nat.mod_two_eq_zero_or_one val with h0 | h1
      · rw [h0]; simp [Nat.mul_comm]
      · rw [h1]
        have hor : (acc * 2) ||| 1 = 2 * acc + 1 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_or]
          cases i with
          | zero =>
            rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
            simp [show (acc * 2) % 2 = 0 by omega, show (2 * acc + 1) % 2 = 1 by omega]
          | succ j =>
            rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            simp [show acc * 2 / 2 = acc by omega, show (1 : Nat) / 2 = 0 by decide,
              show (2 * acc + 1) / 2 = acc by omega]
        exact hor
    have h0 : (0 <<< 1) ||| (val &&& 1) = val % 2 := by
      rw [Nat.shiftLeft_eq, hbit]; simp
    rw [h1, h0, Nat.pow_succ]; ring

theorem bitRev_zero (val : Nat) : bitRev 0 0 = 0 ∧ bitRev val 0 = 0 := ⟨rfl, rfl⟩

theorem bitRev_succ_eq (val bits : Nat) :
    bitRev val (bits + 1) = (val % 2) * 2 ^ bits + bitRev (val / 2) bits := by
  conv_lhs => unfold bitRev bitRev.go
  rw [bitRev_go_eq]
  have hbit : val &&& 1 = val % 2 := Nat.and_one_is_mod val
  have hsh : val >>> 1 = val / 2 := Nat.shiftRight_eq_div_pow val 1
  have h0 : (0 <<< 1) ||| (val &&& 1) = val % 2 := by rw [Nat.shiftLeft_eq, hbit]; simp
  rw [h0, hsh]; rfl

theorem bitRev_succ_hi (val bits : Nat) :
    bitRev val (bits + 1) = 2 * bitRev val bits + (val / 2 ^ bits) % 2 := by
  induction bits generalizing val with
  | zero =>
    rw [bitRev_succ_eq]; simp [bitRev, bitRev.go]
  | succ b ih =>
    rw [bitRev_succ_eq val (b + 1), bitRev_succ_eq val b, ih (val / 2),
      Nat.div_div_eq_div_mul, show 2 * 2 ^ b = 2 ^ (b + 1) by rw [Nat.pow_succ]; omega,
      Nat.pow_succ]
    ring

theorem bitRev_pad_hi {val ll n : Nat} (hle : ll ≤ n) (hlt : val < 2 ^ ll) :
    bitRev val n = 2 ^ (n - ll) * bitRev val ll := by
  have hgo : ∀ k, bitRev val (ll + k) = 2 ^ k * bitRev val ll := by
    intro k
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [show ll + (k' + 1) = (ll + k') + 1 by omega, bitRev_succ_hi, ih]
      have hdiv : val / 2 ^ (ll + k') = 0 := Nat.div_eq_of_lt
        (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hdiv, Nat.pow_succ]; ring
  have h := hgo (n - ll)
  rwa [show ll + (n - ll) = n by omega] at h

theorem bitRev_split (val a b : Nat) :
    bitRev val (a + b) = 2 ^ b * bitRev (val % 2 ^ a) a + bitRev (val / 2 ^ a) b := by
  induction a generalizing val with
  | zero => simp [bitRev, bitRev.go]
  | succ a' ih =>
    rw [show a' + 1 + b = (a' + b) + 1 by omega, bitRev_succ_eq, ih (val / 2),
      bitRev_succ_eq (val % 2 ^ (a' + 1)) a',
      Nat.div_div_eq_div_mul, show 2 * 2 ^ a' = 2 ^ (a' + 1) by rw [Nat.pow_succ]; omega]
    have hmod2 : (val % 2 ^ (a' + 1)) % 2 = val % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    have hdiv2 : (val % 2 ^ (a' + 1)) / 2 = (val / 2) % 2 ^ a' := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [hmod2, hdiv2, Nat.pow_add]; ring

theorem prodBits_omBits29_eq (omBase : Goldilocks) (off nbits idx : Nat)
    (hoff : off + nbits ≤ 29) :
    prodBits (fun b => powBase omBase (2 ^ (28 - (off + b)))) nbits idx =
      powBase omBase (2 ^ (29 - off - nbits) * bitRev idx nbits) := by
  induction nbits with
  | zero => simp [prodBits, bitRev, bitRev.go, powBase_zero]
  | succ n ih =>
    unfold prodBits
    rw [ih (by omega), bitRev_succ_hi]
    have hpow : 2 ^ (29 - off - n) = 2 ^ (29 - off - (n + 1)) * 2 := by
      rw [show 29 - off - n = (29 - off - (n + 1)) + 1 by omega, Nat.pow_succ]
    have hexp : 28 - (off + n) = 29 - off - (n + 1) := by omega
    rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ n) with h0 | h1
    · simp only [h0, show ¬((0 : Nat) = 1) by decide, ↓reduceIte]
      rw [hpow, show 2 ^ (29 - off - (n + 1)) * 2 * bitRev idx n =
        2 ^ (29 - off - (n + 1)) * (2 * bitRev idx n + 0) by ring]
    · simp only [h1, ↓reduceIte]
      rw [← powBase_add, hpow, hexp,
        show 2 ^ (29 - off - (n + 1)) * 2 * bitRev idx n + 2 ^ (29 - off - (n + 1)) =
          2 ^ (29 - off - (n + 1)) * (2 * bitRev idx n + 1) by ring]

/-- **Exact `BITREV_T0..T3` Multiplication = `cosetLeafPoint (ll + 3) ll q` Identity:**
Multiplying the 4 byte-indexed tables built in Phase 0 produces the exact starting coset point
`g · ω_{ll+3}^{bitRev(q, ll)}` for every leaf index `q < 2^ll` (`ll ≤ 29`)! -/
theorem bitrevTables_mul_eq_cosetLeafPoint {ll q : Nat} (hll : ll ≤ 29) (hq : q < 2 ^ ll) :
    let omBase := Goldilocks.twoAdicGenerator 32
    let om := fun b => powBase omBase (2 ^ (28 - b))
    let t0 := Goldilocks.generator.mul (prodBits (fun b => om b) 8 (q % 256))
    let t1 := prodBits (fun b => om (8 + b)) 8 ((q / 256) % 256)
    let t2 := prodBits (fun b => om (16 + b)) 8 ((q / 65536) % 256)
    let t3 := prodBits (fun b => om (24 + b)) 5 (q / 16777216)
    cosetLeafPoint (ll + 3) ll q = some (((t0.mul t1).mul t2).mul t3) := by
  intro omBase om t0 t1 t2 t3
  have h0 : prodBits (fun b => om b) 8 (q % 256) = powBase omBase (2 ^ 21 * bitRev (q % 256) 8) := by
    simpa [om] using prodBits_omBits29_eq omBase 0 8 (q % 256) (by decide)
  have h1 : prodBits (fun b => om (8 + b)) 8 ((q / 256) % 256) =
      powBase omBase (2 ^ 13 * bitRev ((q / 256) % 256) 8) := by
    simpa [om] using prodBits_omBits29_eq omBase 8 8 ((q / 256) % 256) (by decide)
  have h2 : prodBits (fun b => om (16 + b)) 8 ((q / 65536) % 256) =
      powBase omBase (2 ^ 5 * bitRev ((q / 65536) % 256) 8) := by
    simpa [om] using prodBits_omBits29_eq omBase 16 8 ((q / 65536) % 256) (by decide)
  have h3 : prodBits (fun b => om (24 + b)) 5 (q / 16777216) =
      powBase omBase (bitRev (q / 16777216) 5) := by
    simpa [om] using prodBits_omBits29_eq omBase 24 5 (q / 16777216) (by decide)
  have hsplit : bitRev q 29 =
      2 ^ 21 * bitRev (q % 256) 8 + 2 ^ 13 * bitRev ((q / 256) % 256) 8 +
      2 ^ 5 * bitRev ((q / 65536) % 256) 8 + bitRev (q / 16777216) 5 := by
    have s1 := bitRev_split q 8 21
    have s2 := bitRev_split (q / 256) 8 13
    have s3 := bitRev_split (q / 65536) 8 5
    rw [show (8 + 21 : Nat) = 29 from rfl, show (2 ^ 8 : Nat) = 256 from rfl] at s1
    rw [show (8 + 13 : Nat) = 21 from rfl, Nat.div_div_eq_div_mul,
      show (2 ^ 8 : Nat) = 256 from rfl, show 256 * 256 = 65536 from rfl] at s2
    rw [show (8 + 5 : Nat) = 13 from rfl, Nat.div_div_eq_div_mul,
      show (2 ^ 8 : Nat) = 256 from rfl, show 65536 * 256 = 16777216 from rfl] at s3
    rw [s1, s2, s3]; ring
  have hprod : ((t0.mul t1).mul t2).mul t3 =
      Goldilocks.generator.mul (powBase (Goldilocks.twoAdicGenerator (ll + 3)) (bitRev q ll)) := by
    dsimp only [t0, t1, t2, t3]
    rw [h0, h1, h2, h3]
    apply toZMod_injective
    simp only [gl_toZMod_mul, toZMod_powBase]
    rw [← twoAdicGenerator_pow2 (ll + 3) (by omega), toZMod_powBase, ← pow_mul,
      show 32 - (ll + 3) = 29 - ll by omega, ← bitRev_pad_hi hll hq, hsplit]
    ring
  rw [hprod]
  unfold cosetLeafPoint
  have htwo : TwoAdicOps.twoAdicity Goldilocks = 32 := rfl
  have hle1 : ¬(ll > ll + 3) := by omega
  have hle2 : ¬(ll + 3 > TwoAdicOps.twoAdicity Goldilocks) := by rw [htwo]; omega
  have hge : ¬(q ≥ 2 ^ ll) := by omega
  simp [hle1, hle2, hge]

theorem ext5_embed_mul (a b : Goldilocks) :
    (GoldilocksExt5.embed a).mul (GoldilocksExt5.embed b) = GoldilocksExt5.embed (a.mul b) := by
  unfold GoldilocksExt5.embed GoldilocksExt5.mul
  simp [gl_zero_mul, gl_mul_zero, gl_add_zero]

theorem ext5_eqEval_term_eq (x y : GoldilocksExt5) :
    ((((y.mul x).add (y.mul x)).add GoldilocksExt5.one).sub x).sub y =
      ((GoldilocksExt5.one.sub x).mul (GoldilocksExt5.one.sub y)).add (x.mul y) := by
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_sub, ext5_toModel_mul, ext5_toModel_one]
  ring

theorem ext5_add_zero (x : GoldilocksExt5) : x.add GoldilocksExt5.zero = x := by
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_zero]
  ring

theorem ext5_sub_sub_eq (a b c : GoldilocksExt5) :
    (a.sub b).sub c = a.sub (b.add c) := by
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_sub]
  ring

theorem evalHornerMem_zero (m : Nat → GoldilocksExt5) (base : Nat) (x acc : GoldilocksExt5) :
    evalHornerMem m base x 0 acc = (acc.mul x).add (m base) := rfl

theorem evalHornerMem_succ (m : Nat → GoldilocksExt5) (base k' : Nat) (x acc : GoldilocksExt5) :
    evalHornerMem m base x (k' + 1) acc =
      evalHornerMem m base x k' ((acc.mul x).add (m (base + (k' + 1)))) := by
  conv_lhs => delta evalHornerMem
  rfl

/-- `evalHornerMem` matches `Hop4Air.evalPolyHorner` for any polynomial of degree `d`. -/
theorem evalHornerMem_eq_evalPolyHorner {m : Nat → GoldilocksExt5} {base d : Nat}
    {coeffs : Array GoldilocksExt5} (hsz : coeffs.size = d + 1)
    (hmem : ∀ i (_ : i ≤ d), m (base + i) = coeffs[i]'(by omega)) (x : GoldilocksExt5) :
    evalHornerMem m base x d GoldilocksExt5.zero = evalPolyHorner coeffs x := by
  unfold evalPolyHorner
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg0 : List.range' [0:coeffs.size].start [0:coeffs.size].size [0:coeffs.size].step =
      List.range' 0 (d + 1) 1 := by
    simp [Std.Legacy.Range.size, hsz]
  rw [hrg0]
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have hgo : ∀ (k : Nat) (hk : k ≤ d) (acc : GoldilocksExt5),
      evalHornerMem m base x k acc =
        (List.range' (d - k) (k + 1) 1).foldl
          (fun a i => (a.mul x).add coeffs[coeffs.size - 1 - i]!) acc := by
    intro k
    induction k with
    | zero =>
      intro hk acc
      rw [evalHornerMem_zero, List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
      have h0 := hmem 0 (by omega); rw [Nat.add_zero] at h0
      rw [show coeffs.size - 1 - (d - 0) = 0 by omega, getElem!_pos coeffs 0 (by omega), h0]
    | succ k' ih =>
      intro hk acc
      have hget : coeffs[k' + 1]! = m (base + (k' + 1)) := by
        rw [getElem!_pos coeffs (k' + 1) (by omega), ← hmem (k' + 1) hk]
      rw [evalHornerMem_succ, List.range'_succ, List.foldl_cons,
        show d - (k' + 1) + 1 = d - k' by omega,
        show coeffs.size - 1 - (d - (k' + 1)) = k' + 1 by omega, hget]
      exact ih (by omega) _
  have h := hgo d (le_refl _) GoldilocksExt5.zero
  rw [Nat.sub_self] at h
  exact h

/-- `evalHornerMem` ALSO matches `Multilinear.evalUnivariateHorner` (used in `whir_fh_loop`). -/
theorem evalHornerMem_eq_evalUnivariateHorner {m : Nat → GoldilocksExt5} {base d : Nat}
    {coeffs : Array GoldilocksExt5} (hsz : coeffs.size = d + 1)
    (hmem : ∀ i (_ : i ≤ d), m (base + i) = coeffs[i]'(by omega)) (x : GoldilocksExt5) :
    evalHornerMem m base x d GoldilocksExt5.zero = evalUnivariateHorner coeffs x := by
  have hgo : ∀ (k : Nat) (hk : k ≤ d) (acc : GoldilocksExt5),
      evalHornerMem m base x k acc = evalUnivariateHorner.go coeffs x (k + 1) acc := by
    intro k
    induction k with
    | zero =>
      intro hk acc
      rw [evalHornerMem_zero]
      unfold evalUnivariateHorner.go
      have h0 := hmem 0 (by omega); rw [Nat.add_zero] at h0
      rw [getElem!_pos coeffs 0 (by omega), h0]
      rfl
    | succ k' ih =>
      intro hk acc
      rw [evalHornerMem_succ]
      conv_rhs => unfold evalUnivariateHorner.go
      rw [getElem!_pos coeffs (k' + 1) (by omega), hmem (k' + 1) hk]
      exact ih (by omega) _
  unfold evalUnivariateHorner
  rw [hsz]
  exact hgo d (le_refl _) GoldilocksExt5.zero

theorem sumcheckCheckDeg2_lam :
    sumcheckCheckDeg2 =
      (fun (claim c0 c1 c2 : GoldilocksExt5) =>
        have h0 : GoldilocksExt5 := c0
        have h1 : GoldilocksExt5 := (c0.add c1).add c2
        h0.add h1 == claim) := by
  delta sumcheckCheckDeg2
  rfl

theorem sumcheckCheckDeg2_eq (claim c0 c1 c2 : GoldilocksExt5) :
    sumcheckCheckDeg2 claim c0 c1 c2 = (c0.add ((c0.add c1).add c2) == claim) :=
  congrFun (congrFun (congrFun (congrFun sumcheckCheckDeg2_lam claim) c0) c1) c2

theorem sumcheckCheckDeg2_recover (claim c0 c2 : GoldilocksExt5) :
    sumcheckCheckDeg2 claim c0 (sumcheckRecoverC1 claim c0 c2) c2 = true := by
  rw [sumcheckCheckDeg2_eq, GoldilocksExt5.beq_iff_toModel]
  unfold sumcheckRecoverC1
  simp only [ext5_toModel_add, ext5_toModel_sub]
  ring

theorem evalPolyHorner_deg2 (c0 c1 c2 α : GoldilocksExt5) :
    evalPolyHorner #[c0, c1, c2] α = sumcheckEvalDeg2 c0 c1 c2 α := by
  have h := (evalHornerMem_eq_evalPolyHorner
    (m := fun i => if i = 0 then c0 else if i = 1 then c1 else c2)
    (base := 0) (d := 2) (coeffs := #[c0, c1, c2]) rfl
    (fun i hi => by interval_cases i <;> rfl) α).symm
  rw [h, evalHornerMem_succ, evalHornerMem_succ, evalHornerMem_zero]
  simp only [show ¬((1 : Nat) = 0) by decide, show ¬((2 : Nat) = 0) by decide,
    show ¬((2 : Nat) = 1) by decide, ↓reduceIte]
  unfold sumcheckEvalDeg2
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_zero]
  ring

theorem sumcheck_deg2_c1_eq (claim c0 c2 : GoldilocksExt5) :
    (claim.sub (c0.add c0)).sub (GoldilocksExt5.zero.add c2) = sumcheckRecoverC1 claim c0 c2 := by
  unfold sumcheckRecoverC1
  apply toModel_injective
  simp only [ext5_toModel_add, ext5_toModel_sub, ext5_toModel_zero]
  ring

/-- `recvSumcheckPolyWith H 2` produces the exact same step as 1 iteration of `runSumcheckRoundsWith`. -/
theorem recvSumcheckPolyWith_deg2_eq {H : WhirHashOracle} {claim : GoldilocksExt5}
    {cur cur1 cur2 : TwoCursor} {ch ch' : V7Challenger} {c0 c2 α : GoldilocksExt5}
    (hr0 : cur.readFrontExt5 = some (cur1, c0))
    (hr2 : cur1.readFrontExt5 = some (cur2, c2))
    (hsamp : sampleChallengeExt5With H
      (observeTaggedWith H ch .whirSumcheck (encodeSumcheckRound c0 c2)) = some (ch', α)) :
    recvSumcheckPolyWith H 2 claim cur ch =
      some (cur2, ch', α, sumcheckEvalDeg2 c0 (sumcheckRecoverC1 claim c0 c2) c2 α) := by
  unfold recvSumcheckPolyWith
  dsimp only
  simp only [show ¬((2 : Nat) < 2) by decide, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg3 : List.range' [0:2 + 1].start [0:2 + 1].size [0:2 + 1].step = [0, 1, 2] := by
    simp [Std.Legacy.Range.size]; rfl
  rw [hrg3]
  simp only [List.forIn_cons, List.forIn_nil, show ((0 : Nat) != 1) = true from rfl,
    show ((1 : Nat) != 1) = false from rfl, show ((2 : Nat) != 1) = true from rfl,
    show ¬((0 : Nat) ≥ 2) by decide, show (2 : Nat) ≥ 2 by decide, ↓reduceIte,
    Bool.false_eq_true, hr0, hr2, bind, Option.bind_some, pure]
  have henc : (c2.pushBytes (c0.pushBytes ByteArray.empty)) = encodeSumcheckRound c0 c2 := rfl
  rw [henc, hsamp]
  simp only [Option.bind_some]
  have hc0 : ((Array.replicate 3 GoldilocksExt5.zero).set! 0 c0 |>.set! 2 c2)[0]! = c0 := rfl
  have hset : ((Array.replicate 3 GoldilocksExt5.zero).set! 0 c0 |>.set! 2 c2).set! 1
      ((claim.sub (c0.add c0)).sub (GoldilocksExt5.zero.add c2)) =
      #[c0, sumcheckRecoverC1 claim c0 c2, c2] := by
    rw [sumcheck_deg2_c1_eq]; rfl
  rw [hc0, hset, evalPolyHorner_deg2]

/-- General `recvSumcheckPolyWith H deg` evaluation lemma for any `deg ≥ 2` and transmitted array
`trans : Array GoldilocksExt5` (`trans.size = deg`, holding `[c_0, c_2, ..., c_deg]`)! -/
theorem recvSumcheckPolyWith_of_trans {H : WhirHashOracle} {deg : Nat} (hdeg : 2 ≤ deg)
    {claim : GoldilocksExt5} {cur : TwoCursor} {rest : ByteArray}
    {ch ch' : V7Challenger} {trans : Array GoldilocksExt5} {α : GoldilocksExt5}
    (htsz : trans.size = deg)
    (hfront : HasFrontPrefix cur (trans.foldl (fun acc x => x.pushBytes acc) ByteArray.empty ++ rest))
    (hsamp : sampleChallengeExt5With H
      (observeTaggedWith H ch .whirSumcheck
        (trans.foldl (fun acc x => x.pushBytes acc) ByteArray.empty)) = some (ch', α)) :
    let c0 := trans[0]'(by omega)
    let hiSum := (trans.extract 1 deg).foldl (fun acc x => acc.add x) GoldilocksExt5.zero
    let c1 := (claim.sub (c0.add c0)).sub hiSum
    let coeffs : Array GoldilocksExt5 := Array.ofFn (n := deg + 1) fun i =>
      if _h0 : i.val = 0 then c0
      else if i.val = 1 then c1
      else trans[i.val - 1]'(by omega)
    recvSumcheckPolyWith H deg claim cur ch =
      some ({ cur with front := cur.front + 40 * deg }, ch', α, evalPolyHorner coeffs α) ∧
    HasFrontPrefix { cur with front := cur.front + 40 * deg } rest := by
  intro c0 hiSum c1 coeffs
  have hpush_app : ∀ (init : ByteArray) (x : GoldilocksExt5),
      x.pushBytes init = init ++ x.pushBytes ByteArray.empty := by
    intro init x
    simp only [pushBytes_ext5_eq_append, byteArray_empty_append, ByteArray.append_assoc]
  have hfold_init : ∀ (xs : List GoldilocksExt5) (init : ByteArray),
      xs.foldl (fun acc x => x.pushBytes acc) init =
        init ++ xs.foldl (fun acc x => x.pushBytes acc) ByteArray.empty := by
    intro xs
    induction xs with
    | nil => intro init; rw [List.foldl_nil, List.foldl_nil, byteArray_append_empty]
    | cons x tl ih =>
      intro init
      rw [List.foldl_cons, List.foldl_cons, ih, ih (x.pushBytes ByteArray.empty),
        hpush_app init x, ByteArray.append_assoc]
  have hstep_drop : ∀ (k : Nat) (hk : k < deg),
      (trans.toList.drop k).foldl (fun acc x => x.pushBytes acc) ByteArray.empty =
        (trans[k]'(by omega)).pushBytes ByteArray.empty ++
        (trans.toList.drop (k + 1)).foldl (fun acc x => x.pushBytes acc) ByteArray.empty := by
    intro k hk
    rw [List.drop_eq_getElem_cons (by simp [htsz]; omega), List.foldl_cons, hfold_init]
    rfl
  have htake_succ : ∀ (k : Nat) (hk : k < deg),
      (trans.toList.take (k + 1)).foldl (fun acc x => x.pushBytes acc) ByteArray.empty =
        (trans[k]'(by omega)).pushBytes
          ((trans.toList.take k).foldl (fun acc x => x.pushBytes acc) ByteArray.empty) := by
    intro k hk
    rw [List.take_succ_eq_append_getElem (by simp [htsz]; omega), List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rfl
  have hhi_succ : ∀ (k : Nat) (hk : 1 ≤ k) (hlt : k < deg),
      ((trans.toList.drop 1).take k).foldl (fun acc x => acc.add x) GoldilocksExt5.zero =
        (((trans.toList.drop 1).take (k - 1)).foldl (fun acc x => acc.add x) GoldilocksExt5.zero).add
          (trans[k]'(by omega)) := by
    intro k hk hlt
    have heq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [List.take_succ_eq_append_getElem (by simp [htsz]; omega), List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    simp [show k - 1 + 1 = k by omega]
  -- Evaluate `forIn (m := Option) (List.range' start len 1)` by induction on `len`:
  have hloop : ∀ (len start : Nat) (hlen : start + len = deg + 1),
      let rS := if start ≤ 1 then start else start - 1
      let payS := (trans.toList.take rS).foldl (fun acc x => x.pushBytes acc) ByteArray.empty
      let hiS := if start ≤ 2 then GoldilocksExt5.zero
        else ((trans.toList.drop 1).take (start - 2)).foldl (fun acc x => acc.add x) GoldilocksExt5.zero
      let csS : Array GoldilocksExt5 := Array.ofFn (n := deg + 1) fun i =>
        if h0 : i.val = 0 then (if 0 < start then c0 else GoldilocksExt5.zero)
        else if i.val = 1 then GoldilocksExt5.zero
        else if hlt : i.val < start then trans[i.val - 1]'(by omega)
        else GoldilocksExt5.zero
      HasFrontPrefix { cur with front := cur.front + 40 * rS }
        ((trans.toList.drop rS).foldl (fun acc x => x.pushBytes acc) ByteArray.empty ++ rest) →
      let csFin : Array GoldilocksExt5 := Array.ofFn (n := deg + 1) fun i =>
        if h0 : i.val = 0 then c0
        else if i.val = 1 then GoldilocksExt5.zero
        else trans[i.val - 1]'(by omega)
      (forIn (m := Option) (List.range' start len 1)
        ({ cur with front := cur.front + 40 * rS }, csS, payS, hiS)
        fun i __s =>
          have c := __s.1; have __s := __s.2; have coeffs := __s.1; have __s := __s.2
          have payload := __s.1; have hiSum := __s.2
          if (i != 1) = true then do
            let __x ← c.readFrontExt5
            match __x with
            | (c1, ci) =>
              have c := c1; have coeffs := coeffs.set! i ci
              have payload := GoldilocksExt5.pushBytes payload ci
              if i ≥ 2 then
                have hiSum := hiSum.add ci
                pure (ForInStep.yield (c, coeffs, payload, hiSum))
              else pure (ForInStep.yield (c, coeffs, payload, hiSum))
          else pure (ForInStep.yield (c, coeffs, payload, hiSum))) =
        some ({ cur with front := cur.front + 40 * deg }, csFin,
          trans.foldl (fun acc x => x.pushBytes acc) ByteArray.empty, hiSum) ∧
      HasFrontPrefix { cur with front := cur.front + 40 * deg } rest := by
    intro len
    induction len with
    | zero =>
      intro start hlen rS payS hiS csS hpf csFin
      have hsEq : start = deg + 1 := by omega
      subst hsEq
      have hrS : rS = deg := by dsimp only [rS]; simp only [show ¬(deg + 1 ≤ 1) by omega, ↓reduceIte]; omega
      have hpay : payS = trans.foldl (fun acc x => x.pushBytes acc) ByteArray.empty := by
        dsimp only [payS]; rw [hrS, ← Array.foldl_toList, List.take_of_length_le (by simp [htsz])]
      have hhi : hiS = hiSum := by
        dsimp only [hiS, hiSum]
        simp only [show ¬(deg + 1 ≤ 2) by omega, ↓reduceIte]
        rw [← Array.foldl_toList, Array.toList_extract, List.extract_eq_take_drop,
          show deg + 1 - 2 = deg - 1 by omega]
      have hcs : csS = csFin := by
        apply Array.ext
        · simp [csS, csFin]
        · intro i hi1 hi2
          have hiLt : i < deg + 1 := by simpa [csFin] using hi2
          simp only [csS, csFin, Array.getElem_ofFn, hiLt, show 0 < deg + 1 by omega, ↓reduceIte, ↓reduceDIte]
      have hdrop : trans.toList.drop rS = [] := by rw [hrS, List.drop_eq_nil_iff]; simp [htsz]
      rw [hdrop, List.foldl_nil, byteArray_empty_append, hrS] at hpf
      refine ⟨?_, hpf⟩
      rw [List.range'_zero, List.forIn_nil]
      simp only [pure, hrS, hcs, hpay, hhi]
    | succ l ih =>
      intro start hlen rS payS hiS csS hpf csFin
      rw [List.range'_succ, List.forIn_cons]
      by_cases hs0 : start = 0
      · subst hs0
        dsimp only [rS, payS, hiS, csS] at hpf ⊢
        rw [show (if (0 : Nat) ≤ 1 then 0 else 0 - 1) = 0 from rfl, hstep_drop 0 (by omega),
          ByteArray.append_assoc] at hpf
        simp only [Nat.mul_zero, Nat.add_zero] at hpf
        obtain ⟨hr0, hpf1⟩ := readFrontExt5_of_hasFrontPrefix hpf
        simp only [show (if (0 : Nat) ≤ 1 then 0 else 0 - 1) = 0 from rfl,
          show (if (0 : Nat) ≤ 2 then GoldilocksExt5.zero else _) = GoldilocksExt5.zero from rfl,
          Nat.mul_zero, Nat.add_zero, show ((0 : Nat) != 1) = true from rfl,
          show ¬((0 : Nat) ≥ 2) by decide, ↓reduceIte, hr0, bind, Option.bind_some, pure]
        have hstep := ih 1 (by omega) (by
          simpa [show (if (1 : Nat) ≤ 1 then 1 else 1 - 1) = 1 from rfl] using hpf1)
        have hcs1 : (Array.ofFn (n := deg + 1) fun i =>
            if h0 : i.val = 0 then (if 0 < 0 then c0 else GoldilocksExt5.zero)
            else if i.val = 1 then GoldilocksExt5.zero
            else if hlt : i.val < 0 then trans[i.val - 1]'(by omega)
            else GoldilocksExt5.zero).set! 0 (trans[0]'(by omega)) =
          Array.ofFn (n := deg + 1) fun i =>
            if h0 : i.val = 0 then (if 0 < 1 then c0 else GoldilocksExt5.zero)
            else if i.val = 1 then GoldilocksExt5.zero
            else if hlt : i.val < 1 then trans[i.val - 1]'(by omega)
            else GoldilocksExt5.zero := by
          apply Array.ext
          · simp
          · intro i hi1 hi2
            have hiLt : i < deg + 1 := by simpa using hi2
            simp only [Array.set!] at hi1 ⊢
            rw [Array.getElem_setIfInBounds (hj := by simp [hiLt])]
            simp only [Array.getElem_ofFn]
            by_cases hi0 : i = 0
            · subst hi0; simp [c0]
            · simp [hi0, Ne.symm hi0, show ¬(i < 1) by omega]
        have hpay1 : (trans[0]'(by omega)).pushBytes
            ((trans.toList.take 0).foldl (fun acc x => x.pushBytes acc) ByteArray.empty) =
            (trans.toList.take 1).foldl (fun acc x => x.pushBytes acc) ByteArray.empty :=
          (htake_succ 0 (by omega)).symm
        dsimp only at hstep
        simp only [show (if (1 : Nat) ≤ 1 then 1 else 1 - 1) = 1 from rfl,
          show (if (1 : Nat) ≤ 2 then GoldilocksExt5.zero else _) = GoldilocksExt5.zero from rfl,
          Nat.mul_one] at hstep
        simp only [hcs1, hpay1]
        exact hstep
      · by_cases hs1 : start = 1
        · subst hs1
          simp only [show ((1 : Nat) != 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            bind, Option.bind_some, pure]
          have hstep := ih 2 (by omega) (by
            simpa [rS, show (if (2 : Nat) ≤ 1 then 2 else 2 - 1) = 1 from rfl] using hpf)
          have hcs2 : csS = Array.ofFn (n := deg + 1) fun i =>
              if h0 : i.val = 0 then (if 0 < 2 then c0 else GoldilocksExt5.zero)
              else if i.val = 1 then GoldilocksExt5.zero
              else if hlt : i.val < 2 then trans[i.val - 1]'(by omega)
              else GoldilocksExt5.zero := by
            apply Array.ext
            · simp [csS]
            · intro i hi1 hi2
              simp only [csS, Array.getElem_ofFn]
              by_cases hi0 : i = 0
              · subst hi0; simp
              · by_cases hi1' : i = 1
                · subst hi1'; simp
                · simp [hi0, hi1', show ¬(i < 1) by omega, show ¬(i < 2) by omega]
          dsimp only at hstep
          simp only [show (if (2 : Nat) ≤ 1 then 2 else 2 - 1) = 1 from rfl,
            show (if (2 : Nat) ≤ 2 then GoldilocksExt5.zero else _) = GoldilocksExt5.zero from rfl] at hstep
          dsimp only [rS, payS, hiS]
          simp only [show (if (1 : Nat) ≤ 1 then 1 else 1 - 1) = 1 from rfl,
            show (if (1 : Nat) ≤ 2 then GoldilocksExt5.zero else _) = GoldilocksExt5.zero from rfl,
            hcs2]
          exact hstep
        · have hsge2 : 2 ≤ start := by omega
          have hrS : rS = start - 1 := by dsimp only [rS]; simp only [show ¬(start ≤ 1) by omega, ↓reduceIte]
          have hrNext : (if start + 1 ≤ 1 then start + 1 else start + 1 - 1) = start := by
            simp only [show ¬(start + 1 ≤ 1) by omega, ↓reduceIte]; omega
          have hne1 : (start != 1) = true := bne_iff_ne.mpr hs1
          rw [hrS, hstep_drop (start - 1) (by omega), ByteArray.append_assoc] at hpf
          obtain ⟨hrm, hpf1⟩ := readFrontExt5_of_hasFrontPrefix hpf
          simp only [hne1, hsge2, ↓reduceIte, hrS, hrm, bind, Option.bind_some, pure]
          have hfrontEq : cur.front + 40 * (start - 1) + 40 = cur.front + 40 * start := by omega
          have hstep := ih (start + 1) (by omega) (by
            simpa only [hrNext, show start - 1 + 1 = start by omega, hfrontEq] using hpf1)
          have hcsN : csS.set! start (trans[start - 1]'(by rw [htsz]; omega)) =
              Array.ofFn (n := deg + 1) fun i =>
                if h0 : i.val = 0 then (if 0 < start + 1 then c0 else GoldilocksExt5.zero)
                else if i.val = 1 then GoldilocksExt5.zero
                else if hlt : i.val < start + 1 then trans[i.val - 1]'(by rw [htsz]; omega)
                else GoldilocksExt5.zero := by
            apply Array.ext
            · simp [csS]
            · intro i hi1 hi2
              have hiLt : i < deg + 1 := by simpa using hi2
              simp only [csS, Array.set!] at hi1 ⊢
              rw [Array.getElem_setIfInBounds (hj := by simp [hiLt])]
              simp only [Array.getElem_ofFn]
              by_cases his : i = start
              · subst his; simp [hs0, hs1]
              · simp only [Ne.symm his, ↓reduceIte]
                by_cases hi0 : i = 0
                · subst hi0; simp [show 0 < start by omega]
                · by_cases hi1' : i = 1
                  · subst hi1'; simp
                  · by_cases hilt : i < start
                    · simp [hi0, hi1', hilt, show i < start + 1 by omega]
                    · simp [hi0, hi1', hilt, show ¬(i < start + 1) by omega]
          have hpayN : (trans[start - 1]'(by omega)).pushBytes payS =
              (trans.toList.take start).foldl (fun acc x => x.pushBytes acc) ByteArray.empty := by
            dsimp only [payS]; rw [hrS]
            have hstEq : start = (start - 1) + 1 := by omega
            conv_rhs => rw [hstEq]
            exact (htake_succ (start - 1) (by omega)).symm
          have hhiN : hiS.add (trans[start - 1]'(by omega)) =
              (if start + 1 ≤ 2 then GoldilocksExt5.zero
               else ((trans.toList.drop 1).take (start + 1 - 2)).foldl
                 (fun acc x => acc.add x) GoldilocksExt5.zero) := by
            dsimp only [hiS]
            simp only [show ¬(start + 1 ≤ 2) by omega, ↓reduceIte, show start + 1 - 2 = start - 1 by omega]
            by_cases hs2 : start = 2
            · subst hs2
              simp only [show (2 : Nat) ≤ 2 by decide, ↓reduceIte, show (2 : Nat) - 1 = 1 from rfl]
              have h1 : (trans.toList.drop 1).take 1 = [trans[1]'(by omega)] := by
                rw [List.take_succ_eq_append_getElem (by simp [htsz]; omega), List.take_zero, List.nil_append]
                simp
              rw [h1, List.foldl_cons, List.foldl_nil]
            · simp only [show ¬(start ≤ 2) by omega, ↓reduceIte]
              have h := hhi_succ (start - 1) (by omega) (by omega)
              rw [show start - 1 - 1 = start - 2 by omega] at h
              exact h.symm
          dsimp only at hstep
          rw [hrNext] at hstep
          rw [hfrontEq, hcsN, hpayN, hhiN]
          exact hstep
  have h0 := hloop (deg + 1) 0 (by omega) (by
    simpa [show (if (0 : Nat) ≤ 1 then 0 else 0 - 1) = 0 from rfl, Array.foldl_toList] using hfront)
  have hcs0 : Array.replicate (deg + 1) GoldilocksExt5.zero =
      Array.ofFn (n := deg + 1) fun i =>
        if h0 : i.val = 0 then (if 0 < 0 then c0 else GoldilocksExt5.zero)
        else if i.val = 1 then GoldilocksExt5.zero
        else if hlt : i.val < 0 then trans[i.val - 1]'(by omega)
        else GoldilocksExt5.zero := by
    apply Array.ext <;> simp
  have hfor := h0.1
  simp only [show (if (0 : Nat) ≤ 1 then 0 else 0 - 1) = 0 from rfl,
    show (if (0 : Nat) ≤ 2 then GoldilocksExt5.zero else _) = GoldilocksExt5.zero from rfl,
    Nat.mul_zero, Nat.add_zero, List.take_zero, List.foldl_nil, ← hcs0] at hfor
  refine ⟨?_, h0.2⟩
  unfold recvSumcheckPolyWith
  dsimp only
  simp only [show ¬(deg < 2) by omega, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' [0:deg + 1].start [0:deg + 1].size [0:deg + 1].step =
      List.range' 0 (deg + 1) 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrg, hfor]
  simp only [bind, Option.bind_some, hsamp]
  have hc0' : (Array.ofFn (n := deg + 1) fun i =>
      if h0 : i.val = 0 then c0
      else if i.val = 1 then GoldilocksExt5.zero
      else trans[i.val - 1]'(by omega))[0]! = c0 := by
    rw [getElem!_pos _ 0 (by simp)]; simp
  have hcsEq : (Array.ofFn (n := deg + 1) fun i =>
      if h0 : i.val = 0 then c0
      else if i.val = 1 then GoldilocksExt5.zero
      else trans[i.val - 1]'(by omega)).set! 1 c1 = coeffs := by
    apply Array.ext
    · simp [coeffs]
    · intro i hi1 hi2
      have hiLt : i < deg + 1 := by simpa [coeffs] using hi2
      simp only [Array.set!] at hi1 ⊢
      rw [Array.getElem_setIfInBounds (hj := by simp [hiLt])]
      simp only [Array.getElem_ofFn, coeffs]
      by_cases hi1' : i = 1
      · subst hi1'; simp
      · simp only [Ne.symm hi1', ↓reduceIte]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [hi0, hi1']
  dsimp only [c1] at hcsEq ⊢
  rw [hc0', hcsEq]

/-! ## 2. Subroutine 1: `sub_buildBitrev_spec` -/

section WhirSubSpecs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- `sub_build_bitrev`: doubles `tbl[0..2^b-1]` into `tbl[2^b..2^(b+1)-1]` scaled by `om[b]`
for `b = 0 .. nbits - 1`, filling `tbl[idx] = seed * prodBits om nbits idx` for all `idx < 2^nbits`! -/
theorem sub_buildBitrev_spec {pcs : SubPc} {fuel retSt tbl omBase nbits : Nat}
    {seed : Goldilocks} {om : Nat → Goldilocks} {s : FsmState}
    (hsub : PhaseSlice table pcs.buildBitrev (emitSubBuildBitrev pcs))
    (hst : s.st = pcs.buildBitrev)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat tbl)
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat omBase)
    (harg2 : s.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat nbits))
    (hnb : nbits ≤ 8)
    (htbl_lt : tbl + 2 ^ nbits < Goldilocks.order)
    (hom_lt : omBase + nbits < Goldilocks.order)
    (hseed : s.mem tbl = GoldilocksExt5.embed seed)
    (hom : ∀ b < nbits, s.mem (omBase + b) = GoldilocksExt5.embed (om b))
    (homDisj : ∀ b < nbits, omBase + b ≠ H4MemLayout.subI0 ∧ omBase + b ≠ H4MemLayout.subI1)
    (hdisj : ∀ k < 2 ^ nbits, tbl + k ≠ H4MemLayout.constZero ∧ tbl + k ≠ H4MemLayout.raL0 ∧
      tbl + k ≠ H4MemLayout.arg0 ∧ tbl + k ≠ H4MemLayout.arg1 ∧ tbl + k ≠ H4MemLayout.arg2 ∧
      tbl + k ≠ H4MemLayout.subI0 ∧ tbl + k ≠ H4MemLayout.subI1 ∧
      ∀ b < nbits, tbl + k ≠ omBase + b)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.buildBitrev + 39 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ idx < 2 ^ nbits, s'.mem (tbl + idx) = GoldilocksExt5.embed (seed.mul (prodBits om nbits idx))) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI1 ∧
        ¬(tbl ≤ a ∧ a < tbl + 2 ^ nbits)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  -- Inner loop `b+13..31` for a fixed bit `b0 < nbits` (`half = 2^b0`):
  have hinner : ∀ (b0 : Nat) (hb0 : b0 < nbits) (rem : Nat) (hrem : rem ≤ 2 ^ b0)
      {fI : Nat} {sI : FsmState},
      sI.st = pcs.buildBitrev + 13 →
      sI.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      (sI.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat tbl →
      (sI.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat (2 ^ b0) →
      sI.y = GoldilocksExt5.embed (om b0) →
      sI.idx = Goldilocks.ofNat (2 ^ b0 - rem) →
      (∀ idx < 2 ^ b0, sI.mem (tbl + idx) = GoldilocksExt5.embed (seed.mul (prodBits om b0 idx))) →
      (∀ idx < 2 ^ b0 - rem, sI.mem (tbl + 2 ^ b0 + idx) =
        GoldilocksExt5.embed ((seed.mul (prodBits om b0 idx)).mul (om b0))) →
      runWhirVerFsmFuel table pubIo memSize tape fI sI = some true →
      ∃ fI' sI', fI' < fI ∧ sI.step < sI'.step ∧ sI'.st = pcs.buildBitrev + 32 ∧
        (∀ idx < 2 ^ (b0 + 1), sI'.mem (tbl + idx) =
          GoldilocksExt5.embed (seed.mul (prodBits om (b0 + 1) idx))) ∧
        MemKept sI.mem sI'.mem (fun a => ¬(tbl + 2 ^ b0 ≤ a ∧ a < tbl + 2 ^ (b0 + 1))) ∧
        runWhirVerFsmFuel table pubIo memSize tape fI' sI' = some true := by
    intro b0 hb0 rem
    have hpow2 : 2 ^ (b0 + 1) = 2 ^ b0 + 2 ^ b0 := by rw [Nat.pow_succ]; omega
    have hpow_le : 2 ^ (b0 + 1) ≤ 2 ^ nbits := Nat.pow_le_pow_right (by decide) (by omega)
    induction rem with
    | zero =>
      intro _ fI sI hstI _ _ hsi1 _ hidx hlo hhi hrI
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstI]; ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hrI
      obtain ⟨f2, hf2, hr2⟩ := elim_regLin_idx (by ps_at hsub, 14) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_brEq_taken (by ps_at hsub, 15) (by omega)
        (by dsimp only; rw [hsi1, hidx, Nat.sub_zero, gl_regLin_sub_reg, gl_sub_self]; rfl) hr2
      dsimp only at hr3
      refine ⟨f3, _, by omega, by dsimp only; omega, ?_, ?_, ?_, hr3⟩
      · rfl
      · intro idx hidxLt
        dsimp only
        by_cases hlt : idx < 2 ^ b0
        · rw [hlo idx hlt, prodBits_lt_half om b0 idx hlt]
        · have hj : idx - 2 ^ b0 < 2 ^ b0 := by omega
          rw [show tbl + idx = tbl + 2 ^ b0 + (idx - 2 ^ b0) by omega, hhi (idx - 2 ^ b0) (by omega)]
          conv_rhs => rw [show idx = 2 ^ b0 + (idx - 2 ^ b0) by omega, prodBits_add_half om b0 (idx - 2 ^ b0) hj]
          apply congrArg GoldilocksExt5.embed; apply toZMod_injective
          simp only [gl_toZMod_mul]; ring
      · exact fun _ _ => rfl
    | succ r ih =>
      intro hrle fI sI hstI hzI harg0I hsi1 hyI hidx hlo hhi hrI
      set k0 : Nat := 2 ^ b0 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstI]; ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hrI
      obtain ⟨f2, hf2, hr2⟩ := elim_regLin_idx (by ps_at hsub, 14) hr1
      dsimp only at hr2
      have h2b0_lt : 2 ^ b0 < Goldilocks.order := by omega
      obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at hsub, 15) (by omega)
        (by dsimp only; rw [hsi1, hidx, gl_regLin_sub_reg]
            intro hz
            have hEq := (gl_sub_eq_zero_iff _ _).mp hz
            have hN := congrArg Goldilocks.toNat hEq
            rw [gl_toNat_ofNat_lt h2b0_lt,
              gl_toNat_ofNat_lt (by omega)] at hN; omega) hr2
      dsimp only at hr3
      obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr3
      dsimp only at hr4
      obtain ⟨f5, hf5, hr5⟩ := elim_regLin_idx (by ps_at hsub, 17) hr4
      dsimp only at hr5
      have ha1 : (((sI.mem H4MemLayout.arg0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul sI.idx)).toNat = tbl + k0 := by
        rw [harg0I, hidx, gl_regLin_add, gl_toNat_ofNat_lt (by omega)]
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_idx (by ps_at hsub, 18) (by rw [ha1]; omega) hr5
      dsimp only at hr6
      obtain ⟨f7, hf7, hr7⟩ := elim_setA0 (by ps_at hsub, 19) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_movJ (by ps_at hsub, 20) hr7
      dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_horner_once (by ps_at hsub, 21) rfl (gl_lt_order_of_le_65536 (by decide)) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_loadA0_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      obtain ⟨f11, hf11, hr11⟩ := elim_movA1 (by ps_at hsub, 23) hr10
      dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hr11
      dsimp only at hr12
      obtain ⟨f13, hf13, hr13⟩ := elim_regLin_a1 (by ps_at hsub, 25) hr12
      dsimp only at hr13
      obtain ⟨f14, hf14, hr14⟩ := elim_regLin_idx (by ps_at hsub, 26) hr13
      dsimp only at hr14
      have ha2 : (((((sI.mem H4MemLayout.subI1).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (sI.mem H4MemLayout.arg0).c0)).add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul sI.idx)).toNat = tbl + 2 ^ b0 + k0 := by
        rw [hsi1, harg0I, hidx, gl_regLin_add, gl_regLin_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_idx (by ps_at hsub, 27) (by rw [ha2]; omega) hr14
      dsimp only at hr15
      obtain ⟨f16, hf16, hr16⟩ := elim_copyReg (by ps_at hsub, 28) (by ps_at hsub, 29) (Or.inl rfl) hr15
      dsimp only at hr16
      obtain ⟨f17, hf17, hr17⟩ := elim_addA0 (by ps_at hsub, 30) hr16
      dsimp only at hr17
      obtain ⟨f18, hf18, hr18⟩ := elim_movIdx (by ps_at hsub, 31) hr17
      dsimp only at hr18
      rw [ha1, Nat.zero_add, hlo k0 (by omega), hyI, hzI, ext5_embed_mul, ext5_add_zero, ha2, Nat.zero_add] at hr18
      obtain ⟨fF, sF, hfF, hstepF, hstF, hfinF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_ne (by have hd := (hdisj (2 ^ b0 + k0) (by omega)).1; omega), hzI])
          (by dsimp only; rw [mw_ne (by have hd := (hdisj (2 ^ b0 + k0) (by omega)).2.2.1; omega), harg0I])
          (by dsimp only; rw [mw_ne (by have hd := (hdisj (2 ^ b0 + k0) (by omega)).2.2.2.2.2.2.1; omega), hsi1])
          rfl (by simp only [fsmRegSel, regIdx, hidx, gl_ofNat_add, show k0 + 1 = 2 ^ b0 - r by omega])
          (fun idx hidxLt => by dsimp only; rw [mw_ne (by omega), hlo idx hidxLt])
          (fun idx hidxLt => by
            dsimp only
            by_cases heq : idx = k0
            · rw [heq, mw_eq]
            · rw [mw_ne (by omega), hhi idx (by omega)])
          hr18
      refine ⟨fF, sF, by omega, by dsimp only at hstepF; omega, hstF, hfinF, ?_, hrF⟩
      intro a ha; rw [hkeptF a ha]; dsimp only; rw [mw_ne (by intro h; exact ha ⟨by omega, by omega⟩)]
  -- Outer loop `b+2..36` over `rem = nbits - b0`:
  have houter : ∀ (rem : Nat) (hrem : rem ≤ nbits) {fO : Nat} {sO : FsmState},
      sO.st = pcs.buildBitrev + 2 →
      sO.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      (sO.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat tbl →
      (sO.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat omBase →
      sO.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat nbits) →
      (sO.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (nbits - rem) →
      (sO.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat (2 ^ (nbits - rem)) →
      (∀ b < nbits, sO.mem (omBase + b) = GoldilocksExt5.embed (om b)) →
      (∀ idx < 2 ^ (nbits - rem), sO.mem (tbl + idx) =
        GoldilocksExt5.embed (seed.mul (prodBits om (nbits - rem) idx))) →
      (sO.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape fO sO = some true →
      ∃ f' s', f' < fO ∧ sO.step < s'.step ∧ s'.st = retSt ∧
        (∀ idx < 2 ^ nbits, s'.mem (tbl + idx) = GoldilocksExt5.embed (seed.mul (prodBits om nbits idx))) ∧
        MemKept sO.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI1 ∧
          ¬(tbl ≤ a ∧ a < tbl + 2 ^ nbits)) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ fO sO hstO _ _ _ harg2O hsi0 _ _ htblO hraO hrO
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstO]; ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hrO
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 4) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 5) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [harg2O, hsi0, Nat.sub_zero]; dsimp only [GoldilocksExt5.embed]; exact gl_sub_self _) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 37) (by ps_at hsub, 38)
        (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      refine ⟨f5, _, by omega, by dsimp only; omega, ?_, ?_, ?_, hr5⟩
      · dsimp only; rw [hraO, gl_toNat_ofNat_lt hret]
      · dsimp only; simpa using htblO
      · exact fun _ _ => rfl
    | succ r ih =>
      intro hrle fO sO hstO hzO harg0O harg1O harg2O hsi0 hsi1 homO htblO hraO hrO
      set b0 : Nat := nbits - (r + 1)
      have hb0 : b0 < nbits := by omega
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstO]; ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hrO
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 4) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 5) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [harg2O, hsi0]; dsimp only [GoldilocksExt5.embed]
            intro hz
            have hN := congrArg Goldilocks.toNat ((gl_sub_eq_zero_iff _ _).mp hz)
            rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hN; omega) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_movA1 (by ps_at hsub, 7) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_regLin_a1 (by ps_at hsub, 9) hr7
      dsimp only at hr8
      have homAddr : (((sO.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (sO.mem H4MemLayout.arg1).c0)).toNat = omBase + b0 := by
        rw [hsi0, harg1O, gl_regLin_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadY_idx (by ps_at hsub, 10) (by rw [homAddr]; omega) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_setA0 (by ps_at hsub, 11) hr9
      dsimp only at hr10
      obtain ⟨f11, hf11, hr11⟩ := elim_movIdx (by ps_at hsub, 12) hr10
      dsimp only at hr11
      rw [homAddr, Nat.zero_add, homO b0 hb0] at hr11
      obtain ⟨fI, sI, hfI, hstepI, hstI, htblI, hkeptI, hrI⟩ :=
        hinner b0 hb0 (2 ^ b0) (le_refl _) rfl (by dsimp only; exact hzO) (by dsimp only; exact harg0O)
          (by dsimp only; exact hsi1) rfl
          (by dsimp only; rw [Nat.sub_self]) (by dsimp only; exact htblO) (fun _ h => by omega) hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by rw [hstI]; ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hrI
      obtain ⟨f13, hf13, hr13⟩ := elim_regLin_a0 (by ps_at hsub, 33) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_storeA0_abs (by ps_at hsub, 34) (gl_lt_order_of_le_65536 (by decide)) hr13
      dsimp only at hr14
      obtain ⟨_, f15, hf15, hr15⟩ := elim_incMem (by ps_at hsub, 35) (by ps_at hsub, 36)
        (gl_lt_order_of_le_65536 (by decide)) hr14
      dsimp only at hr15
      have hpow_le : 2 ^ (b0 + 1) ≤ 2 ^ nbits := Nat.pow_le_pow_right (by decide) (by omega)
      have hnotIn : ∀ a, (∀ k < 2 ^ nbits, tbl + k ≠ a) → sI.mem a = sO.mem a := fun a ha =>
        hkeptI a (by intro ⟨h1, h2⟩; exact ha (a - tbl) (by omega) (by omega))
      have hsi0I : (sI.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat b0 := by
        rw [hnotIn _ (fun k hk => (hdisj k hk).2.2.2.2.2.1), hsi0]
      have hsi1I : (sI.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat (2 ^ b0) := by
        rw [hnotIn _ (fun k hk => (hdisj k hk).2.2.2.2.2.2.1), hsi1]
      obtain ⟨f', s', hf', hstep', hst', hfin', hkept', hr'⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hnotIn _ (fun k hk => (hdisj k hk).1), hzO])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hnotIn _ (fun k hk => (hdisj k hk).2.2.1), harg0O])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hnotIn _ (fun k hk => (hdisj k hk).2.2.2.1), harg1O])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hnotIn _ (fun k hk => (hdisj k hk).2.2.2.2.1), harg2O])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), hsi0I, show Goldilocks.one = Goldilocks.ofNat 1 from rfl,
                gl_ofNat_add, show b0 + 1 = nbits - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hsi1I, gl_regLin_scale_self, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
                gl_add_zero, show (1 + 1) * 2 ^ b0 = 2 ^ (nbits - r) by rw [show nbits - r = b0 + 1 by omega, Nat.pow_succ]; omega])
          (fun b hb => by dsimp only; rw [mw_ne (homDisj b hb).1,
              mw_ne (homDisj b hb).2,
              hnotIn _ (fun k hk => (hdisj k hk).2.2.2.2.2.2.2 b hb), homO b hb])
          (fun idx hidxLt => by
            have hidxN : idx < 2 ^ nbits := by rw [show nbits - r = b0 + 1 by omega] at hidxLt; omega
            dsimp only
            rw [mw_ne (hdisj idx hidxN).2.2.2.2.2.1, mw_ne (hdisj idx hidxN).2.2.2.2.2.2.1,
              show nbits - r = b0 + 1 by omega, htblI idx (by rw [show nbits - r = b0 + 1 by omega] at hidxLt; exact hidxLt)])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hnotIn _ (fun k hk => (hdisj k hk).2.1), hraO])
          hr15
      refine ⟨f', s', by omega, by dsimp only at hstepI hstep'; omega, hst', hfin', ?_, hr'⟩
      intro a ha
      rw [hkept' a ha]; dsimp only; rw [mw_ne ha.1, mw_ne ha.2.1, hkeptI a (by intro h; exact ha.2.2 ⟨by omega, by omega⟩)]
  obtain ⟨f', s', hf', hstep', hst', hfin', hkept', hr'⟩ :=
    houter nbits (le_refl _) rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hzero])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg2])
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rw [Nat.sub_self]; rfl)
      (by dsimp only; rw [mw_eq]; rw [Nat.sub_self]; rfl)
      (fun b hb => by dsimp only; rw [mw_ne (homDisj b hb).2,
          mw_ne (homDisj b hb).1, hom b hb])
      (fun idx hidx => by
        rw [Nat.sub_self] at hidx ⊢
        have hi0 : idx = 0 := by omega
        subst hi0
        dsimp only; rw [Nat.add_zero, mw_ne (by simpa using (hdisj 0 (Nat.two_pow_pos _)).2.2.2.2.2.2.1),
          mw_ne (by simpa using (hdisj 0 (Nat.two_pow_pos _)).2.2.2.2.2.1), hseed, prodBits, gl_mul_one])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hra]) hr2
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', hfin', ?_, hr'⟩
  intro a ha; rw [hkept' a ha]; dsimp only; rw [mw_ne ha.2.1, mw_ne ha.1]

/-! ## 3. Subroutine 2: `sub_whirScRnd_spec` -/

/-- `sub_whir_sc_rnd`: reads a degree-`deg` (`2 ≤ deg ≤ 5`) odd-characteristic sumcheck polynomial
from the witness stream, reconstructs `c_1 = claim - 2*c_0 - ∑_{e≥2} c_e`, observes the `deg`
transmitted coefficients under `.whirSumcheck` (`dom = 8`), squeezes `α` into `ret0` (unconditional
disjunction — ZERO `hSample64`!), and updates `claim := q(α)`! -/
theorem sub_whirScRnd_spec {pcs : SubPc} {fuel retSt deg : Nat}
    {chBase : V7Challenger} {pend : ChPend} {claimIn : GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.whirScRnd (emitSubWhirScRnd pcs))
    (hre : PhaseSlice table pcs.readExt5 (emitSubReadExt5 pcs))
    (hobsE : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hsfl : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hobsW : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs))
    (hcp : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hsamp : PhaseSlice table pcs.chSampExt5 (emitSubChSampExt5 pcs))
    (hfl : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (href : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hst : s.st = pcs.whirScRnd)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hdegLo : 2 ≤ deg) (hdegHi : deg ≤ 5)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat deg)
    (hclaim : s.mem H4MemLayout.claim = claimIn)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.whirScRnd + 40 < Goldilocks.order)
    (hpcsObs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsSfl : pcs.soteFlush + 28 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hpcsW8 : pcs.chObsW8 + 9 < Goldilocks.order)
    (hfail_lt : pcs.failPc < Goldilocks.order)
    (hpcsCp : pcs.copyW8 + 14 < Goldilocks.order)
    (hpcsSamp : pcs.chSampExt5 + 40 < Goldilocks.order)
    (hpcsFl : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsRef : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ (trans : Array GoldilocksExt5) (ch' : V7Challenger) (α claimOut : GoldilocksExt5)
      (f' : Nat) (s' : FsmState),
      trans.size = deg ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ (cur : TwoCursor) (rest : ByteArray),
        HasFrontPrefix cur (trans.foldl (fun acc x => x.pushBytes acc) ByteArray.empty ++ rest) →
        (recvSumcheckPolyWith blake2bWhirOracle deg claimIn cur (pend.apply chBase) =
            some ({ cur with front := cur.front + 40 * deg }, ch', α, claimOut) ∧
          HasFrontPrefix { cur with front := cur.front + 40 * deg } rest) ∨
        ChStuckOnTape tape) ∧
      s'.mem H4MemLayout.ret0 = α ∧
      s'.mem H4MemLayout.claim = claimOut ∧
      ChMemInv ch' .empty s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- `b+0..12`: save `raL0 → t7`, `arg0 → t6`, read `c0`, init `b2U32Buf[0]`, `scCoeffs[0]`, `scCoeffs[1] := claim - 2*c0`, `t5 := 1`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeA0_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨c0, f6, s6, hf6, hstep6, hst6, hret6, hkept6, hr6⟩ :=
    sub_readExt5_spec hre rfl
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr5
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by rw [hst6]; ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr6
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_loadE_abs (by ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_subMem_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_subMem_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_storeImm_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  -- Loop `b+13..25` reading `c_2 .. c_deg` into `b2U32Buf[1..deg-1]` and `scCoeffs[2..deg]`:
  have hrdLoop : ∀ (rem : Nat) (hrem : rem ≤ deg - 1) {fL : Nat} {sL : FsmState}
      (accT : Array GoldilocksExt5) (hszL : accT.size = deg - rem),
      sL.st = pcs.whirScRnd + 13 →
      sL.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      sL.mem H4MemLayout.t6 = GoldilocksExt5.embed (Goldilocks.ofNat deg) →
      (sL.mem H4MemLayout.t5).c0 = Goldilocks.ofNat (deg - rem) →
      MemHasExt5Array sL.mem H4MemLayout.b2U32Buf accT →
      sL.mem H4MemLayout.scCoeffs = accT[0]'(by omega) →
      (∀ k, 2 ≤ k → (hk : k ≤ deg - rem) → sL.mem (H4MemLayout.scCoeffs + k) = accT[k - 1]'(by omega)) →
      sL.mem (H4MemLayout.scCoeffs + 1) =
        ((claimIn.sub ((accT[0]'(by omega)).add (accT[0]'(by omega)))).sub
          ((accT.extract 1 (deg - rem)).foldl (fun a x => a.add x) GoldilocksExt5.zero)) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (trans : Array GoldilocksExt5) (fL' : Nat) (sL' : FsmState) (htsz : trans.size = deg),
        fL' < fL ∧ sL.step < sL'.step ∧ sL'.st = pcs.whirScRnd + 26 ∧
        MemHasExt5Array sL'.mem H4MemLayout.b2U32Buf trans ∧
        sL'.mem H4MemLayout.scCoeffs = trans[0]'(by omega) ∧
        (∀ k, 2 ≤ k → (hk : k ≤ deg) → sL'.mem (H4MemLayout.scCoeffs + k) = trans[k - 1]'(by omega)) ∧
        sL'.mem (H4MemLayout.scCoeffs + 1) =
          ((claimIn.sub ((trans[0]'(by omega)).add (trans[0]'(by omega)))).sub
            ((trans.extract 1 deg).foldl (fun a x => a.add x) GoldilocksExt5.zero)) ∧
        MemKept sL.mem sL'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
          a ≠ H4MemLayout.t5 ∧
          ¬(H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32) ∧
          ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fL' sL' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ fL sL accT hszL hstL _ ht6L ht5L hbufL hc0L hckL hc1L hrL
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstL]; ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_subMem_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_getE0 (by ps_at hsub, 15) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_brEq_taken (by ps_at hsub, 16) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [ht6L, ht5L, Nat.sub_zero]; dsimp only [GoldilocksExt5.embed]; exact gl_sub_self _) hrc
      dsimp only at hrd
      refine ⟨accT, fd, _, by omega, by omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, hrd⟩
      · rfl
      · exact hbufL
      · exact hc0L
      · exact fun k h2 hk => hckL k h2 (by omega)
      · simpa using hc1L
      · exact fun _ _ => rfl
    | succ r ih =>
      intro hrle fL sL accT hszL hstL hzL ht6L ht5L hbufL hc0L hckL hc1L hrL
      set k0 : Nat := deg - (r + 1)
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstL]; ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_subMem_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_getE0 (by ps_at hsub, 15) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_brEq_notTaken (by ps_at hsub, 16) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [ht6L, ht5L]; dsimp only [GoldilocksExt5.embed]
            intro hz
            have hN := congrArg Goldilocks.toNat ((gl_sub_eq_zero_iff _ _).mp hz)
            rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hN; omega) hrc
      dsimp only at hrd
      obtain ⟨_, fe, hfe, hre'⟩ := elim_storeImm_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hrd
      dsimp only at hre'
      obtain ⟨ci, fR, sR, hfR, hstepR, hstR, hretR, hkeptR, hrR⟩ :=
        sub_readExt5_spec hre rfl
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hre'
      have ht5R : (sR.mem H4MemLayout.t5).c0 = Goldilocks.ofNat k0 := by
        rw [hkeptR _ (by decide)]; dsimp only; rw [mw_ne (by decide), ht5L]
      have hk0_n : (sR.mem H4MemLayout.t5).c0.toNat = k0 := by
        rw [ht5R, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      obtain ⟨_, fg, hfg, hrg⟩ := elim_loadA0_abs (by rw [hstR]; ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hrR
      obtain ⟨_, fh, hfh, hrh⟩ := elim_loadE_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hrg
      dsimp only at hrh
      obtain ⟨_, fi, hfi, hri⟩ := elim_storeE_idx (by ps_at hsub, 20)
        (by rw [hk0_n]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega) hrh
      dsimp only at hri
      obtain ⟨_, fj, hfj, hrj⟩ := elim_storeE_idx (by ps_at hsub, 21)
        (by rw [hk0_n]; unfold H4MemLayout.scCoeffs Goldilocks.order; omega) hri
      dsimp only at hrj
      obtain ⟨_, fk, hfk, hrk⟩ := elim_loadE_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hrj
      dsimp only at hrk
      obtain ⟨_, fl, hfl', hrl⟩ := elim_subMem_abs (by ps_at hsub, 23) (gl_lt_order_of_le_65536 (by decide)) hrk
      dsimp only at hrl
      obtain ⟨_, fm, hfm, hrm⟩ := elim_storeE_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hrl
      dsimp only at hrm
      obtain ⟨_, fn, hfn, hrn⟩ := elim_storeA0_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hrm
      dsimp only at hrn
      rw [hk0_n, hretR] at hrn
      let accN := accT.push ci
      have haccSz : accN.size = deg - r := by simp [accN, hszL]; omega
      have hacc0 : accN[0]'(by omega) = accT[0]'(by omega) := by
        simp [accN, Array.getElem_push_lt (show 0 < accT.size by omega)]
      have hhiStep : ((accN.extract 1 (deg - r)).foldl (fun a x => a.add x) GoldilocksExt5.zero) =
          ((accT.extract 1 k0).foldl (fun a x => a.add x) GoldilocksExt5.zero).add ci := by
        have hcat : (accN.extract 1 (deg - r)).toList = (accT.extract 1 k0).toList ++ [ci] := by
          rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
            List.extract_eq_take_drop]
          simp only [accN, Array.toList_push]
          rw [show deg - r - 1 = (k0 - 1) + 1 by omega, List.drop_append_of_le_length (by simp [hszL]; omega)]
          have hlenD : (accT.toList.drop 1).length = k0 - 1 := by simp [hszL]
          have h1 : (accT.toList.drop 1 ++ [ci]).take (k0 - 1 + 1) =
              accT.toList.drop 1 ++ [ci] := List.take_of_length_le (by rw [List.length_append, hlenD]; simp)
          rw [h1, List.take_of_length_le (by omega)]
        rw [← Array.foldl_toList, ← Array.foldl_toList, hcat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpushEq : ∀ (m : Nat) (hm : m = accT.size) (hmlt : m < accN.size), accN[m]'hmlt = ci := by
        intro m hm hmlt; subst hm; exact Array.getElem_push_eq
      obtain ⟨trans, fF, sF, htsz, hfF, hstepF, hstF, hbufF, hc0F, hckF, hc1F, hkeptF, hrF⟩ :=
        ih (by omega) accN haccSz rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
                mw_ne (by unfold H4MemLayout.constZero H4MemLayout.scCoeffs; omega),
                mw_ne (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega),
                hkeptR _ (by decide)]; dsimp only; rw [mw_ne (by decide), hzL])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
                mw_ne (by unfold H4MemLayout.t6 H4MemLayout.scCoeffs; omega),
                mw_ne (by unfold H4MemLayout.t6 H4MemLayout.b2U32Buf; omega),
                hkeptR _ (by decide)]; dsimp only; rw [mw_ne (by decide), ht6L])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [ht5R, gl_ofNat_add, show k0 + 1 = deg - r by omega])
          (fun j hj => by
            dsimp only
            rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.t5; omega),
              mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.scCoeffs; omega),
              mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.scCoeffs; omega)]
            by_cases hjeq : j = k0
            · subst hjeq; rw [mw_eq]; exact (hpushEq k0 (by omega) hj).symm
            · rw [mw_ne (by omega), hkeptR _ (by unfold H4MemLayout.b2U32Buf H4MemLayout.ret0; omega)]
              dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.raL0; omega),
                hbufL j (by omega)]
              simp [accN, Array.getElem_push_lt (show j < accT.size by omega)])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by unfold H4MemLayout.scCoeffs; omega),
                mw_ne (by unfold H4MemLayout.scCoeffs H4MemLayout.b2U32Buf; omega),
                hkeptR _ (by decide)]; dsimp only; rw [mw_ne (by decide), hc0L, hacc0])
          (fun k hk2 hkLe => by
            dsimp only
            rw [mw_ne (by unfold H4MemLayout.scCoeffs H4MemLayout.t5; omega),
              mw_ne (by unfold H4MemLayout.scCoeffs; omega)]
            by_cases hkeq : k = k0 + 1
            · subst hkeq; rw [show H4MemLayout.scCoeffs + (k0 + 1) = H4MemLayout.scCoeffs + 1 + k0 by omega, mw_eq]
              exact (hpushEq (k0 + 1 - 1) (by omega) (by omega)).symm
            · rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.scCoeffs H4MemLayout.b2U32Buf; omega),
                hkeptR _ (by unfold H4MemLayout.scCoeffs H4MemLayout.ret0; omega)]; dsimp only
              rw [mw_ne (by unfold H4MemLayout.scCoeffs H4MemLayout.raL0; omega),
                hckL k hk2 (by omega)]
              simp [accN, Array.getElem_push_lt (show k - 1 < accT.size by omega)])
          (by dsimp only; rw [mw_ne (by decide), mw_eq, mw_ne (by unfold H4MemLayout.scCoeffs; omega),
                mw_ne (by unfold H4MemLayout.scCoeffs H4MemLayout.b2U32Buf; omega),
                hkeptR _ (by decide)]; dsimp only
              rw [mw_ne (by decide), hc1L, mw_ne (by unfold H4MemLayout.scCoeffs H4MemLayout.ret0; omega),
                mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.ret0; omega), hretR,
                hacc0, hhiStep, ext5_sub_sub_eq])
          hrn
      refine ⟨trans, fF, sF, htsz, by omega, by dsimp only at hstepR hstepF; omega, hstF,
        hbufF, hc0F, hckF, hc1F, ?_, hrF⟩
      have hk0_lt5 : k0 < 5 := by clear * - hdegHi hrle; omega
      intro a ha
      rw [hkeptF a ha]; dsimp only
      have hne_c1 : a ≠ H4MemLayout.scCoeffs + 1 := fun h => ha.2.2.2.2 ⟨by clear * - h; omega, by clear * - h; omega⟩
      have hne_ck : a ≠ H4MemLayout.scCoeffs + 1 + k0 := fun h => ha.2.2.2.2 ⟨by clear * - h hk0_lt5; omega, by clear * - h hk0_lt5; omega⟩
      have hne_bk : a ≠ H4MemLayout.b2U32Buf + k0 := fun h => ha.2.2.2.1 ⟨by clear * - h hk0_lt5; omega, by clear * - h hk0_lt5; omega⟩
      rw [mw_ne ha.2.2.1, mw_ne hne_c1, mw_ne hne_ck, mw_ne hne_bk, hkeptR a ha.2.1]; dsimp only; rw [mw_ne ha.1]
  -- Run `hrdLoop`:
  have hkeep14' : ∀ (vC1 : GoldilocksExt5) a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.t5 →
      a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 →
      ¬(H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32) →
      ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) →
      memWrite (memWrite (memWrite (memWrite s6.mem H4MemLayout.b2U32Buf (s6.mem H4MemLayout.ret0))
        H4MemLayout.scCoeffs (s6.mem H4MemLayout.ret0))
        (H4MemLayout.scCoeffs + 1) vC1)
        H4MemLayout.t5 (GoldilocksExt5.embed (Goldilocks.ofNat 1)) a = s.mem a := fun vC1 a h1 h2 h3 h4 h5 h6 h7 => by
    rw [mw_ne h3, mw_ne (by intro h; exact h7 ⟨by omega, by omega⟩),
      mw_ne (by intro h; exact h7 ⟨by omega, by omega⟩),
      mw_ne (by intro h; exact h6 ⟨by omega, by omega⟩),
      hkept6 a h2]; dsimp only; rw [mw_ne h1, mw_ne h4, mw_ne h5]
  obtain ⟨trans, fL, sL, htsz, hfL, hstepL, hstL, hbufL, hc0L, hckL, hc1L, hkeptL, hrL⟩ :=
    hrdLoop (deg - 1) (le_refl _) #[c0] (by simp; omega) rfl
      (by dsimp only; exact (hkeep14' _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega)
            (by unfold H4MemLayout.constZero H4MemLayout.scCoeffs; omega)).trans hzero)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept6 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [mw_ne (by decide), harg0, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by dsimp only; rw [mw_eq]; rw [show deg - (deg - 1) = 1 by omega]; rfl)
      (fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          Nat.add_zero, mw_eq, hret6]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hret6]; rfl)
      (fun k h2 hk => by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, mw_ne (by decide), mw_ne (by decide),
            mw_eq, hret6, hkept6 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hclaim]
          have hEx : (#[c0] : Array GoldilocksExt5).extract 1 (deg - (deg - 1)) = #[] := by
            apply Array.ext <;> simp [show deg - (deg - 1) = 1 by omega]
          rw [hEx, Array.foldl_empty, show (#[c0] : Array GoldilocksExt5)[0] = c0 from rfl]
          apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_sub, ext5_toModel_zero]; ring)
      hr14
  -- `b+26..30`: observe `trans` under dom 8 (`.whirSumcheck`) via `sub_chObsExt5_spec`:
  obtain ⟨_, f26, hf26, hr26⟩ := elim_storeImm_abs (by rw [hstL]; ps_at hsub, 26) (gl_lt_order_of_le_65536 (by decide)) hrL
  obtain ⟨_, f27, hf27, hr27⟩ := elim_storeImm_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr26
  dsimp only at hr27
  obtain ⟨_, f28, hf28, hr28⟩ := elim_loadA0_abs (by ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr27
  dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeA0_abs (by ps_at hsub, 29) (gl_lt_order_of_le_65536 (by decide)) hr28
  dsimp only at hr29
  obtain ⟨_, f30, hf30, hr30⟩ := elim_storeImm_abs (by ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hr29
  dsimp only at hr30
  have hkeepL : ∀ a, a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.t5 →
      a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 →
      ¬(H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32) →
      ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) → sL.mem a = s.mem a :=
    fun a h1 h2 h3 h4 h5 h6 h7 => (hkeptL a ⟨h1, h2, h3, h6, h7⟩).trans (hkeep14' _ a h1 h2 h3 h4 h5 h6 h7)
  have ht6L : (sL.mem H4MemLayout.t6).c0 = Goldilocks.ofNat deg := by
    rw [hkeptL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.t6 H4MemLayout.b2U32Buf; omega,
      by unfold H4MemLayout.t6 H4MemLayout.scCoeffs; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept6 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [mw_ne (by decide), harg0, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
  have ht7L : (sL.mem H4MemLayout.t7).c0 = Goldilocks.ofNat retSt := by
    rw [hkeptL _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.t7 H4MemLayout.b2U32Buf; omega,
      by unfold H4MemLayout.t7 H4MemLayout.scCoeffs; omega⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept6 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hra]
  obtain ⟨pend1, f31, s31, hf31, hstep31, hst31, hpend1, hch31, hnext31, hkept31, hr31⟩ :=
    sub_chObsExt5_spec (domId := 8) (src := H4MemLayout.b2U32Buf) (xs := trans)
      hobsE hsfl hunp hobsW hcp hfail rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkeepL _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega)
              (by unfold H4MemLayout.constZero H4MemLayout.scCoeffs; omega), hzero])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkeepL _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.constExtX2 H4MemLayout.b2U32Buf; omega)
              (by unfold H4MemLayout.constExtX2 H4MemLayout.scCoeffs; omega), hx2])
      (b2NextHOk_preserved hnext (by dsimp only at hstep6 hstepL ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              hkeepL _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by unfold H4MemLayout.b2NextH H4MemLayout.b2U32Buf; omega)
                (by unfold H4MemLayout.b2NextH H4MemLayout.scCoeffs; omega)]))
      (chMemInv_mem_congr_core hch (by dsimp only at hstep6 hstepL ⊢; omega) (fun a ha => by
        have hb := chCoreAddr_bounds ha
        dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          hkeepL a (by unfold H4MemLayout.raL0; omega) (by unfold H4MemLayout.ret0; omega)
            (by unfold H4MemLayout.t5; omega) (by unfold H4MemLayout.t6; omega)
            (by unfold H4MemLayout.t7; omega) (by unfold H4MemLayout.b2U32Buf; omega)
            (by unfold H4MemLayout.scCoeffs; omega)]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; apply congrArg GoldilocksExt5.embed
          rw [mw_ne (by decide), mw_ne (by decide), ht6L,
            show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, htsz])
      (by omega) (by rw [htsz]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega)
      (fun k hk => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.raL0; omega),
          mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.arg1; omega),
          mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.arg0; omega), hbufL k hk])
      (fun k hk => soteLoopUntouched_b2U32Buf (by omega) (by omega))
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hpcsObs hpcsSfl hpcsU hpcsW8 hfail_lt hpcsCp hr30
  -- `b+31`: sample challenge `α` via `sub_chSampExt5_spec`:
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeImm_abs (by rw [hst31]; ps_at hsub, 31) (gl_lt_order_of_le_65536 (by decide)) hr31
  obtain ⟨hcan1, ch', α, f33, s33, hf33, hstep33, hst33, hsampDisj, hret33, hch33, hnext33, hkept33, hr33⟩ :=
    sub_chSampExt5_spec hsamp hfl href hpack hunp hz1 hz08 hz9 hz10 hz18 rfl
      (by dsimp only; rw [mw_ne (by decide),
            hkept31 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkeepL _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega)
              (by unfold H4MemLayout.constZero H4MemLayout.scCoeffs; omega), hzero])
      (by dsimp only; rw [mw_ne (by decide),
            hkept31 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkeepL _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.constExtX2 H4MemLayout.b2U32Buf; omega)
              (by unfold H4MemLayout.constExtX2 H4MemLayout.scCoeffs; omega), hx2])
      (b2NextHOk_preserved hnext31 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (chMemInv_mem_congr_core hch31 (by dsimp only; omega) (fun a ha => by
        have hb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsSamp hpcsFl hpcsRef hpcsU hr32
  -- Extract `pend.AllCanonical` and exact `pend1.apply chBase = observeTaggedWith ... (pend.apply chBase)`:
  set tagD := (blake2bDomainOfId 8).hashBytes (trans.foldl (fun buf x => x.pushBytes buf) ByteArray.empty)
  have hcan0 : pend.AllCanonical := by
    cases pend with
    | empty => trivial
    | one ws0 => rw [hpend1] at hcan1; exact hcan1.1
    | two _ _ => exact False.elim hpend1
  have hpend1_apply : pend1.apply chBase =
      observeTaggedWith blake2bWhirOracle (pend.apply chBase) .whirSumcheck
        (trans.foldl (fun buf x => x.pushBytes buf) ByteArray.empty) := by
    cases pend with
    | empty =>
      rw [hpend1]; dsimp only [ChPend.apply, observeTaggedWith, blake2bWhirOracle]
      rw [rawDigToDigest_digestToRawDig]; rfl
    | one ws0 =>
      rw [hpend1]; dsimp only [ChPend.apply, observeTaggedWith, blake2bWhirOracle]
      rw [rawDigToDigest_digestToRawDig]; rfl
    | two _ _ => exact False.elim hpend1
  rw [hpend1_apply] at hsampDisj
  -- `b+32..39`: Horner evaluate `scCoeffs[0..deg]` at `α`, store in `claim`, return via `t7`:
  have hkeep33_sL : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 →
      a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 → s33.mem a = sL.mem a := by
    intro a hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    rw [hkept33 a ⟨hc, h7, h2, h3, h9, h10, h11, h12, h13, h8⟩]; dsimp only
    rw [mw_ne h1, hkept31 a ⟨hc, h4, h5, h3, h9, h10, h11, h12, h13, h8⟩]; dsimp only
    rw [mw_ne h1, mw_ne h6, mw_ne h5, mw_ne h4]
  obtain ⟨_, f34, hf34, hr34⟩ := elim_loadY_abs (by rw [hst33]; ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hr33
  obtain ⟨_, f35, hf35, hr35⟩ := elim_loadA0_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hr34
  dsimp only at hr35
  obtain ⟨f36, hf36, hr36⟩ := elim_movJ (by ps_at hsub, 34) hr35
  dsimp only at hr36
  obtain ⟨_, f37, hf37, hr37⟩ := elim_loadE_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hr36
  dsimp only at hr37
  have ht6_33 : (s33.mem H4MemLayout.t6).c0 = Goldilocks.ofNat deg := by
    rw [hkeep33_sL _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), ht6L]
  have hz33 : s33.mem H4MemLayout.constZero = GoldilocksExt5.zero := by
    rw [hkeep33_sL _ (chUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      hkeepL _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega)
        (by unfold H4MemLayout.constZero H4MemLayout.scCoeffs; omega), hzero]
  obtain ⟨f38, hf38, hr38⟩ := elim_horner_full deg (by dsimp only; exact ht6_33)
    (by ps_at hsub, 36) (gl_lt_order_of_le_65536 (by unfold H4MemLayout.scCoeffs; omega)) hr37
  dsimp only at hr38
  obtain ⟨_, f39, hf39, hr39⟩ := elim_storeE_abs (by ps_at hsub, 37) (gl_lt_order_of_le_65536 (by decide)) hr38
  dsimp only at hr39
  obtain ⟨_, f40, hf40, hr40⟩ := elim_ret (by ps_at hsub, 38) (by ps_at hsub, 39)
    (gl_lt_order_of_le_65536 (by decide)) hr39
  dsimp only at hr40
  let c0' := trans[0]'(by omega)
  let hiSum := (trans.extract 1 deg).foldl (fun a x => a.add x) GoldilocksExt5.zero
  let c1' := (claimIn.sub (c0'.add c0')).sub hiSum
  let coeffs : Array GoldilocksExt5 := Array.ofFn (n := deg + 1) fun i =>
    if h0 : i.val = 0 then c0' else if i.val = 1 then c1' else trans[i.val - 1]'(by omega)
  have hhorner : evalHornerMem s33.mem H4MemLayout.scCoeffs (s33.mem H4MemLayout.ret0) deg
      (s33.mem H4MemLayout.constZero) = evalPolyHorner coeffs α := by
    rw [hret33, hz33]
    apply evalHornerMem_eq_evalPolyHorner (by simp [coeffs])
    intro i hi
    have hsc33 : s33.mem (H4MemLayout.scCoeffs + i) = sL.mem (H4MemLayout.scCoeffs + i) :=
      hkeep33_sL _ (chUnchanged_580_599 (by unfold H4MemLayout.scCoeffs; omega) (by unfold H4MemLayout.scCoeffs; omega))
        (by unfold H4MemLayout.scCoeffs H4MemLayout.raL0; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.raL1; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.raL2; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.arg0; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.arg1; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.arg2; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.ret0; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.tmpSt; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.subI0; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.subI2; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.subT0; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.subT1; omega)
        (by unfold H4MemLayout.scCoeffs H4MemLayout.subT2; omega)
    rw [hsc33]
    simp only [coeffs, Array.getElem_ofFn]
    by_cases hi0 : i = 0
    · subst hi0; simp [hc0L, c0']
    · by_cases hi1 : i = 1
      · subst hi1; simp [hc1L, c0', c1', hiSum]
      · simp [hi0, hi1, hckL i (by omega) hi]
  refine ⟨hcan0, trans, ch', α, evalPolyHorner coeffs α, f40, _, htsz, by omega,
    by dsimp only at hstep6 hstepL hstep31 hstep33 ⊢; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr40⟩
  · dsimp only
    rw [mw_ne (by decide),
      hkeep33_sL _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), ht7L, gl_toNat_ofNat_lt hret]
  · intro cur rest hpf
    rcases hsampDisj with hs | hst
    · exact Or.inl (recvSumcheckPolyWith_of_trans hdegLo htsz hpf hs)
    · exact Or.inr hst
  · dsimp only; rw [mw_ne (by decide), hret33]
  · dsimp only; rw [mw_eq, hhorner]
  · exact chMemInv_mem_congr_core hch33 (by dsimp only; omega) (fun a ha => by
      have hb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.claim; omega)])
  · exact b2NextHOk_preserved hnext33 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)])
  · intro a ha
    dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.2.2.1,
      hkeep33_sL a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hkeepL a ha.2.1 ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.1.1.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-! ## 4. Subroutine 3: `sub_eqEval_spec` -/

/-- `sub_eq_eval`: computes `eq(xs, ys) = ∏_{i<n} ((1 - xs[i])*(1 - ys[i]) + xs[i]*ys[i])` into `ret0`,
matching `Cryptix.CertiWHIR.eqEval xs ys = some (s'.mem ret0)` bit-for-bit! -/
theorem sub_eqEval_spec {pcs : SubPc} {fuel retSt baseX baseY n : Nat}
    {xs ys : Array GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.eqEval (emitSubEqEval pcs))
    (hst : s.st = pcs.eqEval)
    (hone : s.mem H4MemLayout.constOne = GoldilocksExt5.one)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat baseX)
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat baseY)
    (harg2 : s.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat n))
    (hxSz : xs.size = n) (hySz : ys.size = n)
    (hxLt : baseX + n < Goldilocks.order) (hyLt : baseY + n < Goldilocks.order)
    (hxs : MemHasExt5Array s.mem baseX xs) (hys : MemHasExt5Array s.mem baseY ys)
    (hdisjX : ∀ k < n, baseX + k ≠ H4MemLayout.ret0 ∧ baseX + k ≠ H4MemLayout.subI0 ∧
      baseX + k ≠ H4MemLayout.subT0 ∧ baseX + k ≠ H4MemLayout.subT1 ∧ baseX + k ≠ H4MemLayout.subT2)
    (hdisjY : ∀ k < n, baseY + k ≠ H4MemLayout.ret0 ∧ baseY + k ≠ H4MemLayout.subI0 ∧
      baseY + k ≠ H4MemLayout.subT0 ∧ baseY + k ≠ H4MemLayout.subT1 ∧ baseY + k ≠ H4MemLayout.subT2)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.eqEval + 31 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      eqEval xs ys = some (s'.mem H4MemLayout.ret0) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ n) {fL : Nat} {sL : FsmState} (acc : GoldilocksExt5),
      sL.st = pcs.eqEval + 3 →
      sL.mem H4MemLayout.constOne = GoldilocksExt5.one →
      (sL.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat baseX →
      (sL.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat baseY →
      sL.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat n) →
      (sL.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (n - rem) →
      sL.mem H4MemLayout.ret0 = acc →
      MemHasExt5Array sL.mem baseX xs →
      MemHasExt5Array sL.mem baseY ys →
      (sL.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ f' s', f' < fL ∧ sL.step < s'.step ∧ s'.st = retSt ∧
        s'.mem H4MemLayout.ret0 =
          ((List.range' (n - rem) rem).foldl (fun a i =>
            let xi := xs[i]!
            let yi := ys[i]!
            a.mul (((GoldilocksExt5.one.sub xi).mul (GoldilocksExt5.one.sub yi)).add (xi.mul yi))) acc) ∧
        MemKept sL.mem s'.mem (fun a => a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ fL sL acc hstL _ _ _ harg2L hsi0 hretL _ _ hraL hrL
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstL]; ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_subMem_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_getE0 (by ps_at hsub, 5) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_brEq_taken (by ps_at hsub, 6) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [harg2L, hsi0, Nat.sub_zero]; dsimp only [GoldilocksExt5.embed]; exact gl_sub_self _) hrc
      dsimp only at hrd
      obtain ⟨_, fe, hfe, hre⟩ := elim_ret (by ps_at hsub, 29) (by ps_at hsub, 30)
        (gl_lt_order_of_le_65536 (by decide)) hrd
      dsimp only at hre
      refine ⟨fe, _, by omega, by dsimp only; omega, ?_, ?_, ?_, hre⟩
      · dsimp only; rw [hraL, gl_toNat_ofNat_lt hret]
      · exact hretL
      · exact fun _ _ => rfl
    | succ r ih =>
      intro hrle fL sL acc hstL honeL harg0L harg1L harg2L hsi0 hretL hxsL hysL hraL hrL
      set i0 : Nat := n - (r + 1)
      have hi0_lt : i0 < n := by omega
      have hn_lt : n < Goldilocks.order := by omega
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstL]; ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_subMem_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_getE0 (by ps_at hsub, 5) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_brEq_notTaken (by ps_at hsub, 6) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [harg2L, hsi0]; dsimp only [GoldilocksExt5.embed]
            intro hz
            have hN := congrArg Goldilocks.toNat ((gl_sub_eq_zero_iff _ _).mp hz)
            rw [gl_toNat_ofNat_lt hn_lt,
              gl_toNat_ofNat_lt (by omega)] at hN; omega) hrc
      dsimp only at hrd
      -- Load `xs[i0]` into `subT0`:
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hrd
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_movA1 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr8
      dsimp only at hr9
      obtain ⟨f10, hf10, hr10⟩ := elim_regLin_a1 (by ps_at hsub, 10) hr9
      dsimp only at hr10
      have hax : (((sL.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (sL.mem H4MemLayout.arg0).c0)).toNat = baseX + i0 := by
        rw [hsi0, harg0L, gl_regLin_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_idx (by ps_at hsub, 11) (by rw [hax]; omega) hr10
      dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_storeE_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr11
      dsimp only at hr12
      -- Load `ys[i0]` into `subT1`:
      obtain ⟨_, f13, hf13, hr13⟩ := elim_loadA0_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr12
      dsimp only at hr13
      obtain ⟨f14, hf14, hr14⟩ := elim_movA1 (by ps_at hsub, 14) hr13
      dsimp only at hr14
      obtain ⟨_, f15, hf15, hr15⟩ := elim_loadA0_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr14
      dsimp only at hr15
      obtain ⟨f16, hf16, hr16⟩ := elim_regLin_a1 (by ps_at hsub, 16) hr15
      dsimp only at hr16
      have hay : (((memWrite sL.mem H4MemLayout.subT0 (sL.mem (baseX + i0)) H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (memWrite sL.mem H4MemLayout.subT0 (sL.mem (baseX + i0)) H4MemLayout.arg1).c0)).toNat =
          baseY + i0 := by
        rw [mw_ne (by decide), mw_ne (by decide), hsi0, harg1L, gl_regLin_add, gl_toNat_ofNat_lt (by omega)]; omega
      rw [hax, Nat.zero_add] at hr16
      obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_idx (by ps_at hsub, 17) (by rw [hay]; omega) hr16
      dsimp only at hr17
      rw [hay, Nat.zero_add] at hr17
      obtain ⟨_, f18, hf18, hr18⟩ := elim_storeE_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr17
      dsimp only at hr18
      -- Compute `(2*x*y + 1 - x - y) * ret0 → ret0` and `subI0 += 1`:
      obtain ⟨_, f19, hf19, hr19⟩ := elim_mulMem_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr18
      dsimp only at hr19
      obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr19
      dsimp only at hr20
      obtain ⟨_, f21, hf21, hr21⟩ := elim_addMem_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr20
      dsimp only at hr21
      obtain ⟨_, f22, hf22, hr22⟩ := elim_addMem_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr21
      dsimp only at hr22
      obtain ⟨_, f23, hf23, hr23⟩ := elim_subMem_abs (by ps_at hsub, 23) (gl_lt_order_of_le_65536 (by decide)) hr22
      dsimp only at hr23
      obtain ⟨_, f24, hf24, hr24⟩ := elim_subMem_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hr23
      dsimp only at hr24
      obtain ⟨_, f25, hf25, hr25⟩ := elim_mulMem_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hr24
      dsimp only at hr25
      obtain ⟨_, f26, hf26, hr26⟩ := elim_storeE_abs (by ps_at hsub, 26) (gl_lt_order_of_le_65536 (by decide)) hr25
      dsimp only at hr26
      obtain ⟨_, f27, hf27, hr27⟩ := elim_incMem (by ps_at hsub, 27) (by ps_at hsub, 28)
        (gl_lt_order_of_le_65536 (by decide)) hr26
      dsimp only at hr27
      set xi := xs[i0]'(by omega)
      set yi := ys[i0]'(by omega)
      set acc' := acc.mul (((GoldilocksExt5.one.sub xi).mul (GoldilocksExt5.one.sub yi)).add (xi.mul yi))
      let m1 := memWrite sL.mem H4MemLayout.subT0 (sL.mem (baseX + i0))
      let m2 := memWrite m1 H4MemLayout.subT1 (m1 (baseY + i0))
      let m3 := memWrite m2 H4MemLayout.subT2 ((m1 (baseY + i0)).mul (m2 H4MemLayout.subT0))
      have hretNew : ((((((m1 (baseY + i0)).mul (m2 H4MemLayout.subT0)).add (m3 H4MemLayout.subT2)).add
          (m3 H4MemLayout.constOne)).sub (m3 H4MemLayout.subT0)).sub (m3 H4MemLayout.subT1)).mul
          (m3 H4MemLayout.ret0) = acc' := by
        dsimp only [m3, m2, m1, acc', xi, yi]
        rw [mw_ne (hdisjY i0 hi0_lt).2.2.1, mw_ne (by decide), mw_eq, mw_eq,
          mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), honeL,
          mw_ne (by decide), mw_ne (by decide), mw_eq, mw_ne (by decide), mw_eq,
          mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hretL,
          hxsL i0 (by omega), hysL i0 (by omega)]
        apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_sub, ext5_toModel_mul, ext5_toModel_one]; ring
      obtain ⟨f', s', hf', hstep', hst', hfin', hkept', hr'⟩ :=
        ih (by omega) acc' rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), honeL])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), harg0L])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), harg1L])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), harg2L])
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsi0,
                show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show i0 + 1 = n - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_eq]; exact hretNew)
          (fun k hk => by
            dsimp only; have hdx := hdisjX k (by omega)
            rw [mw_ne hdx.2.1, mw_ne hdx.1, mw_ne hdx.2.2.2.2, mw_ne hdx.2.2.2.1, mw_ne hdx.2.2.1, hxsL k hk])
          (fun k hk => by
            dsimp only; have hdy := hdisjY k (by omega)
            rw [mw_ne hdy.2.1, mw_ne hdy.1, mw_ne hdy.2.2.2.2, mw_ne hdy.2.2.2.1, mw_ne hdy.2.2.1, hysL k hk])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hraL])
          hr27
      refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', ?_, ?_, hr'⟩
      · rw [List.range'_succ, List.foldl_cons, show i0 + 1 = n - r by omega,
          getElem!_pos xs i0 (by omega), getElem!_pos ys i0 (by omega)]
        exact hfin'
      · intro a ha; rw [hkept' a ha]; dsimp only
        rw [mw_ne ha.2.1, mw_ne ha.1, mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.2.1]
  obtain ⟨f', s', hf', hstep', hst', hfin', hkept', hr'⟩ :=
    hloop n (le_refl _) GoldilocksExt5.one rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hone])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg1])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), harg2])
      (by dsimp only; rw [mw_eq]; rw [Nat.sub_self]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hone])
      (fun k hk => by dsimp only; have hdx := hdisjX k (by omega); rw [mw_ne hdx.2.1, mw_ne hdx.1, hxs k hk])
      (fun k hk => by dsimp only; have hdy := hdisjY k (by omega); rw [mw_ne hdy.2.1, mw_ne hdy.1, hys k hk])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hra]) hr3
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', ?_, ?_, hr'⟩
  · unfold eqEval
    rw [hxSz, hySz]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hfin', Nat.sub_self]
    congr 1
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrg : List.range' [0:n].start [0:n].size [0:n].step = List.range' 0 n := by
      simp [Std.Legacy.Range.size]
    rw [hrg]
    simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  · intro a ha; rw [hkept' a ha]; dsimp only; rw [mw_ne ha.2.1, mw_ne ha.1]

/-! ## 5. Subroutine 4: `sub_sampReadOod_spec` -/

/-- `sub_samp_read_ood`: squeezes `sp.oodN` OOD points into `oodPts[0..oodN-1]` (`chSampExt5`),
then reads `sp.oodN` OOD values into `oodVals[0..oodN-1]` (`readExt5`) and observes each under
`.whirOod` (`dom = 7`), matching `readOodSamplesWith blake2bWhirOracle` bit-for-bit! -/
theorem sub_sampReadOod_spec {sp : ScheduleParams} {pcs : SubPc} {fuel retSt : Nat}
    {chBase : V7Challenger} {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.sampReadOod (emitSubSampReadOod sp pcs))
    (hre : PhaseSlice table pcs.readExt5 (emitSubReadExt5 pcs))
    (hobsE : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hsfl : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hobsW : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs))
    (hcp : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hsamp : PhaseSlice table pcs.chSampExt5 (emitSubChSampExt5 pcs))
    (hfl : PhaseSlice table pcs.chFlushRaw (emitSubChFlushRaw pcs))
    (hpack : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hz1 : PhaseSlice table pcs.zeroB2From1 (emitZeroB2From1 pcs))
    (hz08 : PhaseSlice table pcs.zeroB2_0To8 (emitZeroB2_0To8 pcs))
    (href : PhaseSlice table pcs.chRefillRaw (emitSubChRefillRaw pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hz9 : pcs.zeroB2From9 = pcs.zeroB2From1 + 8)
    (hz10 : pcs.zeroB2From10 = pcs.zeroB2From1 + 9)
    (hz18 : pcs.zeroB2_1To8 = pcs.zeroB2_0To8 + 1)
    (hoodN : sp.oodN = 2)
    (hst : s.st = pcs.sampReadOod)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.sampReadOod + 26 < Goldilocks.order)
    (hpcsObs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsSfl : pcs.soteFlush + 28 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hpcsW8 : pcs.chObsW8 + 9 < Goldilocks.order)
    (hfail_lt : pcs.failPc < Goldilocks.order)
    (hpcsCp : pcs.copyW8 + 14 < Goldilocks.order)
    (hpcsSamp : pcs.chSampExt5 + 40 < Goldilocks.order)
    (hpcsFl : pcs.chFlushRaw + 54 < Goldilocks.order)
    (hpcsRef : pcs.chRefillRaw + 32 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    pend.AllCanonical ∧
    ∃ (p0 p1 v0 v1 : GoldilocksExt5) (ch1 : V7Challenger) (pend' : ChPend)
      (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∀ (cur : TwoCursor) (rest : ByteArray),
        HasFrontPrefix cur (v0.pushBytes (v1.pushBytes ByteArray.empty |> fun _ => ByteArray.empty) ++
          v1.pushBytes ByteArray.empty ++ rest) →
        (readOodSamplesWith blake2bWhirOracle cur (pend.apply chBase) 2 =
            some ({ cur with front := cur.front + 80 }, pend'.apply ch1, #[(p0, v0), (p1, v1)]) ∧
          HasFrontPrefix { cur with front := cur.front + 80 } rest) ∨
        ChStuckOnTape tape) ∧
      s'.mem H4MemLayout.oodPts = p0 ∧ s'.mem (H4MemLayout.oodPts + 1) = p1 ∧
      s'.mem H4MemLayout.oodVals = v0 ∧ s'.mem (H4MemLayout.oodVals + 1) = v1 ∧
      ChMemInv ch1 pend' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) ∧
        ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Unroll the 2-iteration `sood_p_loop` and 2-iteration `sood_v_loop` directly (`sp.oodN = 2`!):
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  -- `p` iter 0:
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨f5, hf5, hr5⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
    (by dsimp only; rw [mw_eq, hoodN]; exact gl_ofNat_ne_of_ne (a := 0) (b := 2) (by decide) (by decide) (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨hcan0, ch0, p0, f7, s7, hf7, hstep7, hst7, hsamp0, hret7, hch7, hnext7, hkept7, hr7⟩ :=
    sub_chSampExt5_spec hsamp hfl href hpack hunp hz1 hz08 hz9 hz10 hz18 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hzero])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        have hb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.t6; omega), mw_ne (by unfold H4MemLayout.t7; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsSamp hpcsFl hpcsRef hpcsU hr6
  have ht6_7 : (s7.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 0 := by
    rw [hkept7 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by rw [hst7]; ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr7
  obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  have h0n : (s7.mem H4MemLayout.t6).c0.toNat = 0 := by rw [ht6_7]; rfl
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_idx (by ps_at hsub, 8) (by rw [h0n]; decide) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_storeA0_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  rw [h0n, Nat.add_zero, hret7] at hr11
  -- `p` iter 1:
  obtain ⟨_, f12, hf12, hr12⟩ := elim_loadA0_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr11
  dsimp only at hr12
  obtain ⟨f13, hf13, hr13⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
    (by dsimp only; rw [mw_eq, hoodN]; dsimp only [GoldilocksExt5.embed]
        rw [ht6_7, show (Goldilocks.ofNat 0).add (Goldilocks.ofNat 1) = Goldilocks.ofNat 1 from gl_ofNat_add 0 1]
        exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_storeImm_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  obtain ⟨_, ch1, p1, f15, s15, hf15, hstep15, hst15, hsamp1, hret15, hch15, hnext15, hkept15, hr15⟩ :=
    sub_chSampExt5_spec hsamp hfl href hpack hunp hz1 hz08 hz9 hz10 hz18 rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept7 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hzero])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept7 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext7 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (chMemInv_mem_congr_core hch7 (by dsimp only; omega) (fun a ha => by
        have hb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.t6; omega), mw_ne (by unfold H4MemLayout.oodPts; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsSamp hpcsFl hpcsRef hpcsU hr14
  have ht6_15 : (s15.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 1 := by
    rw [hkept15 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [ht6_7, gl_ofNat_add]
  obtain ⟨_, f16, hf16, hr16⟩ := elim_loadA0_abs (by rw [hst15]; ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr15
  obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr16
  dsimp only at hr17
  have h1n : (s15.mem H4MemLayout.t6).c0.toNat = 1 := by rw [ht6_15]; rfl
  obtain ⟨_, f18, hf18, hr18⟩ := elim_storeE_idx (by ps_at hsub, 8) (by rw [h1n]; decide) hr17
  dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_storeA0_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr18
  dsimp only at hr19
  rw [h1n, hret15] at hr19
  -- Exit `sood_p_loop`, set `t6 := 0`:
  obtain ⟨_, f20, hf20, hr20⟩ := elim_loadA0_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  obtain ⟨f21, hf21, hr21⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
    (by dsimp only; rw [mw_eq, hoodN]; dsimp only [GoldilocksExt5.embed]; rw [ht6_15, gl_ofNat_add]) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_storeImm_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  -- `v` iter 0: read `v0`, store at `oodVals`, observe under dom 7:
  obtain ⟨_, f23, hf23, hr23⟩ := elim_loadA0_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr22
  dsimp only at hr23
  obtain ⟨f24, hf24, hr24⟩ := elim_brEq_notTaken (by ps_at hsub, 12) (by omega)
    (by dsimp only; rw [mw_eq, hoodN]; exact gl_ofNat_ne_of_ne (a := 0) (b := 2) (by decide) (by decide) (by decide)) hr23
  dsimp only at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_storeImm_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr24
  dsimp only at hr25
  obtain ⟨v0, f26, s26, hf26, hstep26, hst26, hret26, hkept26, hr26⟩ :=
    sub_readExt5_spec hre rfl
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr25
  have ht6_26 : (s26.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 0 := by
    rw [hkept26 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
  have h0n26 : (s26.mem H4MemLayout.t6).c0.toNat = 0 := by rw [ht6_26]; rfl
  obtain ⟨_, f27, hf27, hr27⟩ := elim_loadA0_abs (by rw [hst26]; ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr26
  obtain ⟨_, f28, hf28, hr28⟩ := elim_loadE_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr27
  dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeE_idx (by ps_at hsub, 16) (by rw [h0n26]; decide) hr28
  dsimp only at hr29
  obtain ⟨_, f30, hf30, hr30⟩ := elim_storeImm_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr29
  dsimp only at hr30
  obtain ⟨f31, hf31, hr31⟩ := elim_addA0 (by ps_at hsub, 18) hr30
  dsimp only at hr31
  obtain ⟨_, f32, hf32, hr32⟩ := elim_storeA0_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr31
  dsimp only at hr32
  obtain ⟨_, f33, hf33, hr33⟩ := elim_storeImm_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr32
  dsimp only at hr33
  obtain ⟨_, f34, hf34, hr34⟩ := elim_storeImm_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr33
  dsimp only at hr34
  rw [h0n26, Nat.add_zero, hret26] at hr34
  obtain ⟨pendA, f35, s35, hf35, hstep35, hst35, hpendA, hch35, hnext35, hkept35, hr35⟩ :=
    sub_chObsExt5_spec (domId := 7) (src := H4MemLayout.oodVals) (xs := #[v0])
      hobsE hsfl hunp hobsW hcp hfail rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by decide), hkept26 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept15 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept7 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hzero])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by decide), hkept26 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept15 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept7 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext15 (by dsimp only at hstep26 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              mw_ne (by decide), hkept26 _ (by decide)]; dsimp only
            rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (chMemInv_mem_congr_core hch15 (by dsimp only at hstep26 ⊢; omega) (fun a ha => by
        have hb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          mw_ne (by unfold H4MemLayout.oodVals; omega), hkept26 a (by unfold H4MemLayout.ret0; omega)]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.t6; omega),
          mw_ne (by unfold H4MemLayout.t6; omega), mw_ne (by unfold H4MemLayout.oodPts; omega)]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [ht6_26, gl_ofNat_add, Nat.zero_add, gl_ofNat_add, Nat.add_zero])
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by simp) (by simp [H4MemLayout.oodVals, Goldilocks.order])
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; dsimp only; rw [Nat.add_zero, mw_ne (by decide), mw_ne (by decide),
          mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (fun k hk => by
        unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.oodVals H4MemLayout.b2NextH
          H4MemLayout.b2IsFirst H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt
          H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subT0
          H4MemLayout.b2ByteAcc H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT1
        omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hpcsObs hpcsSfl hpcsU hpcsW8 hfail_lt hpcsCp hr34
  obtain ⟨_, f36, hf36, hr36⟩ := elim_incMem (by rw [hst35]; ps_at hsub, 22) (by rw [hst35]; ps_at hsub, 23)
    (gl_lt_order_of_le_65536 (by decide)) hr35
  have ht6_35 : (s35.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 0 := by
    rw [hkept35 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), ht6_26]
  -- `v` iter 1: read `v1`, store at `oodVals + 1`, observe under dom 7:
  obtain ⟨_, f37, hf37, hr37⟩ := elim_loadA0_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr36
  dsimp only at hr37
  obtain ⟨f38, hf38, hr38⟩ := elim_brEq_notTaken (by ps_at hsub, 12) (by omega)
    (by dsimp only; rw [mw_eq, hoodN]; dsimp only [GoldilocksExt5.embed]
        rw [ht6_35, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
        exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr37
  dsimp only at hr38
  obtain ⟨_, f39, hf39, hr39⟩ := elim_storeImm_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr38
  dsimp only at hr39
  obtain ⟨v1, f40, s40, hf40, hstep40, hst40, hret40, hkept40, hr40⟩ :=
    sub_readExt5_spec hre rfl
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr39
  have ht6_40 : (s40.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 1 := by
    rw [hkept40 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [ht6_35, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
  have h1n40 : (s40.mem H4MemLayout.t6).c0.toNat = 1 := by rw [ht6_40]; rfl
  obtain ⟨_, f41, hf41, hr41⟩ := elim_loadA0_abs (by rw [hst40]; ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr40
  obtain ⟨_, f42, hf42, hr42⟩ := elim_loadE_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr41
  dsimp only at hr42
  obtain ⟨_, f43, hf43, hr43⟩ := elim_storeE_idx (by ps_at hsub, 16) (by rw [h1n40]; decide) hr42
  dsimp only at hr43
  obtain ⟨_, f44, hf44, hr44⟩ := elim_storeImm_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr43
  dsimp only at hr44
  obtain ⟨f45, hf45, hr45⟩ := elim_addA0 (by ps_at hsub, 18) hr44
  dsimp only at hr45
  obtain ⟨_, f46, hf46, hr46⟩ := elim_storeA0_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr45
  dsimp only at hr46
  obtain ⟨_, f47, hf47, hr47⟩ := elim_storeImm_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr46
  dsimp only at hr47
  obtain ⟨_, f48, hf48, hr48⟩ := elim_storeImm_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr47
  dsimp only at hr48
  rw [h1n40, hret40] at hr48
  obtain ⟨pendB, f49, s49, hf49, hstep49, hst49, hpendB, hch49, hnext49, hkept49, hr49⟩ :=
    sub_chObsExt5_spec (domId := 7) (src := H4MemLayout.oodVals + 1) (xs := #[v1])
      hobsE hsfl hunp hobsW hcp hfail rfl
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by decide), hkept40 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide),
            hkept35 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept26 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept15 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept7 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hzero])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by decide), hkept40 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide),
            hkept35 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept26 _ (by decide)]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept15 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            hkept7 _ ⟨chUnchanged_lt_378 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
          rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext35 (by dsimp only at hstep40 ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              mw_ne (by decide), hkept40 _ (by decide)]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
      (chMemInv_mem_congr_core hch35 (by dsimp only at hstep40 ⊢; omega) (fun a ha => by
        have hb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          mw_ne (by unfold H4MemLayout.oodVals; omega), hkept40 a (by unfold H4MemLayout.ret0; omega)]; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.t6; omega)]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [ht6_40, gl_ofNat_add, show 1 + H4MemLayout.oodVals = H4MemLayout.oodVals + 1 by omega,
            gl_ofNat_add, Nat.add_zero])
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by simp) (by simp [H4MemLayout.oodVals, Goldilocks.order])
      (fun k hk => by
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; dsimp only; rw [Nat.add_zero, mw_ne (by decide), mw_ne (by decide),
          mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (fun k hk => by
        unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.oodVals H4MemLayout.b2NextH
          H4MemLayout.b2IsFirst H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt
          H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subT0
          H4MemLayout.b2ByteAcc H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT1
        omega)
      (by dsimp only; rw [mw_eq]; rfl) (by omega)
      hpcsObs hpcsSfl hpcsU hpcsW8 hfail_lt hpcsCp hr48
  obtain ⟨_, f50, hf50, hr50⟩ := elim_incMem (by rw [hst49]; ps_at hsub, 22) (by rw [hst49]; ps_at hsub, 23)
    (gl_lt_order_of_le_65536 (by decide)) hr49
  have ht6_49 : (s49.mem H4MemLayout.t6).c0 = Goldilocks.ofNat 1 := by
    rw [hkept49 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), ht6_40]
  obtain ⟨_, f51, hf51, hr51⟩ := elim_loadA0_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr50
  dsimp only at hr51
  obtain ⟨f52, hf52, hr52⟩ := elim_brEq_taken (by ps_at hsub, 12) (by omega)
    (by dsimp only; rw [mw_eq, hoodN]; dsimp only [GoldilocksExt5.embed]
        rw [ht6_49, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]) hr51
  dsimp only at hr52
  obtain ⟨_, f53, hf53, hr53⟩ := elim_ret (by ps_at hsub, 24) (by ps_at hsub, 25)
    (gl_lt_order_of_le_65536 (by decide)) hr52
  dsimp only at hr53
  have hkeepAll : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.arg0 → a ≠ H4MemLayout.arg1 → a ≠ H4MemLayout.arg2 →
      a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 → a ≠ H4MemLayout.subT0 →
      a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      ¬(H4MemLayout.oodPts ≤ a ∧ a < H4MemLayout.oodPts + 2) →
      ¬(H4MemLayout.oodVals ≤ a ∧ a < H4MemLayout.oodVals + 2) →
      s49.mem a = s.mem a := by
    intro a hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    rw [hkept49 a ⟨hc, h4, h5, h3, h11, h12, h13, h14, h15, h8⟩]; dsimp only
    rw [mw_ne h1, mw_ne h6, mw_ne h5, mw_ne h4, mw_ne (by intro h; exact h17 ⟨by omega, by omega⟩),
      hkept40 a h7]; dsimp only
    rw [mw_ne h1, mw_ne h9, hkept35 a ⟨hc, h4, h5, h3, h11, h12, h13, h14, h15, h8⟩]; dsimp only
    rw [mw_ne h1, mw_ne h6, mw_ne h5, mw_ne h4, mw_ne (by intro h; exact h17 ⟨by omega, by omega⟩),
      hkept26 a h7]; dsimp only
    rw [mw_ne h1, mw_ne h9, mw_ne h9, mw_ne (by intro h; exact h16 ⟨by omega, by omega⟩),
      hkept15 a ⟨hc, h7, h2, h3, h11, h12, h13, h14, h15, h8⟩]; dsimp only
    rw [mw_ne h1, mw_ne h9, mw_ne (by intro h; exact h16 ⟨by omega, by omega⟩),
      hkept7 a ⟨hc, h7, h2, h3, h11, h12, h13, h14, h15, h8⟩]; dsimp only
    rw [mw_ne h1, mw_ne h9, mw_ne h10]
  have hpendB_apply : pendB.apply ch1 =
      observeTaggedWith blake2bWhirOracle
        (observeTaggedWith blake2bWhirOracle ch1 .whirOod (v0.pushBytes ByteArray.empty))
        .whirOod (v1.pushBytes ByteArray.empty) := by
    rw [hpendA] at hpendB
    rw [hpendB]; dsimp only [ChPend.apply, observeTaggedWith, blake2bWhirOracle]
    rw [rawDigToDigest_digestToRawDig, rawDigToDigest_digestToRawDig]
    rfl
  refine ⟨hcan0, p0, p1, v0, v1, ch1, pendB, f53, _, by omega,
    by dsimp only at hstep7 hstep15 hstep26 hstep35 hstep40 hstep49 ⊢; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr53⟩
  · dsimp only; rw [mw_ne (by decide),
      hkept49 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept40 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide),
      hkept35 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept26 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept15 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept7 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hra, gl_toNat_ofNat_lt hret]
  · intro cur rest hpf
    rcases hsamp0 with hs0 | hst
    · rcases hsamp1 with hs1 | hst
      · left
        have hpf' : HasFrontPrefix cur (v0.pushBytes ByteArray.empty ++ (v1.pushBytes ByteArray.empty ++ rest)) := by
          simpa [ByteArray.append_assoc] using hpf
        obtain ⟨hrv0, hpf1⟩ := readFrontExt5_of_hasFrontPrefix hpf'
        obtain ⟨hrv1, hpf2⟩ := readFrontExt5_of_hasFrontPrefix hpf1
        refine ⟨?_, by simpa [Nat.add_assoc] using hpf2⟩
        unfold readOodSamplesWith
        dsimp only
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        have hrg2 : List.range' [0:2].start [0:2].size [0:2].step = [0, 1] := by
          simp [Std.Legacy.Range.size, List.range'_succ]
        rw [hrg2]
        simp only [ChPend.apply] at hs1
        simp only [List.forIn_cons, List.forIn_nil, hs0, hs1, bind, Option.bind_some, pure]
        rw [Std.Legacy.Range.forIn_eq_forIn_range', hrg2]
        simp only [List.forIn_cons, List.forIn_nil, hrv0, hrv1, bind, Option.bind_some, pure,
          ← hpendB_apply]
        rfl
      · exact Or.inr hst
    · exact Or.inr hst
  · dsimp only; rw [mw_ne (by decide),
      hkept49 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept40 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide),
      hkept35 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept26 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept15 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), Nat.add_zero, mw_eq]
  · dsimp only; rw [mw_ne (by decide),
      hkept49 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept40 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide),
      hkept35 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept26 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
  · dsimp only; rw [mw_ne (by decide),
      hkept49 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept40 _ (by decide)]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide),
      hkept35 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), Nat.add_zero, mw_eq]
  · dsimp only; rw [mw_ne (by decide),
      hkept49 _ ⟨chUnchanged_ge_616 (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
  · exact chMemInv_mem_congr_core hch49 (by dsimp only; omega) (fun a ha => by
      have hb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.t6; omega)])
  · exact b2NextHOk_preserved hnext49 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)])
  · intro a ha; dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.2.2.1,
      hkeepAll a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-! ## 6. Subroutine 5: `sub_glueOod_spec` -/

/-- `sub_glue_ood`: appends `sp.oodN` (`= 2`) OOD claims at `foldStart = arg0` into
`gluedCoeff/Y/Start[cnt .. cnt + 1]`, updating `gluedCnt += 2`, `claim`, and `crPow`! -/
theorem sub_glueOod_spec {sp : ScheduleParams} {pcs : SubPc} {fuel retSt cnt foldStart : Nat}
    {p0 p1 v0 v1 claimIn crIn combR : GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.glueOod (emitSubGlueOod sp pcs))
    (hoodN : sp.oodN = 2)
    (hst : s.st = pcs.glueOod)
    (hcnt : (s.mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat cnt)
    (hcnt_lt : cnt + 2 ≤ H4MemLayout.maxGlued)
    (harg0 : s.mem H4MemLayout.arg0 = GoldilocksExt5.embed (Goldilocks.ofNat foldStart))
    (hp0 : s.mem H4MemLayout.oodPts = p0) (hp1 : s.mem (H4MemLayout.oodPts + 1) = p1)
    (hv0 : s.mem H4MemLayout.oodVals = v0) (hv1 : s.mem (H4MemLayout.oodVals + 1) = v1)
    (hclaim : s.mem H4MemLayout.claim = claimIn)
    (hcr : s.mem H4MemLayout.crPow = crIn)
    (hcomb : s.mem H4MemLayout.combRand = combR)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.glueOod + 26 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (s'.mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat (cnt + 2) ∧
      s'.mem (H4MemLayout.gluedCoeff + cnt) = crIn ∧
      s'.mem (H4MemLayout.gluedCoeff + (cnt + 1)) = crIn.mul combR ∧
      s'.mem (H4MemLayout.gluedY + cnt) = p0 ∧
      s'.mem (H4MemLayout.gluedY + (cnt + 1)) = p1 ∧
      s'.mem (H4MemLayout.gluedStart + cnt) = GoldilocksExt5.embed (Goldilocks.ofNat foldStart) ∧
      s'.mem (H4MemLayout.gluedStart + (cnt + 1)) = GoldilocksExt5.embed (Goldilocks.ofNat foldStart) ∧
      s'.mem H4MemLayout.claim = (claimIn.add (v0.mul crIn)).add (v1.mul (crIn.mul combR)) ∧
      s'.mem H4MemLayout.crPow = (crIn.mul combR).mul combR ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.gluedCnt ∧
        a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.crPow ∧
        a ≠ H4MemLayout.gluedCoeff + cnt ∧ a ≠ H4MemLayout.gluedCoeff + (cnt + 1) ∧
        a ≠ H4MemLayout.gluedY + cnt ∧ a ≠ H4MemLayout.gluedY + (cnt + 1) ∧
        a ≠ H4MemLayout.gluedStart + cnt ∧ a ≠ H4MemLayout.gluedStart + (cnt + 1)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Single-step body lemma `b+1..23` for iteration `k ∈ {0, 1}`:
  have hone : ∀ {k cK fK : Nat} {pk vk clK crK : GoldilocksExt5} {sK : FsmState},
      k < 2 → cK < H4MemLayout.maxGlued →
      sK.st = pcs.glueOod + 1 →
      (sK.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat k →
      (sK.mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat cK →
      sK.mem H4MemLayout.arg0 = GoldilocksExt5.embed (Goldilocks.ofNat foldStart) →
      sK.mem (H4MemLayout.oodPts + k) = pk →
      sK.mem (H4MemLayout.oodVals + k) = vk →
      sK.mem H4MemLayout.claim = clK →
      sK.mem H4MemLayout.crPow = crK →
      sK.mem H4MemLayout.combRand = combR →
      runWhirVerFsmFuel table pubIo memSize tape fK sK = some true →
      ∃ f' s', f' < fK ∧ sK.step < s'.step ∧ s'.st = pcs.glueOod + 1 ∧
        (s'.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (k + 1) ∧
        (s'.mem H4MemLayout.gluedCnt).c0 = Goldilocks.ofNat (cK + 1) ∧
        s'.mem (H4MemLayout.gluedCoeff + cK) = crK ∧
        s'.mem (H4MemLayout.gluedY + cK) = pk ∧
        s'.mem (H4MemLayout.gluedStart + cK) = GoldilocksExt5.embed (Goldilocks.ofNat foldStart) ∧
        s'.mem H4MemLayout.claim = clK.add (vk.mul crK) ∧
        s'.mem H4MemLayout.crPow = crK.mul combR ∧
        MemKept sK.mem s'.mem (fun a => a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.gluedCnt ∧
          a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.crPow ∧
          a ≠ H4MemLayout.gluedCoeff + cK ∧ a ≠ H4MemLayout.gluedY + cK ∧
          a ≠ H4MemLayout.gluedStart + cK) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro k cK fK pk vk clK crK sK hk hcK hstK hsi0 hcKMem harg0K hpk hvk hclK hcrK hcbK hrK
    have hk_n : (sK.mem H4MemLayout.subI0).c0.toNat = k := by
      rw [hsi0, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
    have hc_n : (sK.mem H4MemLayout.gluedCnt).c0.toNat = cK := by
      rw [hcKMem, gl_toNat_ofNat_lt (by unfold H4MemLayout.maxGlued Goldilocks.order at *; omega)]
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstK]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hrK
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 2) (by omega)
      (by rw [hsi0, hoodN]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_idx (by ps_at hsub, 5)
      (by rw [hc_n]; unfold H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    have hk_n5 : (memWrite sK.mem (H4MemLayout.gluedCoeff + cK) (sK.mem H4MemLayout.crPow) H4MemLayout.subI0).c0.toNat = k := by
      rw [mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.subI0; omega)]; exact hk_n
    rw [hc_n] at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_idx (by ps_at hsub, 7)
      (by rw [hk_n5]; unfold H4MemLayout.oodPts Goldilocks.order; omega) hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    have hc_n8 : (memWrite sK.mem (H4MemLayout.gluedCoeff + cK) (sK.mem H4MemLayout.crPow) H4MemLayout.gluedCnt).c0.toNat = cK := by
      rw [mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.gluedCnt; omega)]; exact hc_n
    obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_idx (by ps_at hsub, 9)
      (by rw [hc_n8]; unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_loadA0_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr10
    dsimp only at hr11
    rw [hc_n8, hk_n5] at hr11
    have hc_n11 : (memWrite (memWrite sK.mem (H4MemLayout.gluedCoeff + cK) (sK.mem H4MemLayout.crPow))
        (H4MemLayout.gluedY + cK)
        (memWrite sK.mem (H4MemLayout.gluedCoeff + cK) (sK.mem H4MemLayout.crPow) (H4MemLayout.oodPts + k))
        H4MemLayout.gluedCnt).c0.toNat = cK := by
      rw [mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.gluedCnt; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.gluedCnt; omega)]; exact hc_n
    obtain ⟨_, f12, hf12, hr12⟩ := elim_storeE_idx (by ps_at hsub, 12)
      (by rw [hc_n11]; unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued Goldilocks.order at *; omega) hr11
    dsimp only at hr12
    obtain ⟨_, f13, hf13, hr13⟩ := elim_storeA0_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr12
    dsimp only at hr13
    obtain ⟨_, f14, hf14, hr14⟩ := elim_loadA0_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr13
    dsimp only at hr14
    rw [hc_n11] at hr14
    let mG1 := memWrite sK.mem (H4MemLayout.gluedCoeff + cK) (sK.mem H4MemLayout.crPow)
    let mG2 := memWrite mG1 (H4MemLayout.gluedY + cK) (mG1 (H4MemLayout.oodPts + k))
    let mG3 := memWrite mG2 (H4MemLayout.gluedStart + cK) (mG2 H4MemLayout.arg0)
    have hk_n14 : (memWrite mG3 H4MemLayout.gluedCnt
        (GoldilocksExt5.embed ((mG2 H4MemLayout.gluedCnt).c0.add (Goldilocks.ofNat 1)))
        H4MemLayout.subI0).c0.toNat = k := by
      dsimp only [mG3, mG2, mG1]
      rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.subI0; omega)]; exact hk_n
    obtain ⟨_, f15, hf15, hr15⟩ := elim_loadE_idx (by ps_at hsub, 15)
      (by rw [hk_n14]; unfold H4MemLayout.oodVals Goldilocks.order; omega) hr14
    dsimp only at hr15
    obtain ⟨_, f16, hf16, hr16⟩ := elim_mulMem_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr15
    dsimp only at hr16
    obtain ⟨_, f17, hf17, hr17⟩ := elim_addMem_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hr16
    dsimp only at hr17
    obtain ⟨_, f18, hf18, hr18⟩ := elim_storeE_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr17
    dsimp only at hr18
    obtain ⟨_, f19, hf19, hr19⟩ := elim_loadE_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr18
    dsimp only at hr19
    obtain ⟨_, f20, hf20, hr20⟩ := elim_mulMem_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr19
    dsimp only at hr20
    obtain ⟨_, f21, hf21, hr21⟩ := elim_storeE_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr20
    dsimp only at hr21
    obtain ⟨_, f22, hf22, hr22⟩ := elim_incMem (by ps_at hsub, 22) (by ps_at hsub, 23)
      (gl_lt_order_of_le_65536 (by decide)) hr21
    dsimp only at hr22
    rw [hk_n14] at hr22
    refine ⟨f22, _, by omega, by dsimp only; omega, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr22⟩
    · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.subI0; omega), hsi0,
        show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
      rw [mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.gluedCnt; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.gluedCnt; omega), hcKMem, gl_ofNat_add]
    · dsimp only; rw [mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.claim; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.gluedCnt; omega),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
        mw_eq, hcrK]
    · dsimp only; rw [mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.claim; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.gluedCnt; omega),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega),
        mw_eq, mw_ne (by unfold H4MemLayout.oodPts H4MemLayout.gluedCoeff; omega), hpk]
    · dsimp only; rw [mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.claim; omega),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.gluedCnt; omega),
        mw_eq, mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.arg0; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.arg0; omega), harg0K]
    · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]
      rw [mw_ne (by unfold H4MemLayout.oodVals H4MemLayout.gluedCnt; omega),
        mw_ne (by unfold H4MemLayout.oodVals H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega),
        mw_ne (by unfold H4MemLayout.oodVals H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega),
        mw_ne (by unfold H4MemLayout.oodVals H4MemLayout.gluedCoeff; omega),
        mw_ne (by decide), mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.crPow; omega),
        mw_ne (by decide), mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.claim; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.claim; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.claim; omega), hvk, hcrK, hclK]
      apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
    · dsimp only; rw [mw_ne (by decide), mw_eq]
      rw [mw_ne (by decide), mw_ne (by decide),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.crPow; omega),
        mw_ne (by decide), mw_ne (by decide),
        mw_ne (by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.combRand; omega),
        mw_ne (by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.combRand; omega),
        mw_ne (by unfold H4MemLayout.gluedCoeff H4MemLayout.combRand; omega), hcrK, hcbK]
    · intro a ha; dsimp only
      rw [mw_ne ha.1, mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1,
        mw_ne ha.2.2.2.2.2.2, mw_ne ha.2.2.2.2.2.1, mw_ne ha.2.2.2.2.1]
  -- Entry `b+0`, run iter 0, iter 1, then exit `b+1,2,24,25`:
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f1, s1, hf1, hstep1, hst1, hsi1, hcnt1, hgc0, hgy0, hgs0, hcl1, hcr1, hkept1, hr1⟩ :=
    hone (k := 0) (cK := cnt) (pk := p0) (vk := v0) (clK := claimIn) (crK := crIn)
      (by decide) (by omega) rfl (by dsimp only; rw [mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), hcnt])
      (by dsimp only; rw [mw_ne (by decide), harg0])
      (by dsimp only; rw [Nat.add_zero, mw_ne (by decide), hp0])
      (by dsimp only; rw [Nat.add_zero, mw_ne (by decide), hv0])
      (by dsimp only; rw [mw_ne (by decide), hclaim])
      (by dsimp only; rw [mw_ne (by decide), hcr])
      (by dsimp only; rw [mw_ne (by decide), hcomb]) hr0
  obtain ⟨f2, s2, hf2, hstep2, hst2, hsi2, hcnt2, hgc1, hgy1, hgs1, hcl2, hcr2, hkept2, hr2⟩ :=
    hone (k := 1) (cK := cnt + 1) (pk := p1) (vk := v1)
      (clK := claimIn.add (v0.mul crIn)) (crK := crIn.mul combR) (by decide) (by omega) hst1 hsi1 hcnt1
      (by rw [hkept1 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.arg0 H4MemLayout.gluedCoeff; omega,
            by unfold H4MemLayout.arg0 H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
            by unfold H4MemLayout.arg0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]; dsimp only; rw [mw_ne (by decide), harg0])
      (by rw [hkept1 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.oodPts H4MemLayout.gluedCoeff; omega,
            by unfold H4MemLayout.oodPts H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
            by unfold H4MemLayout.oodPts H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]; dsimp only; rw [mw_ne (by decide), hp1])
      (by rw [hkept1 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.oodVals H4MemLayout.gluedCoeff; omega,
            by unfold H4MemLayout.oodVals H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
            by unfold H4MemLayout.oodVals H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]; dsimp only; rw [mw_ne (by decide), hv1])
      hcl1 hcr1
      (by rw [hkept1 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.combRand H4MemLayout.gluedCoeff; omega,
            by unfold H4MemLayout.combRand H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
            by unfold H4MemLayout.combRand H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]; dsimp only; rw [mw_ne (by decide), hcomb]) hr1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by rw [hst2]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr2
  obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 2) (by omega) (by rw [hoodN]; exact hsi2) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 24) (by ps_at hsub, 25)
    (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  refine ⟨f5, _, by omega, by dsimp only at hstep1 hstep2 ⊢; omega, ?_,
    (by dsimp only; exact hcnt2), ?_, (by dsimp only; exact hgc1), ?_, (by dsimp only; exact hgy1),
    ?_, (by dsimp only; exact hgs1), (by dsimp only; exact hcl2), (by dsimp only; exact hcr2), ?_, hr5⟩
  · dsimp only
    rw [hkept2 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.raL0 H4MemLayout.gluedCoeff; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩,
      hkept1 _ ⟨by decide, by decide, by decide, by decide, by unfold H4MemLayout.raL0 H4MemLayout.gluedCoeff; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued; omega⟩]
    dsimp only; rw [mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · dsimp only; rw [hkept2 _ ⟨by unfold H4MemLayout.gluedCoeff H4MemLayout.subI0; omega,
      by unfold H4MemLayout.gluedCoeff H4MemLayout.gluedCnt; omega,
      by unfold H4MemLayout.gluedCoeff H4MemLayout.claim; omega,
      by unfold H4MemLayout.gluedCoeff H4MemLayout.crPow; omega, by omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩, hgc0]
  · dsimp only; rw [hkept2 _ ⟨by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.gluedCnt; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.claim; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega,
      by unfold H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega, by omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega⟩, hgy0]
  · dsimp only; rw [hkept2 _ ⟨by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.subI0; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.gluedCnt; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.claim; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued H4MemLayout.crPow; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega,
      by unfold H4MemLayout.gluedStart H4MemLayout.gluedY H4MemLayout.gluedCoeff H4MemLayout.maxGlued at *; omega, by omega⟩, hgs0]
  · intro a ha; dsimp only
    rw [hkept2 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2⟩,
      hkept1 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1⟩]
    dsimp only; rw [mw_ne ha.1]

/-! ## 7. Subroutine 6: `sub_foldBfly_spec` & `foldCosetLeaf` Bridge -/

theorem gl_inv_mul_eq_one_of_ne_zero {p : Goldilocks} (hp : p ≠ Goldilocks.zero) :
    p.inv.mul p = Goldilocks.one := by
  have hnz : p.toZMod ≠ 0 := by
    intro h0; exact hp (toZMod_injective (by rw [h0, gl_toZMod_zero]))
  apply toZMod_injective
  have hinv := gl_toZMod_inv p
  rw [gl_toZMod_mul, hinv, gl_toZMod_one]
  exact inv_mul_cancel₀ hnz

theorem ext5_embed_inv_mul2 (p : Goldilocks) (hp : p ≠ Goldilocks.zero) :
    ((GoldilocksExt5.embed p).mul (GoldilocksExt5.embed (Goldilocks.ofNat 2)))⁻¹ =
      invTwoExt5.mul (GoldilocksExt5.embed p.inv) := by
  symm
  apply ext5_mul_inv_eq_one_unique
  rw [ext5_embed_mul, invTwoExt5, ext5_embed_mul, ext5_embed_mul]
  have h2 : invTwoBase.mul (Goldilocks.ofNat 2) = Goldilocks.one := by
    apply toZMod_injective; unfold invTwoBase
    rw [gl_toZMod_mul, gl_toZMod_inv, toZMod_ofNat, gl_toZMod_one]
    exact inv_mul_cancel₀ (by decide)
  have h1 : (invTwoBase.mul p.inv).mul (p.mul (Goldilocks.ofNat 2)) = Goldilocks.one := by
    apply toZMod_injective
    have h2z := congrArg Goldilocks.toZMod h2
    have hpz := congrArg Goldilocks.toZMod (gl_inv_mul_eq_one_of_ne_zero hp)
    simp only [gl_toZMod_mul, gl_toZMod_one] at h2z hpz ⊢
    calc invTwoBase.toZMod * p.inv.toZMod * (p.toZMod * (Goldilocks.ofNat 2).toZMod)
        = (invTwoBase.toZMod * (Goldilocks.ofNat 2).toZMod) * (p.inv.toZMod * p.toZMod) := by ring
      _ = 1 * 1 := by rw [h2z, hpz]
      _ = 1 := by ring
  rw [h1]; rfl

/-- `sub_fold_bfly`: computes one odd-characteristic butterfly step
`foldPair α ((v0 + v1)/2) ((v0 - v1)/(2 * x * tw))` from `(src, src+1)` into `dst`,
proving `x * tw ≠ 0` automatically via `opMrkInv`! -/
theorem sub_foldBfly_spec {pcs : SubPc} {fuel retSt src dst twAddr : Nat}
    {v0 v1 α : GoldilocksExt5} {x tw : Goldilocks} {s : FsmState}
    (hsub : PhaseSlice table pcs.foldBfly (emitSubFoldBfly pcs))
    (hst : s.st = pcs.foldBfly)
    (hinv2 : s.mem H4MemLayout.constInv2 = invTwoExt5)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat dst)
    (harg2 : (s.mem H4MemLayout.arg2).c0 = Goldilocks.ofNat twAddr)
    (hx : s.mem H4MemLayout.xCur = GoldilocksExt5.embed x)
    (hy : s.y = α)
    (htw : s.mem twAddr = GoldilocksExt5.embed (tw.add tw))
    (hv0 : s.mem src = v0) (hv1 : s.mem (src + 1) = v1)
    (hsrc_lt : src + 2 < Goldilocks.order) (hdst_lt : dst < Goldilocks.order)
    (htw_lt : twAddr < Goldilocks.order)
    (hdisj : src ≠ H4MemLayout.t2 ∧ src ≠ H4MemLayout.t3 ∧ src ≠ H4MemLayout.t4 ∧ src ≠ H4MemLayout.t5 ∧
      src + 1 ≠ H4MemLayout.t2 ∧ src + 1 ≠ H4MemLayout.t3 ∧ src + 1 ≠ H4MemLayout.t4 ∧ src + 1 ≠ H4MemLayout.t5 ∧
      dst ≠ H4MemLayout.raL0)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    x.mul tw ≠ Goldilocks.zero ∧
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      s'.y = α ∧
      s'.mem dst = foldPair α ((v0.add v1).mul invTwoExt5)
        (((v0.sub v1).mul invTwoExt5).mul (GoldilocksExt5.embed (x.mul tw).inv)) ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ dst) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have htw_n : (s.mem H4MemLayout.arg2).c0.toNat = twAddr := by rw [harg2, gl_toNat_ofNat_lt htw_lt]
  have hsrc_n : (s.mem H4MemLayout.arg0).c0.toNat = src := by rw [harg0, gl_toNat_ofNat_lt (by omega)]
  have hdst_n : (s.mem H4MemLayout.arg1).c0.toNat = dst := by rw [harg1, gl_toNat_ofNat_lt hdst_lt]
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_loadE_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_mulMem_idx (by ps_at hsub, 2) (by rw [htw_n]; omega) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeE_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, hne0, invV, f5, _, hinvEq, hf5, hr5⟩ := elim_inv_abs (by ps_at hsub, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hne0 hinvEq hr5
  rw [mw_eq, htw_n, Nat.zero_add, hx, htw] at hne0 hinvEq
  have h2xtw : (GoldilocksExt5.embed x).mul (GoldilocksExt5.embed (tw.add tw)) =
      (GoldilocksExt5.embed (x.mul tw)).mul (GoldilocksExt5.embed (Goldilocks.ofNat 2)) := by
    rw [ext5_embed_mul, ext5_embed_mul]; apply congrArg GoldilocksExt5.embed
    apply toZMod_injective; simp only [gl_toZMod_mul, gl_toZMod_add, toZMod_ofNat]; push_cast; ring
  have hxt_ne0 : x.mul tw ≠ Goldilocks.zero := by
    intro h0; apply hne0; rw [h2xtw, h0, show GoldilocksExt5.embed Goldilocks.zero = GoldilocksExt5.zero from rfl]
    apply toModel_injective; simp only [ext5_toModel_mul, ext5_toModel_zero]; ring
  rw [h2xtw, ext5_embed_inv_mul2 _ hxt_ne0] at hinvEq
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  have hsrc_7 : ∀ v, (memWrite (memWrite s.mem H4MemLayout.t2 v) H4MemLayout.t3 invV H4MemLayout.arg0).c0.toNat = src := fun _ => by
    rw [mw_ne (by decide), mw_ne (by decide)]; exact hsrc_n
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_idx (by ps_at hsub, 7) (by rw [hsrc_7]; omega) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_addMem_idx (by ps_at hsub, 8) (by rw [hsrc_7]; omega) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_mulMem_abs (by ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_loadE_idx (by ps_at hsub, 11) (by rw [hsrc_7]; omega) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_subMem_idx (by ps_at hsub, 12) (by rw [hsrc_7]; omega) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_mulMem_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨f16, hf16, hr16⟩ := elim_setA0 (by ps_at hsub, 15) hr15
  dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr16
  dsimp only at hr17
  obtain ⟨_, f18, hf18, hr18⟩ := elim_foldPair (by ps_at hsub, 17)
    (by dsimp only; unfold H4MemLayout.t5 Goldilocks.order; decide) hr17
  dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_loadA0_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr18
  dsimp only at hr19
  have hdst_19 : ∀ v1 v2 v3, (memWrite (memWrite (memWrite (memWrite s.mem H4MemLayout.t2 v1) H4MemLayout.t3 invV)
      H4MemLayout.t4 v2) H4MemLayout.t5 v3 H4MemLayout.arg1).c0.toNat = dst := fun _ _ _ => by
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]; exact hdst_n
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_idx (by ps_at hsub, 19) (by rw [hdst_19]; omega) hr19
  dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_ret (by ps_at hsub, 20) (by ps_at hsub, 21)
    (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  simp only [hsrc_7, hdst_19, Nat.zero_add, Nat.add_comm 1 src] at hr21
  refine ⟨hxt_ne0, f21, _, by omega, by dsimp only; omega, ?_, (by dsimp only; exact hy), ?_, ?_, hr21⟩
  · dsimp only
    rw [mw_ne (Ne.symm hdisj.2.2.2.2.2.2.2.2), mw_ne (by decide), mw_ne (by decide),
      mw_ne (by decide), mw_ne (by decide), hra, gl_toNat_ofNat_lt hret]
  · dsimp only
    have ht50 : H4MemLayout.t5 + (Goldilocks.ofNat 0).toNat = H4MemLayout.t5 := rfl
    simp only [ht50, mw_eq, mw_ne hdisj.1, mw_ne hdisj.2.1, mw_ne hdisj.2.2.1,
      mw_ne hdisj.2.2.2.2.1, mw_ne hdisj.2.2.2.2.2.1, mw_ne hdisj.2.2.2.2.2.2.1,
      mw_ne (by decide : H4MemLayout.t4 ≠ H4MemLayout.t5),
      mw_ne (by decide : H4MemLayout.t3 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.constInv2 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.constInv2 ≠ H4MemLayout.t2),
      hv0, hv1, hinv2, hinvEq, hy]
    apply congrArg (foldPair α ((v0.add v1).mul invTwoExt5))
    apply toModel_injective; simp only [ext5_toModel_sub, ext5_toModel_mul]; ring
  · intro a ha; dsimp only
    rw [mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.1, mw_ne ha.1]

private theorem ext5_foldPair_eq_linComb (α f0 f1 : GoldilocksExt5) :
    ((GoldilocksExt5.one.sub α).mul f0).add (α.mul f1) = foldPair α f0 f1 := by
  unfold foldPair; rfl

private theorem cosetFoldStep_stage1 (vals : Array GoldilocksExt5) (p00 p00' p01 p01' p02 p02' p03 p03' : Goldilocks)
    (α0 : GoldilocksExt5) (hsz : vals.size = 8)
    (h0 : p00 ≠ Goldilocks.zero) (h1 : p01 ≠ Goldilocks.zero)
    (h2 : p02 ≠ Goldilocks.zero) (h3 : p03 ≠ Goldilocks.zero) :
    cosetFoldStep vals #[p00, p00', p01, p01', p02, p02', p03, p03'] α0 =
      some (#[foldPair α0 ((vals[0]!.add vals[1]!).mul invTwoExt5)
                (((vals[0]!.sub vals[1]!).mul invTwoExt5).mul (GoldilocksExt5.embed p00.inv)),
              foldPair α0 ((vals[2]!.add vals[3]!).mul invTwoExt5)
                (((vals[2]!.sub vals[3]!).mul invTwoExt5).mul (GoldilocksExt5.embed p01.inv)),
              foldPair α0 ((vals[4]!.add vals[5]!).mul invTwoExt5)
                (((vals[4]!.sub vals[5]!).mul invTwoExt5).mul (GoldilocksExt5.embed p02.inv)),
              foldPair α0 ((vals[6]!.add vals[7]!).mul invTwoExt5)
                (((vals[6]!.sub vals[7]!).mul invTwoExt5).mul (GoldilocksExt5.embed p03.inv))],
            #[p00.mul p00, p01.mul p01, p02.mul p02, p03.mul p03]) := by
  unfold cosetFoldStep; dsimp only
  have hszP : (#[p00, p00', p01, p01', p02, p02', p03, p03'] : Array Goldilocks).size = 8 := rfl
  simp only [hsz, hszP, show (8 : Nat) / 2 = 4 from rfl, show ((8 : Nat) == 0) = false from rfl,
    show (8 % 2 != 0) = false from rfl, show ((8 : Nat) != 8) = false from rfl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg4 : List.range' [0:4].start [0:4].size [0:4].step = [0, 1, 2, 3] := by
    simp [Std.Legacy.Range.size, List.range'_succ]
  rw [hrg4]
  simp only [List.forIn_cons, List.forIn_nil, show (2 : Nat) * 0 = 0 from rfl, show (2 : Nat) * 1 = 2 from rfl,
    show (2 : Nat) * 2 = 4 from rfl, show (2 : Nat) * 3 = 6 from rfl,
    show (#[p00, p00', p01, p01', p02, p02', p03, p03'] : Array Goldilocks)[0]! = p00 from rfl,
    show (#[p00, p00', p01, p01', p02, p02', p03, p03'] : Array Goldilocks)[2]! = p01 from rfl,
    show (#[p00, p00', p01, p01', p02, p02', p03, p03'] : Array Goldilocks)[4]! = p02 from rfl,
    show (#[p00, p00', p01, p01', p02, p02', p03, p03'] : Array Goldilocks)[6]! = p03 from rfl,
    beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    Bool.false_eq_true, ↓reduceIte, ext5_foldPair_eq_linComb, pure, bind]
  rfl

private theorem cosetFoldStep_stage2 (s0 s1 s2 s3 α1 : GoldilocksExt5) (q0 q1 q2 q3 : Goldilocks)
    (h0 : q0 ≠ Goldilocks.zero) (h2 : q2 ≠ Goldilocks.zero) :
    cosetFoldStep #[s0, s1, s2, s3] #[q0, q1, q2, q3] α1 =
      some (#[foldPair α1 ((s0.add s1).mul invTwoExt5)
                (((s0.sub s1).mul invTwoExt5).mul (GoldilocksExt5.embed q0.inv)),
              foldPair α1 ((s2.add s3).mul invTwoExt5)
                (((s2.sub s3).mul invTwoExt5).mul (GoldilocksExt5.embed q2.inv))],
            #[q0.mul q0, q2.mul q2]) := by
  unfold cosetFoldStep; dsimp only
  have hsz4V : (#[s0, s1, s2, s3] : Array GoldilocksExt5).size = 4 := rfl
  have hsz4P : (#[q0, q1, q2, q3] : Array Goldilocks).size = 4 := rfl
  simp only [hsz4V, hsz4P, show (4 : Nat) / 2 = 2 from rfl, show ((4 : Nat) == 0) = false from rfl,
    show (4 % 2 != 0) = false from rfl, show ((4 : Nat) != 4) = false from rfl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg2 : List.range' [0:2].start [0:2].size [0:2].step = [0, 1] := by
    simp [Std.Legacy.Range.size, List.range'_succ]
  rw [hrg2]
  simp only [List.forIn_cons, List.forIn_nil, show (2 : Nat) * 0 = 0 from rfl, show (2 : Nat) * 1 = 2 from rfl,
    show (#[q0, q1, q2, q3] : Array Goldilocks)[0]! = q0 from rfl,
    show (#[q0, q1, q2, q3] : Array Goldilocks)[2]! = q2 from rfl,
    show (#[s0, s1, s2, s3] : Array GoldilocksExt5)[0]! = s0 from rfl,
    show (#[s0, s1, s2, s3] : Array GoldilocksExt5)[1]! = s1 from rfl,
    show (#[s0, s1, s2, s3] : Array GoldilocksExt5)[2]! = s2 from rfl,
    show (#[s0, s1, s2, s3] : Array GoldilocksExt5)[3]! = s3 from rfl,
    beq_false_of_ne h0, beq_false_of_ne h2,
    Bool.false_eq_true, ↓reduceIte, ext5_foldPair_eq_linComb, pure, bind]
  rfl

private theorem cosetFoldStep_stage3 (t0 t1 α2 : GoldilocksExt5) (r0 r1 : Goldilocks)
    (h0 : r0 ≠ Goldilocks.zero) :
    cosetFoldStep #[t0, t1] #[r0, r1] α2 =
      some (#[foldPair α2 ((t0.add t1).mul invTwoExt5)
                (((t0.sub t1).mul invTwoExt5).mul (GoldilocksExt5.embed r0.inv))],
            #[r0.mul r0]) := by
  unfold cosetFoldStep; dsimp only
  have hsz2V : (#[t0, t1] : Array GoldilocksExt5).size = 2 := rfl
  have hsz2P : (#[r0, r1] : Array Goldilocks).size = 2 := rfl
  simp only [hsz2V, hsz2P, show (2 : Nat) / 2 = 1 from rfl, show ((2 : Nat) == 0) = false from rfl,
    show (2 % 2 != 0) = false from rfl, show ((2 : Nat) != 2) = false from rfl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg1 : List.range' [0:1].start [0:1].size [0:1].step = [0] := by
    simp [Std.Legacy.Range.size, List.range'_succ]
  rw [hrg1]
  simp only [List.forIn_cons, List.forIn_nil, show (2 : Nat) * 0 = 0 from rfl,
    show (#[r0, r1] : Array Goldilocks)[0]! = r0 from rfl,
    show (#[t0, t1] : Array GoldilocksExt5)[0]! = t0 from rfl,
    show (#[t0, t1] : Array GoldilocksExt5)[1]! = t1 from rfl,
    beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, ext5_foldPair_eq_linComb, pure, bind]
  rfl

private theorem foldCosetLeaf_3_of_steps
    {vals : Array GoldilocksExt5} {xLeaf x8 : Goldilocks} {α0 α1 α2 s3_0 : GoldilocksExt5}
    {v1 v2 : Array GoldilocksExt5} {p1 p2 : Array Goldilocks}
    (hsz : vals.size = 8)
    (h1 : cosetFoldStep vals (cosetLeafPoints xLeaf 3) α0 = some (v1, p1))
    (h2 : cosetFoldStep v1 p1 α1 = some (v2, p2))
    (h3 : cosetFoldStep v2 p2 α2 = some (#[s3_0], #[x8])) :
    foldCosetLeaf vals xLeaf #[α0, α1, α2] = some (s3_0, x8) := by
  unfold foldCosetLeaf; dsimp only
  have hsz8 : (vals.size != 2 ^ (#[α0, α1, α2] : Array GoldilocksExt5).size) = false := by simp [hsz]
  simp only [hsz8, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList, show (#[α0, α1, α2] : Array GoldilocksExt5).toList = [α0, α1, α2] from rfl]
  simp only [List.forIn_cons, List.forIn_nil,
    show (#[α0, α1, α2] : Array GoldilocksExt5).size = 3 from rfl,
    h1, h2, h3, pure, bind, Option.bind_some,
    show (#[s3_0] : Array GoldilocksExt5).size = 1 from rfl,
    show (#[x8] : Array Goldilocks).size = 1 from rfl,
    show (#[s3_0] : Array GoldilocksExt5)[0]! = s3_0 from rfl,
    show (#[x8] : Array Goldilocks)[0]! = x8 from rfl]
  rfl

/-- Exact `k = 3` 3-stage butterfly folding equivalence to `Cryptix.CertiWHIR.foldCosetLeaf`:
verifies that `twid2xEntry 3 (0..6)` matches `2 * cosetLeafPoints xLeaf 3` across all 3 stages! -/
theorem foldCosetLeaf_k3_eq (vals : Array GoldilocksExt5) (xLeaf : Goldilocks)
    (α0 α1 α2 : GoldilocksExt5) (hsz : vals.size = 8)
    (h0 : xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 0) ≠ Goldilocks.zero)
    (h1 : xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 2) ≠ Goldilocks.zero)
    (h2 : xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 1) ≠ Goldilocks.zero)
    (h3 : xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 3) ≠ Goldilocks.zero) :
    let bfly (α a b : GoldilocksExt5) (p : Goldilocks) : GoldilocksExt5 :=
      foldPair α ((a.add b).mul invTwoExt5) (((a.sub b).mul invTwoExt5).mul (GoldilocksExt5.embed p.inv))
    let p00 := xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 0)
    let p01 := xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 2)
    let p02 := xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 1)
    let p03 := xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 3)
    let s1_0 := bfly α0 vals[0]! vals[1]! p00
    let s1_1 := bfly α0 vals[2]! vals[3]! p01
    let s1_2 := bfly α0 vals[4]! vals[5]! p02
    let s1_3 := bfly α0 vals[6]! vals[7]! p03
    let x2 := xLeaf.mul xLeaf
    let p10 := x2.mul (powBase (Goldilocks.twoAdicGenerator 2) 0)
    let p11 := x2.mul (powBase (Goldilocks.twoAdicGenerator 2) 1)
    let s2_0 := bfly α1 s1_0 s1_1 p10
    let s2_1 := bfly α1 s1_2 s1_3 p11
    let x4 := x2.mul x2
    let s3_0 := bfly α2 s2_0 s2_1 x4
    let x8 := x4.mul x4
    foldCosetLeaf vals xLeaf #[α0, α1, α2] = some (s3_0, x8) := by
  intro bfly p00 p01 p02 p03 s1_0 s1_1 s1_2 s1_3 x2 p10 p11 s2_0 s2_1 x4 s3_0 x8
  have hsq0 : p00.mul p00 = p10 := by
    dsimp only [p00, p10, x2]; apply toZMod_injective
    rw [powBase_zero, powBase_zero]; simp only [gl_toZMod_mul, gl_toZMod_one]; ring
  have hsq2 : p02.mul p02 = p11 := by
    dsimp only [p02, p11, x2]; apply toZMod_injective
    have hw2 : (Goldilocks.twoAdicGenerator 2).val = 0x0001000000000000 := rfl
    have hw3 : (Goldilocks.twoAdicGenerator 3).val = 0xfffffffeff000001 := rfl
    have hmod : (0xfffffffeff000001 * 0xfffffffeff000001 : Nat) ≡ 0x0001000000000000 [MOD Goldilocks.order] := by
      unfold Nat.ModEq Goldilocks.order; decide
    have hz : (powBase (Goldilocks.twoAdicGenerator 3) 1).toZMod *
        (powBase (Goldilocks.twoAdicGenerator 3) 1).toZMod =
        (powBase (Goldilocks.twoAdicGenerator 2) 1).toZMod := by
      rw [toZMod_powBase, toZMod_powBase, pow_one, pow_one]
      simp only [Goldilocks.toZMod, hw2, hw3]
      change ((0xfffffffeff000001 : Nat) : ZMod Goldilocks.order) *
          ((0xfffffffeff000001 : Nat) : ZMod Goldilocks.order) =
          ((0x0001000000000000 : Nat) : ZMod Goldilocks.order)
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simp only [gl_toZMod_mul]
    calc xLeaf.toZMod * (powBase (Goldilocks.twoAdicGenerator 3) 1).toZMod *
          (xLeaf.toZMod * (powBase (Goldilocks.twoAdicGenerator 3) 1).toZMod)
        = (xLeaf.toZMod * xLeaf.toZMod) * ((powBase (Goldilocks.twoAdicGenerator 3) 1).toZMod *
            (powBase (Goldilocks.twoAdicGenerator 3) 1).toZMod) := by ring
      _ = (xLeaf.toZMod * xLeaf.toZMod) * (powBase (Goldilocks.twoAdicGenerator 2) 1).toZMod := by rw [hz]
  have hsq10 : p10.mul p10 = x4 := by
    dsimp only [p10, x4]; apply toZMod_injective
    rw [powBase_zero]; simp only [gl_toZMod_mul, gl_toZMod_one]; ring
  have hp10_ne0 : p10 ≠ Goldilocks.zero := by
    rw [← hsq0]; intro h; apply h0; apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod h; rw [gl_toZMod_mul, gl_toZMod_zero] at hz
    rw [gl_toZMod_zero]; exact mul_self_eq_zero.mp hz
  have hp11_ne0 : p11 ≠ Goldilocks.zero := by
    rw [← hsq2]; intro h; apply h2; apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod h; rw [gl_toZMod_mul, gl_toZMod_zero] at hz
    rw [gl_toZMod_zero]; exact mul_self_eq_zero.mp hz
  have hx4_ne0 : x4 ≠ Goldilocks.zero := by
    rw [← hsq10]; intro h; apply hp10_ne0; apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod h; rw [gl_toZMod_mul, gl_toZMod_zero] at hz
    rw [gl_toZMod_zero]; exact mul_self_eq_zero.mp hz
  have hpts0 : cosetLeafPoints xLeaf 3 =
      #[p00, xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 4),
        p01, xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 6),
        p02, xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 5),
        p03, xLeaf.mul (powBase (Goldilocks.twoAdicGenerator 3) 7)] := by
    unfold cosetLeafPoints; dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrg8 : List.range' [0:2 ^ 3].start [0:2 ^ 3].size [0:2 ^ 3].step = [0, 1, 2, 3, 4, 5, 6, 7] := by
      simp [Std.Legacy.Range.size, List.range'_succ]
    rw [hrg8]
    simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, List.foldl_cons, List.foldl_nil]
    rfl
  have hstep1 : cosetFoldStep vals (cosetLeafPoints xLeaf 3) α0 =
      some (#[s1_0, s1_1, s1_2, s1_3], #[p10, p01.mul p01, p11, p03.mul p03]) := by
    rw [hpts0, cosetFoldStep_stage1 vals _ _ _ _ _ _ _ _ α0 hsz h0 h1 h2 h3, hsq0, hsq2]
  have hstep2 : cosetFoldStep #[s1_0, s1_1, s1_2, s1_3] #[p10, p01.mul p01, p11, p03.mul p03] α1 =
      some (#[s2_0, s2_1], #[x4, p11.mul p11]) := by
    rw [cosetFoldStep_stage2 s1_0 s1_1 s1_2 s1_3 α1 p10 _ p11 _ hp10_ne0 hp11_ne0, hsq10]
  have hstep3 : cosetFoldStep #[s2_0, s2_1] #[x4, p11.mul p11] α2 = some (#[s3_0], #[x8]) :=
    cosetFoldStep_stage3 s2_0 s2_1 α2 x4 _ hx4_ne0
  exact foldCosetLeaf_3_of_steps hsz hstep1 hstep2 hstep3

theorem twid2xEntry_3_vals :
    let w3 := Goldilocks.twoAdicGenerator 3
    let w2 := Goldilocks.twoAdicGenerator 2
    twid2xEntry 3 0 = (powBase w3 0).add (powBase w3 0) ∧
    twid2xEntry 3 1 = (powBase w3 2).add (powBase w3 2) ∧
    twid2xEntry 3 2 = (powBase w3 1).add (powBase w3 1) ∧
    twid2xEntry 3 3 = (powBase w3 3).add (powBase w3 3) ∧
    twid2xEntry 3 4 = (powBase w2 0).add (powBase w2 0) ∧
    twid2xEntry 3 5 = (powBase w2 1).add (powBase w2 1) ∧
    twid2xEntry 3 6 = Goldilocks.one.add Goldilocks.one := by
  have hlt4 : ∀ pos, pos < 4 →
      twid2xEntry 3 pos = (powBase (Goldilocks.twoAdicGenerator 3) (bitRev pos 2)).add
        (powBase (Goldilocks.twoAdicGenerator 3) (bitRev pos 2)) := by
    intro pos hpos; unfold twid2xEntry; rw [twid2xEntry.go]
    simp only [show ¬((0 : Nat) ≥ 3) by decide, show 3 - 0 = 3 from rfl,
      show 2 ^ (3 - 1) = 4 from rfl, hpos, show (3 - 1 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
  have hge4 : ∀ pos, ¬(pos < 4) → pos - 4 < 2 →
      twid2xEntry 3 pos = (powBase (Goldilocks.twoAdicGenerator 2) (bitRev (pos - 4) 1)).add
        (powBase (Goldilocks.twoAdicGenerator 2) (bitRev (pos - 4) 1)) := by
    intro pos h1 h2; unfold twid2xEntry; rw [twid2xEntry.go]
    simp only [show ¬((0 : Nat) ≥ 3) by decide, show 3 - 0 = 3 from rfl,
      show 2 ^ (3 - 1) = 4 from rfl, h1, ↓reduceIte]
    rw [twid2xEntry.go]
    simp only [show ¬((0 + 1 : Nat) ≥ 3) by decide, show 3 - (0 + 1) = 2 from rfl,
      show 2 ^ (2 - 1) = 2 from rfl, h2, show (2 - 1 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
  have h6 : twid2xEntry 3 6 = Goldilocks.one.add Goldilocks.one := by
    unfold twid2xEntry; rw [twid2xEntry.go]
    simp only [show ¬((0 : Nat) ≥ 3) by decide, show ¬((6 : Nat) < 2 ^ (3 - 0 - 1)) by decide, ↓reduceIte]
    rw [twid2xEntry.go]
    simp only [show ¬((0 + 1 : Nat) ≥ 3) by decide,
      show ¬((6 - 2 ^ (3 - 0 - 1) : Nat) < 2 ^ (3 - (0 + 1) - 1)) by decide, ↓reduceIte]
    rw [twid2xEntry.go]
    simp only [show ¬((0 + 1 + 1 : Nat) ≥ 3) by decide,
      show (6 - 2 ^ (3 - 0 - 1) - 2 ^ (3 - (0 + 1) - 1) : Nat) < 2 ^ (3 - (0 + 1 + 1) - 1) by decide,
      show 3 - (0 + 1 + 1) = 1 from rfl, show (1 - 1 == 0) = true from rfl, ↓reduceIte, powBase_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h6⟩
  · rw [hlt4 0 (by decide)]; rfl
  · rw [hlt4 1 (by decide)]; rfl
  · rw [hlt4 2 (by decide)]; rfl
  · rw [hlt4 3 (by decide)]; rfl
  · rw [hge4 4 (by decide) (by decide)]; rfl
  · rw [hge4 5 (by decide) (by decide)]; rfl

end WhirSubSpecs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
