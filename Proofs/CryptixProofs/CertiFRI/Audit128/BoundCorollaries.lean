import CryptixProofs.CertiFRI.P3.TightBoundBits

/-!
# Axiom pins and statement locks for the security levels of the byte-level bounds
(`P3/TightBoundBits.lean`)

* Bits in the work for every adversary: `min 1 (tightBound …) ≤ T / 2 ^ λ` with `λ = 124`
  (up to `2 ^ 16` shards), `123.4` and `122.5` (up to `2 ^ 24` shards, by the ratio of `SQ` to
  the constant work), and `124.1` for the per-round error `(3/4)/2^128 + 1/2^150`.
* The linear regime of the tight bounds below `2 ^ 120.6` and `2 ^ 120.2`.
* The earlier bound `cBoundE` at `c · M₀` field-level queries: bits in `M₀` (`123.7`, `117.4`,
  `111.4`, `103.4`) and its linear regime (`119.8`, `106.9`, `94.9`, `78.9`).
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @P3.TightBound.mul_div_le_div_two_rpow : ∀ {X d lam : ℝ} (n p : ℕ),
  n ≠ 0 → 0 ≤ X → 0 ≤ d → lam * ↑n = ↑p → d ^ n * 2 ^ p ≤ 2 ^ (128 * n) → d * X / 2 ^ 128 ≤ X / 2 ^ lam
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.mul_div_le_div_two_rpow

/--
info: 'Cryptix.CertiFRI.P3.TightBound.mul_div_le_div_two_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.mul_div_le_div_two_rpow

/--
info: @P3.TightBound.two_rpow_le_mul : ∀ {k e : ℝ} (n p m : ℕ),
  n ≠ 0 → 0 ≤ e → k * ↑n = ↑p → 2 ^ p ≤ e ^ n * 2 ^ (m * n) → 2 ^ k ≤ e * 2 ^ m
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.two_rpow_le_mul

/--
info: 'Cryptix.CertiFRI.P3.TightBound.two_rpow_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.two_rpow_le_mul

/--
info: @P3.TightBound.bitsCore_le : ∀ {ε a ρ B X X0 m0 m sq nt K : ℝ},
  0 ≤ ε →
    0 ≤ a →
      0 ≤ ρ →
        0 ≤ X0 →
          X0 ≤ X →
            X0 ≤ B →
              0 ≤ m0 →
                m0 ≤ X →
                  0 ≤ m →
                    m ≤ a * X + K →
                      0 ≤ sq →
                        0 ≤ nt →
                          0 ≤ K →
                            K + sq + nt ≤ ρ * X0 →
                              2 ^ 257 *
                                  ((5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
                                      (m0 * (m0 - 1) + m0) / 2 ^ 256 +
                                    m * (m + 1) / 2 ^ 257) ≤
                                2 ^ 257 * ε * (5 * X + sq) + (4 * a ^ 2 + 2) * X ^ 2 +
                                  (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) * X
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.bitsCore_le

/--
info: 'Cryptix.CertiFRI.P3.TightBound.bitsCore_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.bitsCore_le

/--
info: @P3.TightBound.bitsCore_min : ∀ {ε a ρ B X X0 m0 m sq nt K d r G : ℝ},
  0 ≤ ε →
    0 ≤ a →
      0 ≤ ρ →
        0 ≤ X0 →
          X0 ≤ X →
            X0 ≤ B →
              0 ≤ m0 →
                m0 ≤ X →
                  0 ≤ m →
                    m ≤ a * X + K →
                      0 ≤ sq →
                        0 ≤ nt →
                          0 ≤ K →
                            K + sq + nt ≤ ρ * X0 →
                              0 < d →
                                0 < G →
                                  0 ≤ r →
                                    sq ≤ r * X0 →
                                      2 ^ 257 * ε * (5 + r) + (4 * a ^ 2 + 2) * G +
                                            (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤
                                          2 ^ 129 * d →
                                        2 ^ 257 * ε * (5 + r * B / G) + (4 * a ^ 2 + 2) * (2 ^ 128 / d) +
                                              (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤
                                            2 ^ 129 * d →
                                          min 1
                                              ((5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 +
                                                  (m0 * (m0 - 1) + m0) / 2 ^ 256 +
                                                m * (m + 1) / 2 ^ 257) ≤
                                            d * X / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.bitsCore_min

/--
info: 'Cryptix.CertiFRI.P3.TightBound.bitsCore_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.bitsCore_min

/--
info: @P3.TightBound.bitsCore_six : ∀ {ε a ρ B X X0 m0 m sq nt K Xk : ℝ},
  0 ≤ ε →
    0 ≤ a →
      0 ≤ ρ →
        0 ≤ X0 →
          X0 ≤ X →
            X0 ≤ B →
              0 ≤ m0 →
                m0 ≤ X →
                  0 ≤ m →
                    m ≤ a * X + K →
                      0 ≤ sq →
                        0 ≤ nt →
                          0 ≤ K →
                            K + sq + nt ≤ ρ * X0 →
                              X ≤ Xk →
                                (4 * a ^ 2 + 2) * Xk + (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 257 * ε →
                                  (5 * m0 + sq) * ε + 3 * (m + sq + nt) ^ 2 / 2 ^ 257 + (m0 * (m0 - 1) + m0) / 2 ^ 256 +
                                      m * (m + 1) / 2 ^ 257 ≤
                                    ε * (6 * X + sq)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.bitsCore_six

/--
info: 'Cryptix.CertiFRI.P3.TightBound.bitsCore_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.bitsCore_six

/--
info: P3.TightBound.tightBound_eq_tightBoundE : ∀ (S NT N SQ Q W : ℕ),
  P3.TightBound.tightBound S NT N SQ Q W = P3.TightBound.tightBoundE (1 / 2 ^ 128) S NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBound_eq_tightBoundE

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_eq_tightBoundE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_eq_tightBoundE

/--
info: @P3.TightBound.min_tightBoundE_le_of : ∀ {ε d r ρ B G : ℝ} (S NT N SQ Q W : ℕ),
  0 ≤ ε →
    0 < d →
      0 ≤ r →
        0 < G →
          ↑S + 2 + r ≤ ρ →
            ↑(NT + (NT + N)) ≤ B →
              ↑SQ ≤ r * ↑(NT + (NT + N)) →
                2 ^ 257 * ε * (5 + r) + (4 * 9 ^ 2 + 2) * G + (8 * 9 * ρ * B + 9 + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d →
                  2 ^ 257 * ε * (5 + r * B / G) + (4 * 9 ^ 2 + 2) * (2 ^ 128 / d) +
                        (8 * 9 * ρ * B + 9 + 4 * ρ ^ 2 * B + ρ) ≤
                      2 ^ 129 * d →
                    min 1 (P3.TightBound.tightBoundE ε S NT N SQ Q W) ≤ d * ↑(NT + Q + (NT + N) + W) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.min_tightBoundE_le_of

/--
info: 'Cryptix.CertiFRI.P3.TightBound.min_tightBoundE_le_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.min_tightBoundE_le_of

/--
info: @P3.TightBound.tightBoundE_le_six_of : ∀ {ε r ρ B Xk : ℝ} (S NT N SQ Q W : ℕ),
  0 ≤ ε →
    0 ≤ r →
      ↑S + 2 + r ≤ ρ →
        ↑(NT + (NT + N)) ≤ B →
          ↑SQ ≤ r * ↑(NT + (NT + N)) →
            ↑(NT + Q + (NT + N) + W) ≤ Xk →
              (4 * 9 ^ 2 + 2) * Xk + (8 * 9 * ρ * B + 9 + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 257 * ε →
                P3.TightBound.tightBoundE ε S NT N SQ Q W ≤ ε * (6 * ↑(NT + Q + (NT + N) + W) + ↑SQ)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_six_of

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_six_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_six_of

/--
info: P3.TightBound.tightBound_bits_124 : ∀ (S NT N SQ Q W : ℕ),
  S ≤ 2 ^ 16 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 2 * (NT + (NT + N)) → min 1 (P3.TightBound.tightBound S NT N SQ Q W) ≤ ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBound_bits_124

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_bits_124

/--
info: P3.TightBound.tightBound_bits_123_4 : ∀ (S NT N SQ Q W : ℕ),
  S ≤ 2 ^ 24 →
    NT + (NT + N) ≤ 2 ^ 48 →
      4 * SQ ≤ 75 * (NT + (NT + N)) →
        min 1 (P3.TightBound.tightBound S NT N SQ Q W) ≤ ↑(NT + Q + (NT + N) + W) / 2 ^ 123.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBound_bits_123_4

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_bits_123_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_bits_123_4

/--
info: P3.TightBound.tightBound_bits_122_5 : ∀ (S NT N SQ Q W : ℕ),
  S ≤ 2 ^ 24 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) → min 1 (P3.TightBound.tightBound S NT N SQ Q W) ≤ ↑(NT + Q + (NT + N) + W) / 2 ^ 122.5
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBound_bits_122_5

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_bits_122_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_bits_122_5

/--
info: P3.TightBound.tightBoundE_bits_124_1 : ∀ (S NT N SQ Q W : ℕ),
  S ≤ 2 ^ 16 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 2 * (NT + (NT + N)) →
        min 1 (P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) S NT N SQ Q W) ≤
          ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBoundE_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_bits_124_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_bits_124_1

/--
info: P3.TightBound.tightBound_le_six_of_le_120_6 : ∀ (S NT N SQ Q W : ℕ),
  S ≤ 2 ^ 24 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) →
        ↑(NT + Q + (NT + N) + W) ≤ 2 ^ 120.6 →
          P3.TightBound.tightBound S NT N SQ Q W ≤ (6 * ↑(NT + Q + (NT + N) + W) + ↑SQ) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBound_le_six_of_le_120_6

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_le_six_of_le_120_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_le_six_of_le_120_6

/--
info: P3.TightBound.tightBoundE_le_six_of_le_120_2 : ∀ (S NT N SQ Q W : ℕ),
  S ≤ 2 ^ 24 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) →
        ↑(NT + Q + (NT + N) + W) ≤ 2 ^ 120.2 →
          P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) S NT N SQ Q W ≤
            (6 * ↑(NT + Q + (NT + N) + W) + ↑SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_six_of_le_120_2

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_six_of_le_120_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_six_of_le_120_2

/--
info: P3.TightBound.cBoundE : ℝ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBoundE

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBoundE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBoundE

/--
info: P3.TightBound.cBound_eq : ∀ (S NT N SQ Q : ℕ),
  P3.TightBound.cBoundE (1 / 2 ^ 128) S NT N SQ Q =
    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑((S + 11) * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑((S + 11) * (NT + Q + (NT + N))) * (↑((S + 11) * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_eq

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_eq

/--
info: P3.TightBound.tightBound_le_cBound : ∀ (S NT N SQ Q : ℕ),
  P3.TightBound.tightBound S NT N SQ Q (Q * (S + 1)) ≤ P3.TightBound.cBoundE (1 / 2 ^ 128) S NT N SQ Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.tightBound_le_cBound

/--
info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_le_cBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_le_cBound

/--
info: @P3.TightBound.min_cBoundE_le_of : ∀ {ε d r a ρ B G : ℝ} (S NT N SQ Q : ℕ),
  0 ≤ ε →
    0 < d →
      0 ≤ r →
        0 < G →
          ↑S + 11 ≤ a →
            r + 1 ≤ ρ →
              ↑(NT + (NT + N)) ≤ B →
                ↑SQ ≤ r * ↑(NT + (NT + N)) →
                  2 ^ 257 * ε * (5 + r) + (4 * a ^ 2 + 2) * G + (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 129 * d →
                    2 ^ 257 * ε * (5 + r * B / G) + (4 * a ^ 2 + 2) * (2 ^ 128 / d) +
                          (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤
                        2 ^ 129 * d →
                      min 1 (P3.TightBound.cBoundE ε S NT N SQ Q) ≤ d * ↑(NT + Q + (NT + N)) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.min_cBoundE_le_of

/--
info: 'Cryptix.CertiFRI.P3.TightBound.min_cBoundE_le_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.min_cBoundE_le_of

/--
info: @P3.TightBound.cBoundE_le_six_of : ∀ {ε r a ρ B Xk : ℝ} (S NT N SQ Q : ℕ),
  0 ≤ ε →
    0 ≤ r →
      ↑S + 11 ≤ a →
        r + 1 ≤ ρ →
          ↑(NT + (NT + N)) ≤ B →
            ↑SQ ≤ r * ↑(NT + (NT + N)) →
              ↑(NT + Q + (NT + N)) ≤ Xk →
                (4 * a ^ 2 + 2) * Xk + (8 * a * ρ * B + a + 4 * ρ ^ 2 * B + ρ) ≤ 2 ^ 257 * ε →
                  P3.TightBound.cBoundE ε S NT N SQ Q ≤ ε * (6 * ↑(NT + Q + (NT + N)) + ↑SQ)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBoundE_le_six_of

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBoundE_le_six_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBoundE_le_six_of

/--
info: @P3.TightBound.cBound_bits_123_7 : ∀ {ε : ℝ} (S NT N SQ Q : ℕ),
  0 ≤ ε →
    ε ≤ 1 / 2 ^ 128 →
      S ≤ 1 →
        NT + (NT + N) ≤ 2 ^ 48 →
          SQ ≤ 2 * (NT + (NT + N)) → min 1 (P3.TightBound.cBoundE ε S NT N SQ Q) ≤ ↑(NT + Q + (NT + N)) / 2 ^ 123.7
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_bits_123_7

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_bits_123_7

/--
info: @P3.TightBound.cBound_bits_117_4 : ∀ {ε : ℝ} (S NT N SQ Q : ℕ),
  0 ≤ ε →
    ε ≤ 1 / 2 ^ 128 →
      S ≤ 2 ^ 10 →
        NT + (NT + N) ≤ 2 ^ 48 →
          SQ ≤ 2 * (NT + (NT + N)) → min 1 (P3.TightBound.cBoundE ε S NT N SQ Q) ≤ ↑(NT + Q + (NT + N)) / 2 ^ 117.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_bits_117_4

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_bits_117_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_bits_117_4

/--
info: @P3.TightBound.cBound_bits_111_4 : ∀ {ε : ℝ} (S NT N SQ Q : ℕ),
  0 ≤ ε →
    ε ≤ 1 / 2 ^ 128 →
      S ≤ 2 ^ 16 →
        NT + (NT + N) ≤ 2 ^ 48 →
          SQ ≤ 2 * (NT + (NT + N)) → min 1 (P3.TightBound.cBoundE ε S NT N SQ Q) ≤ ↑(NT + Q + (NT + N)) / 2 ^ 111.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_bits_111_4

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_bits_111_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_bits_111_4

/--
info: @P3.TightBound.cBound_bits_103_4 : ∀ {ε : ℝ} (S NT N SQ Q : ℕ),
  0 ≤ ε →
    ε ≤ 1 / 2 ^ 128 →
      S ≤ 2 ^ 24 →
        NT + (NT + N) ≤ 2 ^ 48 →
          SQ ≤ 40 * (NT + (NT + N)) → min 1 (P3.TightBound.cBoundE ε S NT N SQ Q) ≤ ↑(NT + Q + (NT + N)) / 2 ^ 103.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_bits_103_4

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_bits_103_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_bits_103_4

/--
info: P3.TightBound.cBound_le_six_of_le_119_8 : ∀ (S NT N SQ Q : ℕ),
  S ≤ 1 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) →
        ↑(NT + Q + (NT + N)) ≤ 2 ^ 119.8 →
          P3.TightBound.cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * ↑(NT + Q + (NT + N)) + ↑SQ) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_119_8

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_119_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_119_8

/--
info: P3.TightBound.cBound_le_six_of_le_106_9 : ∀ (S NT N SQ Q : ℕ),
  S ≤ 2 ^ 10 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) →
        ↑(NT + Q + (NT + N)) ≤ 2 ^ 106.9 →
          P3.TightBound.cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * ↑(NT + Q + (NT + N)) + ↑SQ) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_106_9

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_106_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_106_9

/--
info: P3.TightBound.cBound_le_six_of_le_94_9 : ∀ (S NT N SQ Q : ℕ),
  S ≤ 2 ^ 16 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) →
        ↑(NT + Q + (NT + N)) ≤ 2 ^ 94.9 →
          P3.TightBound.cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * ↑(NT + Q + (NT + N)) + ↑SQ) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_94_9

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_94_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_94_9

/--
info: P3.TightBound.cBound_le_six_of_le_78_9 : ∀ (S NT N SQ Q : ℕ),
  S ≤ 2 ^ 24 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 40 * (NT + (NT + N)) →
        ↑(NT + Q + (NT + N)) ≤ 2 ^ 78.9 →
          P3.TightBound.cBoundE (1 / 2 ^ 128) S NT N SQ Q ≤ (6 * ↑(NT + Q + (NT + N)) + ↑SQ) / 2 ^ 128
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_78_9

/--
info: 'Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_78_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.cBound_le_six_of_le_78_9

end Cryptix.CertiFRI.Audit128
