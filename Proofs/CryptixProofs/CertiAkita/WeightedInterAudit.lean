import CryptixProofs.CertiAkita.WeightedInterFinal

/-!
# Audit of M22 intermediate and final pure reconstruction

These results start from free round entries. A separate proof must
supply the correct weighted seed and recorded transition keys.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Inter

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx :=
Cryptix.CertiAkita.BlindedHop.context #[] #[]
-/
#guard_msgs (whitespace := lax) in
#print ctx

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.stage : ℕ → Cryptix.CertiWHIR.WhirMCA.WhirRoundCert :=
fun k => ctx.rcAt k
-/
#guard_msgs (whitespace := lax) in
#print stage

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.candidates : ℕ →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiFRI.P3.Digest64 → Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) :=
fun k D root => Cryptix.CertiWHIR.Qrom.dbRoundJohnsonList D ctx.pAct k (stage k) root
-/
#guard_msgs (whitespace := lax) in
#print candidates

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.thirdWord : {m : ℕ} →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiWHIR.Qrom.InterSc3State m → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun {m} k D u => fold₃ k (word k D u.s2.s1.entry.root) u.s2.s1.α0.toModel u.s2.α1.toModel u.α2.toModel
-/
#guard_msgs (whitespace := lax) in
#print thirdWord

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₁ : {m : ℕ} →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3) →
        Cryptix.CertiAkita.BlindedHop.Weighted.EF →
          Cryptix.CertiAkita.BlindedHop.Weighted.EF → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {m} k D e a b α =>
  line k 1 (Cryptix.CertiWHIR.Qrom.cosetDom1 (logSize k) (leaves k))
      (Cryptix.CertiWHIR.Qrom.cosetRep1 (logSize k) (leaves k)) (word k D e.root) α ∨
    Cryptix.CertiWHIR.Qrom.scStepBad (candidates k D e.root) (Cryptix.CertiWHIR.Exec.Refines.polyTable (m + 3)) e.wt
      e.claim (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b) α
-/
#guard_msgs (whitespace := lax) in
#print test₁

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₂ : {m : ℕ} →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiWHIR.Qrom.InterSc1State m →
        Cryptix.CertiAkita.BlindedHop.Weighted.EF →
          Cryptix.CertiAkita.BlindedHop.Weighted.EF → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {m} k D s a b α =>
  have x := s.α0.toModel;
  line k 2 (Cryptix.CertiWHIR.Qrom.cosetDom2 (logSize k) (leaves k))
      (Cryptix.CertiWHIR.Qrom.cosetRep2 (logSize k) (leaves k)) (fold₁ k (word k D s.entry.root) x) α ∨
    Cryptix.CertiWHIR.Qrom.scStepBad (candidates k D s.entry.root)
      (fun P => Cryptix.CertiWHIR.Multilinear.foldFirst x (Cryptix.CertiWHIR.Exec.Refines.polyTable (m + 3) P)) s.wt1
      s.claim1 (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b) α
-/
#guard_msgs (whitespace := lax) in
#print test₂

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₃ : {m : ℕ} →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiWHIR.Qrom.InterSc2State m →
        Cryptix.CertiAkita.BlindedHop.Weighted.EF →
          Cryptix.CertiAkita.BlindedHop.Weighted.EF → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {m} k D s a b α =>
  have x := s.s1.α0.toModel;
  have y := s.α1.toModel;
  line k 3 (Cryptix.CertiWHIR.Qrom.cosetDom3 (logSize k) (leaves k))
      (Cryptix.CertiWHIR.Qrom.cosetRep3 (logSize k) (leaves k)) (fold₂ k (word k D s.s1.entry.root) x y) α ∨
    Cryptix.CertiWHIR.Qrom.scStepBad (candidates k D s.s1.entry.root)
      (fun P =>
        Cryptix.CertiWHIR.Multilinear.foldFirst y
          (Cryptix.CertiWHIR.Multilinear.foldFirst x (Cryptix.CertiWHIR.Exec.Refines.polyTable (m + 3) P)))
      s.wt2 s.claim2 (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b) α
-/
#guard_msgs (whitespace := lax) in
#print test₃

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Clean : {m : ℕ} →
  ℕ → Cryptix.CertiAkita.BlindedHop.Weighted.Table → Cryptix.CertiWHIR.Qrom.InterSc3State m → Prop :=
fun {m} k D u =>
  have a := u.s2.s1;
  have b := u.s2;
  ¬test₁ k D a.entry a.c0_0 a.c2_0 a.α0.toModel ∧
    ¬test₂ k D a b.c0_1 b.c2_1 b.α1.toModel ∧ ¬test₃ k D b u.c0_2 u.c2_2 u.α2.toModel
-/
#guard_msgs (whitespace := lax) in
#print Clean

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Open : {m : ℕ} →
  ℕ → Cryptix.CertiAkita.BlindedHop.Weighted.Table → Cryptix.CertiWHIR.Qrom.RoundEntryState m → Prop :=
fun {m} k D e =>
  ∃ P ∈ candidates k D e.root,
    e.claim = Cryptix.CertiWHIR.Qrom.whirClaimSum e.wt (Cryptix.CertiWHIR.Exec.Refines.polyTable m P)
-/
#guard_msgs (whitespace := lax) in
#print Open

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Folded : {m : ℕ} →
  ℕ → Cryptix.CertiAkita.BlindedHop.Weighted.Table → Cryptix.CertiWHIR.Qrom.InterSc3State m → Prop :=
fun {m} k D u =>
  ∃ P B,
    P.degree < ↑((stage k).cert.d / 8) ∧
      (stage k).cert.thrLo ≤ 8 * B.card ∧
        (∀ j ∈ B, thirdWord k D u (point k j) = Polynomial.eval (point k j) P) ∧
          u.claim3 = Cryptix.CertiWHIR.Qrom.whirClaimSum u.wt3 (Cryptix.CertiWHIR.Exec.Refines.polyTable m P)
-/
#guard_msgs (whitespace := lax) in
#print Folded

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.badLeaves : {m : ℕ} →
  (k : ℕ) →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table → Cryptix.CertiWHIR.Qrom.InterOodValState m → Finset (Leaf k) :=
fun {m} k D s => Cryptix.CertiWHIR.Qrom.interBadQuerySetGen ctx k (k + 1) D s
-/
#guard_msgs (whitespace := lax) in
#print badLeaves

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shift : {m : ℕ} →
  (k : ℕ) →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiWHIR.Qrom.InterOodValState m → Queries k → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {m} k D s q =>
  have u := s.s4.s3;
  have pts := point k ∘ q;
  Cryptix.CertiWHIR.Qrom.shiftBatchBad (candidates (k + 1) D s.s4.nextRoot) u.wt3 u.claim3 s.s4.oodPt0.toModel
    s.oodVal0.toModel s.s4.oodPt1.toModel s.oodVal1.toModel pts (thirdWord k D u ∘ pts)
-/
#guard_msgs (whitespace := lax) in
#print shift

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.queryAnswer : {k : ℕ} →
  leaves k < 64 →
    count k + 60 ≤ 192 →
      Finset (Leaf k) → (Queries k → Cryptix.CertiFRI.P3.Fp5Model → Prop) → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun {k} h space B test y =>
  (Cryptix.CertiWHIR.checkPowDigest (stage k).qpow (y 0) = true ∧ ∀ (j : Fin (count k)), positions h space y j ∈ B) ∨
    Cryptix.CertiWHIR.Qrom.xofHitAt (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) (count k)
      (test (positions h space y))
-/
#guard_msgs (whitespace := lax) in
#print queryAnswer

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.out : {k m : ℕ} →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiWHIR.Qrom.InterOodValState m →
      Queries k → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiWHIR.Qrom.RoundEntryState m :=
fun {k m} D s q r =>
  have u := s.s4.s3;
  have pts := point k ∘ q;
  { root := s.s4.nextRoot,
    wt := Cryptix.CertiWHIR.Qrom.whirWeightShift u.wt3 r s.s4.oodPt0.toModel s.s4.oodPt1.toModel pts,
    claim :=
      u.claim3 + r * s.oodVal0.toModel + r ^ 2 * s.oodVal1.toModel + ∑ j, r ^ (3 + ↑j) * thirdWord k D u (pts j) }
-/
#guard_msgs (whitespace := lax) in
#print out

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.CleanShift : {k m : ℕ} →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiWHIR.Qrom.InterOodValState m → Queries k → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {k m} D s q r =>
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad (candidates (k + 1) D s.s4.nextRoot) s.s4.oodPt0.toModel ∧
    (¬∀ (j : Fin (count k)), q j ∈ badLeaves k D s) ∧ ¬shift k D s q r
-/
#guard_msgs (whitespace := lax) in
#print CleanShift

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminalLeaves : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  Cryptix.CertiWHIR.Qrom.InterSc3State 8 → Array Cryptix.CertiAkita.BlindedHop.Weighted.EF → Finset (Leaf 4) :=
fun D u xs =>
  have G := agreeOn 4 D u (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 xs);
  if 8 * G.card < (stage 4).cert.thrLo then G else ∅
-/
#guard_msgs (whitespace := lax) in
#print terminalLeaves

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Final : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  Cryptix.CertiWHIR.Qrom.InterSc3State 8 → Array Cryptix.CertiAkita.BlindedHop.Weighted.EF → Queries 4 → Prop :=
fun D u xs q =>
  xs.size = 256 ∧
    Clean 4 D u ∧
      (¬∀ (j : Fin (count 4)), q j ∈ terminalLeaves D u xs) ∧
        (∀ (j : Fin (count 4)),
            thirdWord 4 D u (point 4 (q j)) =
              Polynomial.eval (point 4 (q j)) (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 xs)) ∧
          u.claim3 =
            Cryptix.CertiWHIR.Qrom.whirClaimSum u.wt3
              (Cryptix.CertiWHIR.Exec.Refines.polyTable 8 (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 xs))
-/
#guard_msgs (whitespace := lax) in
#print Final

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Inter.Link : {m : ℕ} →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiWHIR.Qrom.InterOodValState m → Cryptix.CertiWHIR.Qrom.RoundEntryState m → Prop :=
fun {m} k D s e => Clean k D s.s4.s3 ∧ ∃ q r, CleanShift D s q r ∧ out D s q r = e
-/
#guard_msgs (whitespace := lax) in
#print Link

/--
info: checked : ctx.OK
-/
#guard_msgs (whitespace := lax) in
#check @checked

/--
info: widths : List.map (fun k => (logSize k, leaves k, (stage k).cert.d, (stage k).cert.thrLo, count k, maxList k))
    [1, 2, 3, 4] =
  [(26, 23, 1048576, 8857228, 80, 64), (25, 22, 131072, 2245488, 60, 110), (24, 21, 16384, 579696, 48, 154),
    (23, 20, 2048, 149428, 40, 239)]
-/
#guard_msgs (whitespace := lax) in
#check @widths

/--
info: @stage_ok : ∀ {k : ℕ},
  k < 5 →
    (stage k).QromOK ∧
      (stage k).subFoldOK259 1 ∧
        (stage k).subFoldOK259 2 ∧ (stage k).subFoldOK259 3 ∧ (stage k).oodShiftOK259 ∧ 3 ≤ (stage k).cert.κ
-/
#guard_msgs (whitespace := lax) in
#check @stage_ok

/--
info: @shape : ∀ {k : ℕ}, k < 5 → logSize k = leaves k + 3 ∧ logSize k ≤ 32 ∧ (stage k).cert.n = 2 ^ logSize k
-/
#guard_msgs (whitespace := lax) in
#check @shape

/--
info: @list_size : ∀ {k : ℕ},
  k < 5 →
    ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (root : Cryptix.CertiFRI.P3.Digest64),
      (candidates k D root).card ≤ maxList k
-/
#guard_msgs (whitespace := lax) in
#check @list_size

/--
info: @degree : ∀ {k : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {root : Cryptix.CertiFRI.P3.Digest64}
  {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model}, P ∈ candidates k D root → P.degree < ↑(stage k).cert.d
-/
#guard_msgs (whitespace := lax) in
#check @degree

/--
info: @recover : ∀ {k m : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {u : Cryptix.CertiWHIR.Qrom.InterSc3State m},
  k < 5 → Clean k D u → Folded k D u → Open k D u.s2.s1.entry
-/
#guard_msgs (whitespace := lax) in
#check @recover

/--
info: @max_count : ∀ {k : ℕ},
  1 ≤ k →
    k < 5 →
      maxList k ≤ 239 ∧
        (stage k).subLineMcaNum 1 ≤ 1659093199051683472 ∧
          (stage k).subLineMcaNum 2 ≤ 1659093199051683472 ∧ (stage k).subLineMcaNum 3 ≤ 1659093199051683472
-/
#guard_msgs (whitespace := lax) in
#check @max_count

/--
info: @rate₁ : ∀ {k m : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3))
        (a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
        Cryptix.CertiFRI.Oracle.FractionLE (answer (test₁ k D e a b)) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @rate₁

/--
info: @rate₂ : ∀ {k m : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (s₁ : Cryptix.CertiWHIR.Qrom.InterSc1State m)
        (a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
        Cryptix.CertiFRI.Oracle.FractionLE (answer (test₂ k D s₁ a b)) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @rate₂

/--
info: @rate₃ : ∀ {k m : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (s₂ : Cryptix.CertiWHIR.Qrom.InterSc2State m)
        (a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
        Cryptix.CertiFRI.Oracle.FractionLE (answer (test₃ k D s₂ a b)) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @rate₃

/--
info: @constants : ∀ {k : ℕ},
  1 ≤ k →
    k < 5 →
      have r := stage k;
      r.qpow = 28 ∧
        count k + 60 ≤ 192 ∧
          leaves k < 64 ∧
            0 < r.cert.thrLo ∧
              0 < r.cert.d ∧
                (maxList k).choose 2 * (r.cert.d - 1) ≤ 2113927200 ∧
                  ((r.cert.thrLo - 1) / 8) ^ count k * 8 * 2 ^ 259 ≤ 3 * 2 ^ 28 * (2 ^ leaves k) ^ count k
-/
#guard_msgs (whitespace := lax) in
#check @constants

/--
info: @query_cost : ∀ {k : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ {b : ℕ}, 8 * b < (stage k).cert.thrLo → 1 / 2 ^ (stage k).qpow * (↑b / 2 ^ leaves k) ^ count k ≤ 3 / 8 / 2 ^ 259
-/
#guard_msgs (whitespace := lax) in
#check @query_cost

/--
info: @ood_rate : ∀ {k : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (root : Cryptix.CertiFRI.P3.Digest64),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodAnswer (candidates k D root))
          (1 / 2 ^ 289)
-/
#guard_msgs (whitespace := lax) in
#check @ood_rate

/--
info: @shift_rate : ∀ {k m : ℕ},
  1 ≤ k →
    k + 1 < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (s : Cryptix.CertiWHIR.Qrom.InterOodValState m)
        (q : Queries k), Cryptix.CertiFRI.Oracle.FractionLE (shift k D s q) (1 / 32 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @shift_rate

/--
info: @small : ∀ {k m : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (s : Cryptix.CertiWHIR.Qrom.InterOodValState m),
        8 * (badLeaves k D s).card < (stage k).cert.thrLo
-/
#guard_msgs (whitespace := lax) in
#check @small

/--
info: @query_rate : ∀ {k : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (h : leaves k < 64) (space : count k + 60 ≤ 192) {B : Finset (Leaf k)},
        8 * B.card < (stage k).cert.thrLo →
          ∀ {test : Queries k → Cryptix.CertiFRI.P3.Fp5Model → Prop},
            (∀ (q : Queries k), Cryptix.CertiFRI.Oracle.FractionLE (test q) (1 / 32 / 2 ^ 259)) →
              Cryptix.CertiFRI.Oracle.FractionLE (queryAnswer h space B test) (1 / 2 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @query_rate

/--
info: @combined_rate : ∀ {k m : ℕ},
  1 ≤ k →
    k + 1 < 5 →
      ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (s : Cryptix.CertiWHIR.Qrom.InterOodValState m)
        (h : leaves k < 64) (space : count k + 60 ≤ 192),
        Cryptix.CertiFRI.Oracle.FractionLE (queryAnswer h space (badLeaves k D s) (shift k D s)) (1 / 2 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @combined_rate

/--
info: @widths_at : ∀ {k : ℕ},
  k + 1 < 5 → (stage (k + 1)).cert.d = (stage k).cert.d / 8 ∧ (stage (k + 1)).cert.d = 2 ^ ctx.mAt (k + 1)
-/
#guard_msgs (whitespace := lax) in
#check @widths_at

/--
info: @agree_iff : ∀ {k m : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {u : Cryptix.CertiWHIR.Qrom.InterSc3State m}
  {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model} (j : Leaf k),
  j ∈ agreeOn k D u P ↔ thirdWord k D u (point k j) = Polynomial.eval (point k j) P
-/
#guard_msgs (whitespace := lax) in
#check @agree_iff

/--
info: @bad_small_eq : ∀ {k m : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {s : Cryptix.CertiWHIR.Qrom.InterOodValState m} {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model},
  P ∈ candidates (k + 1) D s.s4.nextRoot →
    Polynomial.eval s.s4.oodPt0.toModel P = s.oodVal0.toModel →
      ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad (candidates (k + 1) D s.s4.nextRoot) s.s4.oodPt0.toModel →
        8 * (agreeOn k D s.s4.s3 P).card < (stage k).cert.thrLo → badLeaves k D s = agreeOn k D s.s4.s3 P
-/
#guard_msgs (whitespace := lax) in
#check @bad_small_eq

/--
info: @shifted : ∀ {k m : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {s : Cryptix.CertiWHIR.Qrom.InterOodValState m} {q : Queries k} {r : Cryptix.CertiFRI.P3.Fp5Model},
  k + 1 < 5 → (stage (k + 1)).cert.d = 2 ^ m → CleanShift D s q r → Open (k + 1) D (out D s q r) → Folded k D s.s4.s3
-/
#guard_msgs (whitespace := lax) in
#check @shifted

/--
info: @peel : ∀ {k : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {s : Cryptix.CertiWHIR.Qrom.InterOodValState (ctx.mAt (k + 1))} {q : Queries k} {r : Cryptix.CertiFRI.P3.Fp5Model},
  k + 1 < 5 → Clean k D s.s4.s3 → CleanShift D s q r → Open (k + 1) D (out D s q r) → Open k D s.s4.s3.s2.s1.entry
-/
#guard_msgs (whitespace := lax) in
#check @peel

/--
info: terminalLeaves_eq : ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (u : Cryptix.CertiWHIR.Qrom.InterSc3State 8)
  (xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF),
  terminalLeaves D u xs = Cryptix.CertiWHIR.Qrom.finalPowBadQuerySetGen ctx D { s3 := u, residual := xs }
-/
#guard_msgs (whitespace := lax) in
#check @terminalLeaves_eq

/--
info: terminal_small : ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (u : Cryptix.CertiWHIR.Qrom.InterSc3State 8)
  (xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF), 8 * (terminalLeaves D u xs).card < (stage 4).cert.thrLo
-/
#guard_msgs (whitespace := lax) in
#check @terminal_small

/--
info: terminal_rate : ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (u : Cryptix.CertiWHIR.Qrom.InterSc3State 8)
  (xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF),
  Cryptix.CertiFRI.Oracle.FractionLE (terminalBad D u xs) (1 / 2 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @terminal_rate

/--
info: @final : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {u : Cryptix.CertiWHIR.Qrom.InterSc3State 8}
  {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {q : Queries 4}, Final D u xs q → Open 4 D u.s2.s1.entry
-/
#guard_msgs (whitespace := lax) in
#check @final

/--
info: @linked : ∀ {m k : ℕ} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {s : Cryptix.CertiWHIR.Qrom.InterOodValState m}
  {e : Cryptix.CertiWHIR.Qrom.RoundEntryState m},
  k + 1 < 5 → (stage (k + 1)).cert.d = 2 ^ m → Link k D s e → Open (k + 1) D e → Open k D s.s4.s3.s2.s1.entry
-/
#guard_msgs (whitespace := lax) in
#check @linked

/--
info: @chain : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {s₁ : Cryptix.CertiWHIR.Qrom.InterOodValState 17}
  {s₂ : Cryptix.CertiWHIR.Qrom.InterOodValState 14} {s₃ : Cryptix.CertiWHIR.Qrom.InterOodValState 11}
  {u : Cryptix.CertiWHIR.Qrom.InterSc3State 8} {xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {q : Queries 4},
  Link 1 D s₁ s₂.s4.s3.s2.s1.entry →
    Link 2 D s₂ s₃.s4.s3.s2.s1.entry → Link 3 D s₃ u.s2.s1.entry → Final D u xs q → Open 1 D s₁.s4.s3.s2.s1.entry
-/
#guard_msgs (whitespace := lax) in
#check @chain

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checked

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.widths' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms widths

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.stage_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stage_ok

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shape

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.list_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms list_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degree

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.max_count' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms max_count

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.rate₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate₁

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.rate₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate₂

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.rate₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate₃

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.constants' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms constants

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.query_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms query_cost

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ood_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ood_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shift_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms small

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.query_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms query_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.combined_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms combined_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.widths_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms widths_at

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms agree_iff

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.bad_small_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bad_small_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms peel

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminalLeaves_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminalLeaves_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminal_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_small

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminal_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms final

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linked

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Inter.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain
