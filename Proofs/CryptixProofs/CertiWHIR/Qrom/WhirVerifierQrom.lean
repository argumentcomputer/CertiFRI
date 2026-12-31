import CryptixProofs.CertiFRI.Qrom.StdEquiv
import CryptixProofs.CertiWHIR.Qrom.WhirTranscript

/-!
# Reversible `Nv`-Query Classical WHIR Verifier Inside the QROM (`runVerifierInQrom`, `P0-1`)

Closes the `Nv` / key-recording half of Carbon Pass-3 audit **`P0-1`** unconditionally:

1. **Standard XOR Quantum Oracle on `WhirQromY` (`whirOpY`, `whirX0`, `whirY0`):**
   Bitwise XOR permutation on `WhirQromY := Fin 25 → Digest64` (`|WhirQromY| = 2 ^ 12800`),
   instantiating `Cryptix.CertiFRI.Qrom.permOracleV whirOpY` with recording error
   `2 * Nv / 2 ^ 12800 ≤ (1 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`.
2. **Bounded-Query Classical WHIR Verifier (`whirVerComp`, `whirVerifierQueryBound = 32768`):**
   Executes EVERY `.hash` and `.compress` query of `verifyTransparentMultiWith` / `verifyZkMultiWith`
   across Init, Setup (`r = 1, 2`), ALL 4 WHIR rounds `0, 1, 2, 3` (sumcheck, next-root/residual,
   OOD, PoW, pruned Merkle leaf + node queries), and Terminal Sumcheck (`r = 26 .. 26 + fln - 1`)
   inside `OracleComp (fun _ : WhirQromX => WhirQromY) Unit` with `QueryBound whirVerifierQueryBound`.
3. **`runVerifierInQrom` & Unconditional Key Recording:**
   Runs the `Q`-query quantum adversary followed by the `Nv`-query reversible classical verifier
   (`whirVerifierQueryBound ≤ Nv`) via `StdEquiv.verCOAlg` and `StdEquiv.verFinalOfComp`.
   Using `StdEquiv.decompAll_runAlg_eq_embedStd` + `StdEquiv.zhandry_recording_error_bound`,
   proves that outside probability `≤ (1 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`, EVERY key queried by
   `whirVerComp` is genuinely present in `s.2` (`AllQueriesInDb H s.2 (whirVerComp ctx proof)`),
   discharging `round0TranscriptKeysInDb`, `round0MerkleKeysInDb`, and Rounds `1..3` + Terminal
   key recording with **ZERO** unproved assumptions!
-/

namespace Cryptix.CertiWHIR.Qrom

open Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Bitwise XOR Permutation on `WhirQromY` & Recording Error Arithmetic -/

/-- Bitwise XOR on 512-bit `Digest64`. -/
def digest64Xor (a b : Digest64) : Digest64 :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3,
   a.w4 ^^^ b.w4, a.w5 ^^^ b.w5, a.w6 ^^^ b.w6, a.w7 ^^^ b.w7⟩

theorem digest64Xor_zero_left (a : Digest64) :
    digest64Xor V7Challenger.zeroDigest a = a := by
  cases a
  simp [digest64Xor, V7Challenger.zeroDigest]

theorem digest64Xor_invol (a b : Digest64) :
    digest64Xor (digest64Xor a b) b = a := by
  cases a; cases b
  simp [digest64Xor]

/-- Zero reference output in `WhirQromY`. -/
def whirY0 : WhirQromY := fun _ => V7Challenger.zeroDigest

/-- Reference query input in `WhirQromX`. -/
def whirX0 : WhirQromX :=
  .compress .whirNode V7Challenger.zeroDigest V7Challenger.zeroDigest

/-- Standard XOR involution permutation `y ↦ y ⊕ u` on `WhirQromY`. -/
def whirOpY (u : WhirQromY) : Equiv.Perm WhirQromY where
  toFun y := fun i => digest64Xor (y i) (u i)
  invFun y := fun i => digest64Xor (y i) (u i)
  left_inv y := by funext i; exact digest64Xor_invol (y i) (u i)
  right_inv y := by funext i; exact digest64Xor_invol (y i) (u i)

theorem whirOpY_zero (u : WhirQromY) : whirOpY u whirY0 = u := by
  funext i; exact digest64Xor_zero_left (u i)

theorem card_whirQromY : Fintype.card WhirQromY = ((2 ^ 128) ^ 4) ^ 25 := by
  unfold WhirQromY
  rw [Fintype.card_fun, Fintype.card_fin, Cryptix.CertiFRI.P3.card_digest64]
  have h512 : (2 : ℕ) ^ 512 = (2 ^ 128) ^ 4 := by rw [← pow_mul]
  rw [h512]

private theorem whir_recording_arith {B : ℝ} (hB : (128 : ℝ) ≤ B) {Q Nv : ℕ} (hNv : 1 ≤ Nv) :
    2 * (Nv : ℝ) / (B ^ 4) ^ 25 ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / B) ^ 2 := by
  have hBpos : (0 : ℝ) < B := by linarith
  have hB2pos : (0 : ℝ) < B ^ 2 := by rw [sq]; exact mul_pos hBpos hBpos
  have hB4pos : (0 : ℝ) < B ^ 4 := by
    have : B ^ 4 = B ^ 2 * B ^ 2 := by ring
    rw [this]; exact mul_pos hB2pos hB2pos
  have hP1 : (0 : ℝ) < (B ^ 4) ^ 25 := by
    have : ∀ n : ℕ, (0 : ℝ) < (B ^ 4) ^ n := fun n =>
      Nat.rec (by norm_num) (fun _ ih => by rw [pow_succ]; exact mul_pos ih hB4pos) n
    exact this 25
  have hN1 : (1 : ℝ) ≤ ((Q + Nv : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q + Nv)
  have hNle : (Nv : ℝ) ≤ ((Q + Nv : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left Nv Q)
  have hNsq : (Nv : ℝ) ≤ ((Q + Nv : ℕ) : ℝ) ^ 2 := by
    rw [sq]
    exact hNle.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hN1)
  have hB4ge : (128 : ℝ) * B ^ 2 ≤ B ^ 4 := by
    have h1 : (128 : ℝ) ≤ B ^ 2 := by nlinarith
    nlinarith
  have hB4ge1 : (1 : ℝ) ≤ B ^ 4 := by nlinarith
  have hpow : (128 : ℝ) * B ^ 2 ≤ (B ^ 4) ^ 25 :=
    hB4ge.trans (le_self_pow₀ hB4ge1 (by decide))
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ hP1 hB2pos]
  have hmul : (128 : ℝ) * B ^ 2 * (Nv : ℝ) ≤ (B ^ 4) ^ 25 * ((Q + Nv : ℕ) : ℝ) ^ 2 :=
    mul_le_mul hpow hNsq (Nat.cast_nonneg Nv) hP1.le
  linarith

/-- Recording error arithmetic: for any `1 ≤ Nv`, `2 * Nv / |WhirQromY| ≤ (1/64) * ((Q + Nv)/2^128)^2`. -/
theorem whir_recording_error_le {Q Nv : ℕ} (hNv : 1 ≤ Nv) :
    2 * (Nv : ℝ) / (Fintype.card WhirQromY : ℝ) ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  have hcard : (Fintype.card WhirQromY : ℝ) = (((2 : ℝ) ^ 128) ^ 4) ^ 25 := by
    rw [card_whirQromY, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard]
  have hBge : (128 : ℝ) ≤ (2 : ℝ) ^ 128 := by
    have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
    rw [h128]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact whir_recording_arith hBge hNv

/-! ## 2. `WhirComp`, `AllQueriesInDb`, and `ChMeta` Utilities -/

/-- Oracle computation querying the unified hash-only WHIR QROM `WhirQromX → WhirQromY`. -/
abbrev WhirComp := OracleComp (fun _ : WhirQromX => WhirQromY)

theorem queryBound_pure_whir {α : Type*} (a : α) (n : ℕ) :
    (OracleComp.pure a : WhirComp α).QueryBound n := trivial

theorem queryBound_bind_zero {α β : Type*} {c : WhirComp α} {f : α → WhirComp β} {n : ℕ}
    (hc : c.QueryBound n) (hf : ∀ a, (f a).QueryBound 0) :
    (c.bind f).QueryBound n := by
  simpa using hc.bind hf

/-- Every query made by `c` when executed against `H` is genuinely stored in `D` with value `H x`. -/
def AllQueriesInDb {α : Type*} (H : WhirQromX → WhirQromY) (D : WhirQromX → Option WhirQromY) :
    WhirComp α → Prop
  | .pure _ => True
  | .queryBind x k => D x = some (H x) ∧ AllQueriesInDb H D (k (H x))

theorem run_bind_whir {α β : Type*} (H : WhirQromX → WhirQromY) (c : WhirComp α) (f : α → WhirComp β) :
    (c.bind f).run H = (f (c.run H)).run H := by
  induction c with
  | pure a => rfl
  | queryBind x k ih => exact ih (H x)

theorem allQueriesInDb_bind {α β : Type*} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {c : WhirComp α} {f : α → WhirComp β} :
    AllQueriesInDb H D (c.bind f) ↔ AllQueriesInDb H D c ∧ AllQueriesInDb H D (f (c.run H)) := by
  induction c with
  | pure a => simp [AllQueriesInDb]
  | queryBind x k ih =>
    simp only [OracleComp.queryBind_bind, AllQueriesInDb, OracleComp.run_queryBind, ih, and_assoc]

private theorem allQueriesInDb_of_verTrace_aux {α : Type*} :
    ∀ {c : WhirComp α} {idx m : ℕ},
      c.QueryBound m →
      ∀ {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY} {ans : ℕ → WhirQromY},
      (∀ j < m, ∀ x, (match replayCompAt ans idx j c with
          | .pure _ => none | .queryBind x' _ => some x') = some x →
          ans (idx + j) = H x ∧ D x = some (H x)) →
      AllQueriesInDb H D c
  | .pure _, _, _, _, _, _, _, _ => by unfold AllQueriesInDb; trivial
  | .queryBind _ _, _, 0, hb, _, _, _, _ => False.elim hb
  | .queryBind x k, idx, m + 1, hb, H, D, ans, hStep => by
    have h0 := hStep 0 (Nat.succ_pos m) x rfl
    simp only [Nat.add_zero] at h0
    unfold AllQueriesInDb
    refine ⟨h0.2, allQueriesInDb_of_verTrace_aux (idx := idx + 1) (ans := ans) (hb (H x)) ?_⟩
    intro j hj x' hq
    have h1 := hStep (j + 1) (Nat.succ_lt_succ hj) x' (by simpa [replayCompAt, h0.1] using hq)
    rwa [Nat.add_assoc, Nat.add_comm 1 j]

/-- Direct bridge from a recorded classical verifier trace to `AllQueriesInDb H D c`. -/
theorem allQueriesInDb_of_verTrace {α : Type*} {c : WhirComp α} {Nv : ℕ}
    (hb : c.QueryBound Nv) {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ans : ℕ → WhirQromY}
    (hStep : ∀ k < Nv, ∀ x, nextQueryAt ans k c = some x → ans k = H x ∧ D x = some (H x)) :
    AllQueriesInDb H D c :=
  allQueriesInDb_of_verTrace_aux (idx := 0) (ans := ans) hb fun j hj x hx => by
    have hnq : nextQueryAt ans j c = some x := by
      unfold nextQueryAt
      cases hr : replayCompAt ans 0 j c <;> simp [hr] at hx ⊢
      exact hx
    have h := hStep j hj x hnq
    simpa using h

theorem ext5Bytes_size_le (v : GoldilocksExt5) :
    (GoldilocksExt5.pushBytes ByteArray.empty v).size ≤ whirMaxHashBytes := by
  rw [goldilocksExt5_pushBytes_size]
  have h0 : ByteArray.empty.size = 0 := rfl
  rw [h0]; unfold whirMaxHashBytes; omega

theorem scRoundBytes_size_le (c0 c2 : GoldilocksExt5) :
    (encodeSumcheckRound c0 c2).size ≤ whirMaxHashBytes := by
  rw [encodeSumcheckRound_size]; unfold whirMaxHashBytes; omega

theorem resArrBytes_size_le {arr : Array GoldilocksExt5} (hsz : arr.size ≤ 512) :
    (encodeExt5Arr arr).size ≤ whirMaxHashBytes := by
  rw [encodeExt5Arr_size]; unfold whirMaxHashBytes; omega

/-- Canonical 40-byte tagged `GoldilocksExt5` key in `WhirQromX`. -/
def ext5HashKey (dom : Blake2bDomain) (v : GoldilocksExt5) : WhirQromX :=
  .hash dom (BoundedBytes.ofByteArray (GoldilocksExt5.pushBytes ByteArray.empty v) (ext5Bytes_size_le v))

/-- Canonical 80-byte `.whirSumcheck` `(c0, c2)` key in `WhirQromX`. -/
def scHashKey (c0 c2 : GoldilocksExt5) : WhirQromX :=
  .hash .whirSumcheck (BoundedBytes.ofByteArray (encodeSumcheckRound c0 c2) (scRoundBytes_size_le c0 c2))

/-- Canonical `.whirSumcheck` residual polynomial key in `WhirQromX`. -/
def resHashKey (arr : Array GoldilocksExt5) (hsz : arr.size ≤ 512) : WhirQromX :=
  .hash .whirSumcheck (BoundedBytes.ofByteArray (encodeExt5Arr arr) (resArrBytes_size_le hsz))

theorem dbPreimageExt5_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {dom : Blake2bDomain} {v : GoldilocksExt5} {y : WhirQromY}
    (hD : D (ext5HashKey dom v) = some y) :
    dbPreimageExt5 D dom (y 0) = some v := by
  unfold dbPreimageExt5
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedExt5OfOpt, ext5HashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeExt5Bytes_pushBytes]

theorem dbPreimageSc_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c0 c2 : GoldilocksExt5} {y : WhirQromY}
    (hD : D (scHashKey c0 c2) = some y) :
    dbPreimageSc D (y 0) = some (c0, c2) := by
  unfold dbPreimageSc
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedScOfOpt, scHashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeSumcheckRound_eq]

theorem dbPreimageRes_of_noCol {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {len : ℕ} {arr : Array GoldilocksExt5}
    (hsz : arr.size = len) {hle : arr.size ≤ 512} {y : WhirQromY}
    (hD : D (resHashKey arr hle) = some y) :
    dbPreimageRes D len (y 0) = some arr := by
  unfold dbPreimageRes
  rw [dbPreimage_of_eq hNoCol hD]
  simp only [taggedResOfOpt, resHashKey, beq_self_eq_true, ↓reduceIte,
    BoundedBytes.toByteArray_ofByteArray, decodeExt5Arr_eq hsz]

/-- Exact `V7Challenger` metadata invariant tracked across ALL WHIR rounds and terminal sumcheck. -/
def ChMeta (c : V7Challenger) (r : UInt64) (st : Digest64) (pend : ByteArray) : Prop :=
  c.absorbDomain = .whirAbsorb ∧ c.squeezeDomain = .whirSqueeze ∧
  c.round = r ∧ c.state = st ∧ c.pending = pend

theorem chInitWith_meta (H : WhirHashOracle) (seed : ByteArray) :
    let ch := chInitWith H seed .whirAbsorb .whirSqueeze
    ChMeta ch 0 ch.state ByteArray.empty :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem byteArray_empty_append_v (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext; apply Array.ext <;> simp

theorem observeDigest64_meta_empty {c : V7Challenger} {r : UInt64} {st : Digest64}
    (hm : ChMeta c r st ByteArray.empty) (d : Digest64) :
    ChMeta (c.observeDigest64 d) r st (digest64Bytes d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  refine ⟨h1, h2, h3, h4, ?_⟩
  change c.pending ++ digest64Bytes d = digest64Bytes d
  rw [h5, byteArray_empty_append_v]

theorem observeDigest64_meta_one {c : V7Challenger} {r : UInt64} {st d0 : Digest64}
    (hm : ChMeta c r st (digest64Bytes d0)) (d1 : Digest64) :
    ChMeta (c.observeDigest64 d1) r st (digest64PairBytes d0 d1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  refine ⟨h1, h2, h3, h4, ?_⟩
  change c.pending ++ digest64Bytes d1 = digest64PairBytes d0 d1
  rw [h5]; rfl

theorem observeDigest64_meta_append {c : V7Challenger} {r : UInt64} {st : Digest64} {p : ByteArray}
    (hm : ChMeta c r st p) (d : Digest64) :
    ChMeta (c.observeDigest64 d) r st (p ++ digest64Bytes d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  refine ⟨h1, h2, h3, h4, ?_⟩
  change c.pending ++ digest64Bytes d = p ++ digest64Bytes d
  rw [h5]

theorem chFlushWith_meta {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDb D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    cFl.squeezeCtr = 0 ∧ cFl.outPos = 8 ∧ cFl.outWords.size ≤ 8 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  have hbeq : (pend.size == 0) = false := beq_false_of_ne hne
  have hst : (chFlushWith (whirOracleOfDb D) c).state = yAbs 0 := by
    unfold chFlushWith
    simp only [h1, h3, h4, h5, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact whirOracleOfDb_hashBytes_ne_sqz (by decide) hsz hAbs
  have hfl : chFlushWith (whirOracleOfDb D) c =
      { c with
        state := (chFlushWith (whirOracleOfDb D) c).state
        round := r + 1
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 } := by
    unfold chFlushWith
    simp only [h5, hbeq, Bool.false_eq_true, ↓reduceIte, h3]
  rw [hfl, hst]
  exact ⟨⟨h1, h2, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩

theorem chSampleU64With_meta {H : WhirHashOracle} {c : V7Challenger} {r : UInt64} {st : Digest64}
    (hm : ChMeta (chFlushWith H c) r st ByteArray.empty) :
    ChMeta (chSampleU64With H c).1 r st ByteArray.empty := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  unfold chSampleU64With
  dsimp only
  split_ifs
  · exact ⟨h1, h2, h3, h4, h5⟩
  · unfold chSqueezeBlockWith
    rw [chFlushWith_idem]
    exact ⟨h1, h2, h3, h4, h5⟩

theorem chSampleBaseAuxWith_meta_flushed {H : WhirHashOracle} :
    ∀ (fuel : ℕ) (c : V7Challenger) (r : UInt64) (st : Digest64),
      ChMeta c r st ByteArray.empty →
      ChMeta (chSampleBaseAuxWith H fuel c).1 r st ByteArray.empty
  | 0, _, _, _, hm => hm
  | fuel + 1, c, r, st, hm => by
    unfold chSampleBaseAuxWith
    have hfl0 : chFlushWith H c = c := by unfold chFlushWith; simp [hm.2.2.2.2]
    have hm1 := chSampleU64With_meta (by rwa [hfl0])
    cases hch : chSampleU64With H c with
    | mk c1 w =>
      rw [hch] at hm1; dsimp only at hm1 ⊢
      cases Goldilocks.ofCanonical? w with
      | some _ => exact hm1
      | none => exact chSampleBaseAuxWith_meta_flushed fuel c1 r st hm1

theorem sampleChallengeExt5With_meta {H : WhirHashOracle} {c c' : V7Challenger}
    {r : UInt64} {st : Digest64} {x : GoldilocksExt5}
    (hm : ChMeta (chFlushWith H c) r st ByteArray.empty)
    (hs : sampleChallengeExt5With H c = some (c', x)) :
    ChMeta c' r st ByteArray.empty := by
  rw [sampleChallengeExt5With_eq_flush] at hs
  unfold sampleChallengeExt5With chSampleExt5AuxWith at hs
  have h1 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel (chFlushWith H c) r st hm
  cases hc0 : chSampleBaseAuxWith H sampleFuel (chFlushWith H c) with
  | mk c1 o0 =>
    rw [hc0] at h1 hs; dsimp only at h1 hs
    cases o0 with
    | none => simp at hs
    | some _ =>
      have h2 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c1 r st h1
      cases hc1 : chSampleBaseAuxWith H sampleFuel c1 with
      | mk c2 o1 =>
        rw [hc1] at h2 hs; dsimp only at h2 hs
        cases o1 with
        | none => simp at hs
        | some _ =>
          have h3 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c2 r st h2
          cases hc2 : chSampleBaseAuxWith H sampleFuel c2 with
          | mk c3 o2 =>
            rw [hc2] at h3 hs; dsimp only at h3 hs
            cases o2 with
            | none => simp at hs
            | some _ =>
              have h4 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c3 r st h3
              cases hc3 : chSampleBaseAuxWith H sampleFuel c3 with
              | mk c4 o3 =>
                rw [hc3] at h4 hs; dsimp only at h4 hs
                cases o3 with
                | none => simp at hs
                | some _ =>
                  have h5 := chSampleBaseAuxWith_meta_flushed (H := H) sampleFuel c4 r st h4
                  cases hc4 : chSampleBaseAuxWith H sampleFuel c4 with
                  | mk c5 o4 =>
                    rw [hc4] at h5 hs; dsimp only at h5 hs
                    cases o4 with
                    | none => simp at hs
                    | some _ =>
                      injection hs with heq
                      rcases Prod.mk.inj heq with ⟨rfl, _⟩
                      exact h5

theorem sampleQueryIndicesWith_meta {H : WhirHashOracle} {c c' : V7Challenger}
    {r : UInt64} {st : Digest64} {logLeaves count : ℕ} {qs : Array ℕ}
    (hcnt : 0 < count)
    (hm : ChMeta (chFlushWith H c) r st ByteArray.empty)
    (hs : sampleQueryIndicesWith H c logLeaves count = some (c', qs)) :
    ChMeta c' r st ByteArray.empty := by
  obtain ⟨_, _, chs, _, ht0, htL, hst⟩ := sampleQueryIndicesWith_extract hs
  cases count with
  | zero => omega
  | succ count' =>
    have hinv1 : ∀ k (hk : 1 ≤ k) (hkle : k ≤ count' + 1),
        ChMeta (chs ⟨k, by omega⟩) r st ByteArray.empty := by
      intro k hk hkle
      induction k with
      | zero => omega
      | succ k' ih' =>
        cases k' with
        | zero =>
          have hs0 : (chSampleU64With H (chs 0)).1 = chs ⟨1, by omega⟩ :=
            congrArg Prod.fst (hst ⟨0, by omega⟩).1
          rw [← hs0, ht0]
          exact chSampleU64With_meta hm
        | succ k'' =>
          have hprev := ih' (by omega) (by omega)
          have hfl : chFlushWith H (chs ⟨k'' + 1, by omega⟩) = chs ⟨k'' + 1, by omega⟩ := by
            unfold chFlushWith; simp [hprev.2.2.2.2]
          have hs' : (chSampleU64With H (chs ⟨k'' + 1, by omega⟩)).1 = chs ⟨k'' + 2, by omega⟩ :=
            congrArg Prod.fst (hst ⟨k'' + 1, by omega⟩).1
          rw [← hs']
          exact chSampleU64With_meta (by rwa [hfl])
    have hlast := hinv1 (count' + 1) (by omega) le_rfl
    have heq : (⟨count' + 1, by omega⟩ : Fin (count' + 2)) = Fin.last (count' + 1) := Fin.ext rfl
    rw [heq, htL] at hlast
    exact hlast

theorem chFlushWith_aligned_abs {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hrAbs : isWhirAbsSqzRound (r + 1) = true)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDb D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => yAbs i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDb D) c
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hsq : cFl.squeezeDomain = .whirSqueeze := hmFl.2.1
  have hrAbs' : isWhirAbsSqzRound cFl.round = true := by rw [hrEq]; exact hrAbs
  have hsz' : (absorbMsg cFl.round st pend).size ≤ whirMaxHashBytes := by rw [hrEq]; exact hsz
  have hAbs' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg cFl.round st pend) hsz')) = some yAbs := by
    revert hsz'; rw [hrEq]; intro _; exact hAbs
  exact ⟨hmFl, xofStreamAligned_abs_zero hNoCol hemp hsq hrAbs' hctr hpos hws hAbs' hmFl.2.2.2.1.symm⟩

theorem chFlushWith_aligned_pow {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {stPrev dPow : Digest64} {nonce : UInt64} {yAbs yPow : WhirQromY}
    (hm : ChMeta c r stPrev (digest64Bytes dPow))
    (hrPow : isWhirPowRound (r + 1) = true)
    (hAbs : D (absorb1Key (r + 1) stPrev dPow) = some yAbs)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    let cFl := chFlushWith (whirOracleOfDb D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDb D) (xofWords fun i : Fin 24 => yPow i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDb D) c
  have hne : (digest64Bytes dPow).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hsz := absorbMsg_digest64_size_le (r + 1) stPrev dPow
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hrPow' : isWhirPowRound cFl.round = true := by rw [hrEq]; exact hrPow
  have hAbs' : D (absorb1Key cFl.round stPrev dPow) = some yAbs := by rw [hrEq]; exact hAbs
  exact ⟨hmFl, xofStreamAligned_pow_zero hNoCol hemp hmFl.2.1 hrPow' hctr hpos hws
    hAbs' hmFl.2.2.2.1.symm hPow hPow0⟩

/-! ## 3. Zero-Query `xofOnlyOracle` Congruence & Primitive `WhirComp` Operations -/

attribute [local irreducible] decodeSqueezeMsg

/-- Helper decoding a squeeze message option into an XOF block digest without `match` reduction. -/
def xofOfOpt (xof : Fin 24 → Digest64) : Option (UInt64 × Digest64 × UInt64) → Digest64
  | none => whirFallbackDigest
  | some (_, _, ctr) => if h : ctr.toNat < 24 then xof ⟨ctr.toNat, h⟩ else whirFallbackDigest

/-- Pure oracle answering `.whirSqueeze` directly from a 24-digest XOF block array (0 QROM queries). -/
noncomputable def xofOnlyOracle (xof : Fin 24 → Digest64) : WhirHashOracle where
  compressPair _ _ _ := whirFallbackDigest
  hashBytes _ bs := xofOfOpt xof (decodeSqueezeMsg bs)

theorem xofOnlyOracle_hashBytes (xof : Fin 24 → Digest64) (dom : Blake2bDomain) (bs : ByteArray) :
    (xofOnlyOracle xof).hashBytes dom bs = xofOfOpt xof (decodeSqueezeMsg bs) := by
  delta xofOnlyOracle; rfl

theorem xofOnlyOracle_hashBytes_sqz (xof : Fin 24 → Digest64) (dom : Blake2bDomain)
    (r : UInt64) (st : Digest64) (ctr : UInt64) :
    (xofOnlyOracle xof).hashBytes dom (squeezeMsg r st ctr) =
      if h : ctr.toNat < 24 then xof ⟨ctr.toNat, h⟩ else whirFallbackDigest := by
  rw [xofOnlyOracle_hashBytes, decodeSqueezeMsg_squeezeMsg]
  rfl

attribute [irreducible] xofOnlyOracle

theorem whirOracleOfDb_hashBytes_sqz_ge24 {D : WhirQromX → Option WhirQromY}
    {r ctr : UInt64} {st : Digest64} (hctr : ¬ ctr.toNat < 24) :
    (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) = whirFallbackDigest := by
  unfold whirOracleOfDb whirOracleOfPreds; dsimp only
  rw [show (Blake2bDomain.whirSqueeze == .whirSqueeze) = true from rfl, ite_eq_left rfl,
    decodeSqueezeMsg_squeezeMsg]
  dsimp only; rw [dite_eq_right hctr]

theorem xofOnlyOracle_eq_db_abs {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hrAbs : isWhirAbsSqzRound r = true)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs) :
    ∀ ctr : UInt64,
      (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) =
        (xofOnlyOracle fun i => yAbs i.succ).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) := by
  intro ctr
  rw [xofOnlyOracle_hashBytes_sqz]
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hap := absorbParentYOfDb_eq_of_noCol hNoCol hAbs rfl
    exact whirOracleOfDb_hashBytes_sqz_abs hrAbs hctr hap
  · rw [dite_eq_right hctr]
    exact whirOracleOfDb_hashBytes_sqz_ge24 hctr

theorem xofOnlyOracle_eq_db_pow {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {r : UInt64} {stPrev dPow : Digest64} {nonce : UInt64}
    {yAbs yPow : WhirQromY} (hrPow : isWhirPowRound r = true)
    (hAbs : D (absorb1Key r stPrev dPow) = some yAbs)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    ∀ ctr : UInt64,
      (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) =
        (xofOnlyOracle fun i => yPow i.succ).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) := by
  intro ctr
  rw [xofOnlyOracle_hashBytes_sqz]
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hpp := powParentOfDb_eq_of_noCol hNoCol hAbs rfl hPow hPow0
    exact whirOracleOfDb_hashBytes_sqz_pow hrPow hctr hpp
  · rw [dite_eq_right hctr]
    exact whirOracleOfDb_hashBytes_sqz_ge24 hctr

theorem chSampleU64With_congr_flushed {H1 H2 : WhirHashOracle} {c : V7Challenger}
    {r : UInt64} {st : Digest64} (hm : ChMeta c r st ByteArray.empty)
    (hEq : ∀ ctr : UInt64,
      H1.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        H2.hashBytes .whirSqueeze (squeezeMsg r st ctr)) :
    chSampleU64With H1 c = chSampleU64With H2 c := by
  have hfl1 : chFlushWith H1 c = c := by unfold chFlushWith; simp [hm.2.2.2.2]
  have hfl2 : chFlushWith H2 c = c := by unfold chFlushWith; simp [hm.2.2.2.2]
  unfold chSampleU64With
  rw [hfl1, hfl2]
  dsimp only
  split_ifs with hlt
  · rfl
  · unfold chSqueezeBlockWith
    rw [hfl1, hfl2]
    dsimp only
    rw [hm.2.1, hm.2.2.1, hm.2.2.2.1]
    have hmsg : pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r) st) c.squeezeCtr =
        squeezeMsg r st c.squeezeCtr := rfl
    rw [hmsg, hEq c.squeezeCtr]

theorem chSampleBaseAuxWith_congr_flushed {H1 H2 : WhirHashOracle} {r : UInt64} {st : Digest64}
    (hEq : ∀ ctr : UInt64,
      H1.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        H2.hashBytes .whirSqueeze (squeezeMsg r st ctr)) :
    ∀ (fuel : ℕ) (c : V7Challenger), ChMeta c r st ByteArray.empty →
      chSampleBaseAuxWith H1 fuel c = chSampleBaseAuxWith H2 fuel c
  | 0, _, _ => rfl
  | fuel + 1, c, hm => by
    unfold chSampleBaseAuxWith
    have hu := chSampleU64With_congr_flushed hm hEq
    rw [hu]
    have hfl2 : chFlushWith H2 c = c := by unfold chFlushWith; simp [hm.2.2.2.2]
    have hm1 := chSampleU64With_meta (H := H2) (by rwa [hfl2])
    cases hch : chSampleU64With H2 c with
    | mk c1 w =>
      rw [hch] at hm1; dsimp only at hm1 ⊢
      cases Goldilocks.ofCanonical? w with
      | some _ => rfl
      | none => exact chSampleBaseAuxWith_congr_flushed hEq fuel c1 hm1

theorem sampleChallengeExt5With_congr_flushed {H1 H2 : WhirHashOracle} {c : V7Challenger}
    {r : UInt64} {st : Digest64} (hm : ChMeta c r st ByteArray.empty)
    (hEq : ∀ ctr : UInt64,
      H1.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        H2.hashBytes .whirSqueeze (squeezeMsg r st ctr)) :
    sampleChallengeExt5With H1 c = sampleChallengeExt5With H2 c := by
  unfold sampleChallengeExt5With chSampleExt5AuxWith
  rw [chSampleBaseAuxWith_congr_flushed hEq sampleFuel c hm]
  have hm1 := chSampleBaseAuxWith_meta_flushed (H := H2) sampleFuel c r st hm
  cases hc0 : chSampleBaseAuxWith H2 sampleFuel c with
  | mk c1 o0 =>
    rw [hc0] at hm1; dsimp only at hm1 ⊢
    cases o0 with
    | none => rfl
    | some _ =>
      rw [chSampleBaseAuxWith_congr_flushed hEq sampleFuel c1 hm1]
      have hm2 := chSampleBaseAuxWith_meta_flushed (H := H2) sampleFuel c1 r st hm1
      cases hc1 : chSampleBaseAuxWith H2 sampleFuel c1 with
      | mk c2 o1 =>
        rw [hc1] at hm2; dsimp only at hm2 ⊢
        cases o1 with
        | none => rfl
        | some _ =>
          rw [chSampleBaseAuxWith_congr_flushed hEq sampleFuel c2 hm2]
          have hm3 := chSampleBaseAuxWith_meta_flushed (H := H2) sampleFuel c2 r st hm2
          cases hc2 : chSampleBaseAuxWith H2 sampleFuel c2 with
          | mk c3 o2 =>
            rw [hc2] at hm3; dsimp only at hm3 ⊢
            cases o2 with
            | none => rfl
            | some _ =>
              rw [chSampleBaseAuxWith_congr_flushed hEq sampleFuel c3 hm3]
              have hm4 := chSampleBaseAuxWith_meta_flushed (H := H2) sampleFuel c3 r st hm3
              cases hc3 : chSampleBaseAuxWith H2 sampleFuel c3 with
              | mk c4 o3 =>
                rw [hc3] at hm4; dsimp only at hm4 ⊢
                cases o3 with
                | none => rfl
                | some _ =>
                  rw [chSampleBaseAuxWith_congr_flushed hEq sampleFuel c4 hm4]

theorem sampleQueryIndicesWith_congr_flushed {H1 H2 : WhirHashOracle} {c : V7Challenger}
    {r : UInt64} {st : Digest64} {logLeaves count : ℕ} (hm : ChMeta c r st ByteArray.empty)
    (hEq : ∀ ctr : UInt64,
      H1.hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        H2.hashBytes .whirSqueeze (squeezeMsg r st ctr)) :
    sampleQueryIndicesWith H1 c logLeaves count = sampleQueryIndicesWith H2 c logLeaves count := by
  unfold sampleQueryIndicesWith
  by_cases hge : logLeaves >= 64
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    set mask : UInt64 := if logLeaves == 0 then 0 else ((1 : UInt64) <<< logLeaves.toUInt64) - 1
    have hstep : ∀ (xs : List ℕ) (cur : V7Challenger) (out : Array ℕ),
        ChMeta cur r st ByteArray.empty →
        (forIn (m := Id) xs (cur, out) fun _ s =>
          let (next, w) := chSampleU64With H1 s.1
          pure (ForInStep.yield (next, s.2.push (w &&& mask).toNat))).run =
        (forIn (m := Id) xs (cur, out) fun _ s =>
          let (next, w) := chSampleU64With H2 s.1
          pure (ForInStep.yield (next, s.2.push (w &&& mask).toNat))).run := by
      intro xs
      induction xs with
      | nil => intros; rfl
      | cons _ tl ih =>
        intro cur out hmc
        simp only [List.forIn_cons, Id.run_bind]
        rw [chSampleU64With_congr_flushed hmc hEq]
        have hfl2 : chFlushWith H2 cur = cur := by unfold chFlushWith; simp [hmc.2.2.2.2]
        have hm' := chSampleU64With_meta (H := H2) (by rwa [hfl2])
        cases hch : chSampleU64With H2 cur with
        | mk next w =>
          rw [hch] at hm'
          exact ih next (out.push (w &&& mask).toNat) hm'
    change some ((forIn (m := Id) [0:count] (c, Array.mkEmpty count) fun _ s =>
        let (next, w) := chSampleU64With H1 s.1
        pure (ForInStep.yield (next, s.2.push (w &&& mask).toNat))).run) =
      some ((forIn (m := Id) [0:count] (c, Array.mkEmpty count) fun _ s =>
        let (next, w) := chSampleU64With H2 s.1
        pure (ForInStep.yield (next, s.2.push (w &&& mask).toNat))).run)
    rw [range_zero_forIn_eq_list, range_zero_forIn_eq_list]
    exact congrArg some (hstep (List.range count) c (Array.mkEmpty count) hm)

attribute [local irreducible] sampleChallengeExt5With sampleQueryIndicesWith

/-- Primitive 1-query `.hash` call in `WhirComp` (uses `Classical.propDecidable` so neither
elaborator nor kernel ever reduces `bs.size ≤ whirMaxHashBytes` through `ByteArray.push`!). -/
noncomputable def qHash (dom : Blake2bDomain) (bs : ByteArray) : WhirComp (Option WhirQromY) :=
  @dite _ (bs.size ≤ whirMaxHashBytes) (Classical.propDecidable _)
    (fun h => (OracleComp.query (.hash dom (BoundedBytes.ofByteArray bs h))).bind fun y => .pure (some y))
    (fun _ => .pure none)

theorem queryBound_qHash (dom : Blake2bDomain) (bs : ByteArray) :
    (qHash dom bs).QueryBound 1 := by
  unfold qHash
  by_cases h : bs.size ≤ whirMaxHashBytes
  · rw [dite_eq_left h]; intro _; trivial
  · rw [dite_eq_right h]; trivial

theorem qHash_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qHash dom bs)) :
    let x := WhirQromX.hash dom (BoundedBytes.ofByteArray bs hsz)
    D x = some (H x) ∧ (qHash dom bs).run H = some (H x) ∧
    (whirOracleOfDb D).hashBytes dom bs = (H x) 0 := by
  unfold qHash at hAll ⊢
  rw [dite_eq_left hsz] at hAll ⊢
  have hD : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) =
      some (H (.hash dom (BoundedBytes.ofByteArray bs hsz))) := hAll.1
  exact ⟨hD, rfl, whirOracleOfDb_hashBytes_ne_sqz hdom hsz hD⟩

theorem qHash_run_none {H : WhirQromX → WhirQromY} {dom : Blake2bDomain} {bs : ByteArray}
    (hgt : ¬ bs.size ≤ whirMaxHashBytes) :
    (qHash dom bs).run H = none := by
  unfold qHash; rw [dite_eq_right hgt]; rfl

attribute [irreducible] qHash

/-- Primitive 1-query `.compress` call in `WhirComp`. -/
def qCompress (dom : Blake2bDomain) (l r : Digest64) : WhirComp Digest64 :=
  (OracleComp.query (.compress dom l r)).bind fun y => .pure (y 0)

theorem queryBound_qCompress (dom : Blake2bDomain) (l r : Digest64) :
    (qCompress dom l r).QueryBound 1 := fun _ => trivial

theorem qCompress_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} (hAll : AllQueriesInDb H D (qCompress dom l r)) :
    let x := WhirQromX.compress dom l r
    D x = some (H x) ∧ (qCompress dom l r).run H = (H x) 0 ∧
    (whirOracleOfDb D).compressPair dom l r = (H x) 0 := by
  have hD : D (.compress dom l r) = some (H (.compress dom l r)) := hAll.1
  exact ⟨hD, rfl, whirOracleOfDb_compressPair_some hD⟩

/-- Primitive 1-query tagged observation `observeTaggedWith` in `WhirComp`. -/
noncomputable def qObserveTagged (ch : V7Challenger) (dom : Blake2bDomain) (bs : ByteArray) :
    WhirComp V7Challenger :=
  (qHash dom bs).bind fun oy =>
    .pure (ch.observeDigest64 (match oy with | some y => y 0 | none => whirFallbackDigest))

theorem queryBound_qObserveTagged (ch : V7Challenger) (dom : Blake2bDomain) (bs : ByteArray) :
    (qObserveTagged ch dom bs).QueryBound 1 :=
  queryBound_bind_zero (queryBound_qHash dom bs) fun _ => queryBound_pure_whir _ 0

theorem qObserveTagged_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    let x := WhirQromX.hash dom (BoundedBytes.ofByteArray bs hsz)
    D x = some (H x) ∧
    (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDb D) ch dom bs ∧
    (whirOracleOfDb D).hashBytes dom bs = (H x) 0 := by
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hD, hrun, hH⟩ := qHash_allInDb hdom hsz h1
  refine ⟨hD, ?_, hH⟩
  unfold qObserveTagged observeTaggedWith
  rw [run_bind_whir, hrun, hH]; rfl

attribute [irreducible] qObserveTagged

/-- Primitive 1-query challenger flush returning `(chFlushed, xofBlocks)`. -/
noncomputable def qFlush (ch : V7Challenger) : WhirComp (V7Challenger × (Fin 24 → Digest64)) :=
  @ite _ (ch.pending.size = 0) (Classical.propDecidable _)
    (.pure (ch, fun _ => V7Challenger.zeroDigest))
    ((qHash .whirAbsorb (absorbMsg (ch.round + 1) ch.state ch.pending)).bind fun oy =>
      match oy with
      | some y =>
        .pure ({ ch with
          state := y 0
          round := ch.round + 1
          pending := ByteArray.empty
          squeezeCtr := 0
          outWords := #[]
          outPos := 8 }, fun i => y i.succ)
      | none => .pure (ch, fun _ => V7Challenger.zeroDigest))

private theorem absorbMsg_eq_push (r : UInt64) (st : Digest64) (pend : ByteArray) :
    pushDigest64 (pushU64LE ByteArray.empty r) st ++ pend = absorbMsg r st pend := rfl

theorem queryBound_qFlush (ch : V7Challenger) : (qFlush ch).QueryBound 1 := by
  delta qFlush
  by_cases h : ch.pending.size = 0
  · rw [ite_eq_left h]; exact queryBound_pure_whir _ 1
  · rw [ite_eq_right h]
    refine queryBound_bind_zero
      (queryBound_qHash .whirAbsorb (absorbMsg (ch.round + 1) ch.state ch.pending)) ?_
    intro oy
    cases oy <;> exact queryBound_pure_whir _ 0

theorem qFlush_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {r : UInt64} {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    let x := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
    D x = some (H x) ∧
    (qFlush ch).run H = (chFlushWith (whirOracleOfDb D) ch, fun i => (H x) i.succ) ∧
    ChMeta (chFlushWith (whirOracleOfDb D) ch) (r + 1) ((H x) 0) ByteArray.empty := by
  set x := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
  have hneCh : ch.pending.size ≠ 0 := by rw [hm.2.2.2.2]; exact hne
  have hbeq : (ch.pending.size == 0) = false := by rw [hm.2.2.2.2]; exact beq_false_of_ne hne
  have hmsg : absorbMsg (ch.round + 1) ch.state ch.pending = absorbMsg (r + 1) st pend := by
    rw [hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  delta qFlush at hAll ⊢
  rw [ite_eq_right hneCh, hmsg] at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hD, hrun, hH⟩ := qHash_allInDb (by decide) hsz h1
  obtain ⟨hmFl, _, _, _⟩ := chFlushWith_meta hm hne hsz hD
  refine ⟨hD, ?_, hmFl⟩
  rw [run_bind_whir, hrun]
  change ({ ch with
      state := (H x) 0, round := ch.round + 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }, fun (i : Fin 24) => (H x) i.succ) =
    (chFlushWith (whirOracleOfDb D) ch, fun (i : Fin 24) => (H x) i.succ)
  refine Prod.ext ?_ rfl
  unfold chFlushWith
  rw [hbeq, ite_eq_right Bool.false_ne_true, hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  dsimp only
  rw [absorbMsg_eq_push, hH]

attribute [irreducible] qFlush

private theorem v7Challenger_eq {a b : V7Challenger}
    (h1 : a.absorbDomain = b.absorbDomain) (h2 : a.squeezeDomain = b.squeezeDomain)
    (h3 : a.state = b.state) (h4 : a.round = b.round) (h5 : a.pending = b.pending)
    (h6 : a.squeezeCtr = b.squeezeCtr) (h7 : a.outWords = b.outWords) (h8 : a.outPos = b.outPos) :
    a = b := by
  cases a; cases b; simp only [V7Challenger.mk.injEq] at *; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- 3-query PoW + round flush: flushes `ch`, queries `.whirPow`, absorbs `dPow` and flushes to
produce `(chFlushed, xofPowBlocks)`. -/
noncomputable def qPowFlush (ch : V7Challenger) (nonce : Goldilocks) :
    WhirComp (V7Challenger × (Fin 24 → Digest64)) :=
  (qFlush ch).bind fun (ch1, _) =>
    (qHash .whirPow (powMsg nonce.val ch1.state)).bind fun oyPow =>
      match oyPow with
      | some yPow =>
        (qHash .whirAbsorb (absorbMsg (ch1.round + 1) ch1.state (digest64Bytes (yPow 0)))).bind fun oyAbs =>
          match oyAbs with
          | some yAbs =>
            .pure ({ ch1 with
              state := yAbs 0
              round := ch1.round + 1
              pending := ByteArray.empty
              squeezeCtr := 0
              outWords := #[]
              outPos := 8 }, fun i => yPow i.succ)
          | none => .pure (ch1, fun _ => V7Challenger.zeroDigest)
      | none => .pure (ch1, fun _ => V7Challenger.zeroDigest)

theorem queryBound_qPowFlush (ch : V7Challenger) (nonce : Goldilocks) :
    (qPowFlush ch nonce).QueryBound 3 := by
  delta qPowFlush
  refine ((queryBound_qFlush ch).bind (m := 2) ?_).mono (by omega)
  rintro ⟨ch1, _⟩
  refine ((queryBound_qHash .whirPow (powMsg nonce.val ch1.state)).bind (m := 1) ?_).mono (by omega)
  intro oyPow
  cases oyPow with
  | none => exact queryBound_pure_whir _ 1
  | some yPow =>
    refine queryBound_bind_zero
      (queryBound_qHash .whirAbsorb (absorbMsg (ch1.round + 1) ch1.state (digest64Bytes (yPow 0)))) ?_
    intro oyAbs
    cases oyAbs <;> exact queryBound_pure_whir _ 0

private theorem powDigestWith_eq (H : WhirHashOracle) (ch : V7Challenger) (nonce : Goldilocks) :
    powDigestWith H ch nonce =
      (chFlushWith H ch, H.hashBytes .whirPow (powMsg nonce.val (chFlushWith H ch).state)) := rfl

private theorem powDigestWith_unp_aux {H : WhirHashOracle} {ch tPow : V7Challenger}
    {nonce : Goldilocks} {dPow st d : Digest64}
    (hpowDig : powDigestWith H ch nonce = (tPow, dPow))
    (hst : (chFlushWith H ch).state = st)
    (hd : H.hashBytes .whirPow (powMsg nonce.val st) = d) :
    tPow = chFlushWith H ch ∧ dPow = d := by
  rw [powDigestWith_eq] at hpowDig
  rcases Prod.mk.inj hpowDig with ⟨h1, h2⟩
  exact ⟨h1.symm, h2.symm.trans ((congrArg (fun z => H.hashBytes .whirPow (powMsg nonce.val z)) hst).trans hd)⟩

theorem qPowFlush_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDb D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    let xF := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
    let stF := (H xF) 0
    let xP := powKey nonce.val stF
    let xA := absorb1Key (r + 2) stF ((H xP) 0)
    D xF = some (H xF) ∧ D xP = some (H xP) ∧ D xA = some (H xA) ∧
    tPow = chFlushWith (whirOracleOfDb D) ch ∧ dPow = (H xP) 0 ∧
    (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDb D) t4, fun i => (H xP) i.succ) ∧
    ChMeta (chFlushWith (whirOracleOfDb D) t4) (r + 2) ((H xA) 0) ByteArray.empty := by
  set xF := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
  set stF := (H xF) 0
  set xP := powKey nonce.val stF
  set xA := absorb1Key (r + 2) stF ((H xP) 0)
  delta qPowFlush at hAll ⊢
  obtain ⟨hFl, hRest1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hDF, hRunF, hmF⟩ := qFlush_allInDb hm hne hsz hFl
  rw [hRunF] at hRest1
  obtain ⟨hP, hRest2⟩ := allQueriesInDb_bind.mp hRest1
  rw [hmF.2.2.2.1] at hP
  obtain ⟨hDP, hRunP, hHP⟩ := qHash_allInDb (by decide) (powMsg_size_le nonce.val stF) hP
  have hRunP' : (qHash .whirPow (powMsg nonce.val (chFlushWith (whirOracleOfDb D) ch).state)).run H =
      some (H xP) := by
    rw [hmF.2.2.2.1]; exact hRunP
  rw [hRunP'] at hRest2
  obtain ⟨hA, _⟩ := allQueriesInDb_bind.mp hRest2
  have hr2 : (chFlushWith (whirOracleOfDb D) ch).round + 1 = r + 2 := by
    rw [hmF.2.2.1, add_assoc]; rfl
  rw [hr2, hmF.2.2.2.1] at hA
  obtain ⟨hDA, hRunA, hHA⟩ :=
    qHash_allInDb (by decide) (absorbMsg_digest64_size_le (r + 2) stF ((H xP) 0)) hA
  have hpowUnp : tPow = chFlushWith (whirOracleOfDb D) ch ∧ dPow = (H xP) 0 :=
    powDigestWith_unp_aux (st := stF) (d := (H xP) 0) hpowDig hmF.2.2.2.1 hHP
  have hm4 : ChMeta t4 (r + 1) stF (digest64Bytes ((H xP) 0)) := by
    rw [ht4, hpowUnp.1, hpowUnp.2]
    exact observeDigest64_meta_empty hmF _
  have hneD : (digest64Bytes ((H xP) 0)).size ≠ 0 := by
    rw [digest64Bytes_size]; decide
  have hr11 : r + 1 + 1 = r + 2 := by rw [add_assoc]; rfl
  have hDA' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray
      (absorbMsg (r + 1 + 1) stF (digest64Bytes ((H xP) 0)))
      (absorbMsg_digest64_size_le (r + 1 + 1) stF ((H xP) 0)))) = some (H xA) := by
    have hAux : ∀ r' : UInt64, r' = r + 2 →
        D (.hash .whirAbsorb (BoundedBytes.ofByteArray
          (absorbMsg r' stF (digest64Bytes ((H xP) 0)))
          (absorbMsg_digest64_size_le r' stF ((H xP) 0)))) = some (H xA) := by
      rintro _ rfl; exact hDA
    exact hAux (r + 1 + 1) hr11
  obtain ⟨hm4Fl, _, _, _⟩ := chFlushWith_meta hm4 hneD (absorbMsg_digest64_size_le (r + 1 + 1) stF ((H xP) 0)) hDA'
  rw [hr11] at hm4Fl
  refine ⟨hDF, hDP, hDA, hpowUnp.1, hpowUnp.2, ?_, hm4Fl⟩
  rw [run_bind_whir, hRunF, run_bind_whir, hRunP', run_bind_whir]
  have hRunA' : (qHash .whirAbsorb (absorbMsg ((chFlushWith (whirOracleOfDb D) ch).round + 1)
      (chFlushWith (whirOracleOfDb D) ch).state (digest64Bytes ((H xP) 0)))).run H =
      some (H xA) := by
    rw [hr2, hmF.2.2.2.1]; exact hRunA
  rw [hRunA']
  set cf := chFlushWith (whirOracleOfDb D) ch
  change ({ cf with
      state := (H xA) 0, round := cf.round + 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }, fun (i : Fin 24) => (H xP) i.succ) =
    (chFlushWith (whirOracleOfDb D) t4, fun (i : Fin 24) => (H xP) i.succ)
  refine Prod.ext ?_ rfl
  unfold chFlushWith
  have hbeq4 : (t4.pending.size == 0) = false := by rw [hm4.2.2.2.2]; exact beq_false_of_ne hneD
  rw [hbeq4, ite_eq_right Bool.false_ne_true, hm4.1, hm4.2.2.1, hm4.2.2.2.1, hm4.2.2.2.2]
  dsimp only
  rw [absorbMsg_eq_push, hr11, hHA]
  exact v7Challenger_eq hmF.1 (hmF.2.1.trans hm4.2.1.symm) rfl hr2 rfl rfl rfl rfl

attribute [irreducible] qPowFlush

/-! ## 4. Pruned Binary Merkle Opening `WhirComp` (`prunedOpeningM`) -/

/-- Pure cursor-only prefix of `readAndVerifyPrunedOpeningWith` (0 oracle queries). -/
def parsePrunedOpening (c : TwoCursor) (logLeaves : Nat) (queries : Array Nat)
    (payloadBytes saltBytes : Nat) :
    Option (TwoCursor × Array (Array (Array ByteArray)) × Array ByteArray × Array Digest64) := do
  if queries.isEmpty then none
  else
    let numLeaves := 2 ^ logLeaves
    if !(queries.all (· < numLeaves)) then none
    else
      let uniqueIdx := uniqueSortedIndices queries
      let mut cur := c
      let mut leafEntries : List (Nat × ByteArray) := []
      let mut payloadEntries : List (Nat × ByteArray) := []
      for idx in uniqueIdx do
        let salt ←
          if saltBytes > 0 then
            let (c', s) ← cur.readBackBytes saltBytes
            cur := c'
            some s
          else some ByteArray.empty
        let (c', payload) ← cur.readBackBytes payloadBytes
        cur := c'
        leafEntries := (idx, payload ++ salt) :: leafEntries
        payloadEntries := (idx, payload) :: payloadEntries
      let numSibs := countMissingSiblings logLeaves uniqueIdx
      let mut siblings := Array.mkEmpty numSibs
      for _ in [0:numSibs] do
        let (c', sib) ← cur.readBackDigest64
        cur := c'
        siblings := siblings.push sib
      let mut openedRows : Array (Array (Array ByteArray)) := Array.mkEmpty queries.size
      let mut queryPayloads : Array ByteArray := Array.mkEmpty queries.size
      for q in queries do
        let leafBytes ← lookupBytes leafEntries q
        let payload ← lookupBytes payloadEntries q
        openedRows := openedRows.push #[#[leafBytes]]
        queryPayloads := queryPayloads.push payload
      some (cur, openedRows, queryPayloads, siblings)

theorem readAndVerifyPrunedOpeningWith_eq_parse {H : WhirHashOracle} {c c' : TwoCursor}
    {root : Digest64} {logLeaves payloadBytes saltBytes : Nat}
    {queries : Array Nat} {leafDom : Blake2bDomain} {payloads : Array ByteArray}
    (h : readAndVerifyPrunedOpeningWith H c root logLeaves queries payloadBytes saltBytes leafDom =
      some (c', payloads)) :
    ∃ (openedRows : Array (Array (Array ByteArray))) (siblings : Array Digest64),
      parsePrunedOpening c logLeaves queries payloadBytes saltBytes =
        some (c', openedRows, payloads, siblings) ∧
      (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
        #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true := by
  delta readAndVerifyPrunedOpeningWith at h; dsimp only at h
  delta parsePrunedOpening; dsimp only
  by_cases hemp : queries.isEmpty = true
  · simp [hemp] at h
  · have hempf : queries.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hall : queries.all (· < 2 ^ logLeaves) = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, leafEntries, payloadEntries⟩, h1, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur2, siblings⟩, h2, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨openedRows, queryPayloads⟩, h3, h⟩
      by_cases hvm : (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
          #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true
      · simp only [hvm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨openedRows, siblings, ?_, hvm⟩
        dsimp only at h2 h3
        change Option.bind _ _ = _
        rw [h1, Option.bind_some]
        change Option.bind _ _ = _
        rw [h2, Option.bind_some]
        change Option.bind _ _ = _
        rw [h3, Option.bind_some]
      · simp [hvm] at h
    · have hallf := Bool.eq_false_iff.mpr hall; simp [hallf] at h

theorem parsePrunedOpening_props {c c' : TwoCursor}
    {logLeaves payloadBytes saltBytes : Nat} {queries : Array Nat}
    {openedRows : Array (Array (Array ByteArray))} {payloads : Array ByteArray}
    {siblings : Array Digest64}
    (h : parsePrunedOpening c logLeaves queries payloadBytes saltBytes =
      some (c', openedRows, payloads, siblings)) :
    (∀ i (hi : i < queries.size), queries[i]'hi < 2 ^ logLeaves) ∧
    openedRows.size = queries.size ∧
    payloads.size = queries.size ∧
    ∀ i (_hi : i < queries.size),
      ∃ (leafBytes salt : ByteArray),
        openedRows[i]? = some #[#[leafBytes]] ∧
        leafBytes = payloads[i]! ++ salt ∧
        payloads[i]!.size = payloadBytes ∧
        salt.size = saltBytes := by
  delta parsePrunedOpening at h; dsimp only at h
  by_cases hemp : queries.isEmpty = true
  · simp [hemp] at h
  · have hempf : queries.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hall : queries.all (· < 2 ^ logLeaves) = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hltAll : ∀ i (hi : i < queries.size), queries[i]'hi < 2 ^ logLeaves :=
        fun i hi => of_decide_eq_true (Array.all_eq_true.mp hall i hi)
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨cur1, leafEntries, payloadEntries⟩, hleafFor, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨cur2, sibs⟩, hsibFor, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨⟨oRows, qPayloads⟩, hqFor, hret⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hret
      have hleafInv : ∀ (xs : List Nat) (st0 st1 : TwoCursor × List (Nat × ByteArray) × List (Nat × ByteArray)),
          (∀ idx lf, lookupBytes st0.2.1 idx = some lf →
            ∃ pl salt, lookupBytes st0.2.2 idx = some pl ∧ lf = pl ++ salt ∧
              pl.size = payloadBytes ∧ salt.size = saltBytes) →
          forIn (m := Option) xs st0 (fun idx s => do
            let (cur, lE, pE) := s
            let (cur', salt) ←
              if saltBytes > 0 then
                do let (c', s') ← cur.readBackBytes saltBytes; some (c', s')
              else some (cur, ByteArray.empty)
            let (cur'', payload) ← cur'.readBackBytes payloadBytes
            pure (ForInStep.yield (cur'', (idx, payload ++ salt) :: lE, (idx, payload) :: pE))) = some st1 →
          ∀ idx lf, lookupBytes st1.2.1 idx = some lf →
            ∃ pl salt, lookupBytes st1.2.2 idx = some pl ∧ lf = pl ++ salt ∧
              pl.size = payloadBytes ∧ salt.size = saltBytes := by
        intro xs
        induction xs with
        | nil =>
          intro st0 st1 h0 hf
          simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hf
          subst hf; exact h0
        | cons idx tl ih =>
          intro st0 st1 h0 hf
          simp only [List.forIn_cons] at hf
          rcases st0 with ⟨cur0, lE0, pE0⟩
          have hstep : ∃ (salt payload : ByteArray) (curP : TwoCursor),
              salt.size = saltBytes ∧ payload.size = payloadBytes ∧
              forIn (m := Option) tl (curP, (idx, payload ++ salt) :: lE0, (idx, payload) :: pE0)
                (fun idx s => do
                  let (cur, lE, pE) := s
                  let (cur', salt) ←
                    if saltBytes > 0 then
                      do let (c', s') ← cur.readBackBytes saltBytes; some (c', s')
                    else some (cur, ByteArray.empty)
                  let (cur'', payload) ← cur'.readBackBytes payloadBytes
                  pure (ForInStep.yield (cur'', (idx, payload ++ salt) :: lE, (idx, payload) :: pE))) = some st1 := by
            rcases Option.bind_eq_some_iff.mp hf with ⟨step, hstepM, htail⟩
            by_cases hs : saltBytes > 0
            · simp only [hs, ↓reduceIte] at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨⟨curS, salt⟩, hrbS, hstepM⟩
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨salt', hs', hstepM⟩
              injection hs' with hsEq; subst hsEq
              dsimp only at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨⟨curP, payload⟩, hrbP, hstepM⟩
              simp only [Option.pure_def, Option.some.injEq] at hstepM
              subst hstepM; dsimp only at htail
              have hsSz : salt.size = saltBytes := by
                obtain ⟨h1, h2, _, _, _, rfl⟩ := readBackBytes_cursor_eq hrbS
                simp [ByteArray.size_extract]; omega
              have hpSz : payload.size = payloadBytes := by
                obtain ⟨h1, h2, _, _, _, rfl⟩ := readBackBytes_cursor_eq hrbP
                simp [ByteArray.size_extract]; omega
              exact ⟨salt, payload, curP, hsSz, hpSz, htail⟩
            · have hs0 : saltBytes = 0 := by omega
              simp only [hs, ↓reduceIte] at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨salt', hs', hstepM⟩
              injection hs' with hsEq; subst hsEq
              dsimp only at hstepM
              rcases Option.bind_eq_some_iff.mp hstepM with ⟨⟨curP, payload⟩, hrbP, hstepM⟩
              simp only [Option.pure_def, Option.some.injEq] at hstepM
              subst hstepM; dsimp only at htail
              have hpSz : payload.size = payloadBytes := by
                obtain ⟨h1, h2, _, _, _, rfl⟩ := readBackBytes_cursor_eq hrbP
                simp [ByteArray.size_extract]; omega
              exact ⟨ByteArray.empty, payload, curP, by simp [hs0], hpSz, htail⟩
          obtain ⟨salt, payload, curP, hsSz, hpSz, hf'⟩ := hstep
          refine ih _ st1 ?_ hf'
          intro k lf hlk
          unfold lookupBytes at hlk
          by_cases hk : (idx == k) = true
          · simp only [hk, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
            exact ⟨payload, salt, by simp [lookupBytes, hk], rfl, hpSz, hsSz⟩
          · have hkf : (idx == k) = false := Bool.eq_false_iff.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hlk
            obtain ⟨pl, s', hpl, hlfEq, hpS, hsS⟩ := h0 k lf hlk
            exact ⟨pl, s', by simp [lookupBytes, hkf, hpl], hlfEq, hpS, hsS⟩
      have hqInv : ∀ (qs : List Nat) (or0 or1 : Array (Array (Array ByteArray)))
          (qp0 qp1 : Array ByteArray),
          or0.size = qp0.size →
          (∀ i (hi : i < or0.size), ∃ lf salt, or0[i]? = some #[#[lf]] ∧
            lf = qp0[i]! ++ salt ∧ qp0[i]!.size = payloadBytes ∧ salt.size = saltBytes) →
          forIn (m := Option) qs (or0, qp0) (fun q s => do
            let lf ← lookupBytes leafEntries q
            let pl ← lookupBytes payloadEntries q
            pure (ForInStep.yield (s.1.push #[#[lf]], s.2.push pl))) = some (or1, qp1) →
          or1.size = or0.size + qs.length ∧ qp1.size = qp0.size + qs.length ∧
          ∀ i (hi : i < or1.size), ∃ lf salt, or1[i]? = some #[#[lf]] ∧
            lf = qp1[i]! ++ salt ∧ qp1[i]!.size = payloadBytes ∧ salt.size = saltBytes := by
        intro qs
        induction qs with
        | nil =>
          intro or0 or1 qp0 qp1 _ h0 hf
          simp only [List.forIn_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf; exact ⟨by simp, by simp, h0⟩
        | cons q tl ih =>
          intro or0 or1 qp0 qp1 hsz0 h0 hf
          simp only [List.forIn_cons] at hf
          rcases Option.bind_eq_some_iff.mp hf with ⟨step, hstepM, htail⟩
          rcases Option.bind_eq_some_iff.mp hstepM with ⟨lf, hlf, hstepM⟩
          rcases Option.bind_eq_some_iff.mp hstepM with ⟨pl, hpl, hstepM⟩
          simp only [Option.pure_def, Option.some.injEq] at hstepM
          subst hstepM; dsimp only at htail
          obtain ⟨pl', salt, hpl', hlfEq, hpSz, hsSz⟩ := hleafInv (uniqueSortedIndices queries)
            (c, [], []) (cur1, leafEntries, payloadEntries)
            (fun _ _ h => by simp [lookupBytes] at h) hleafFor q lf hlf
          have hplEq : pl = pl' := Option.some.inj (hpl.symm.trans hpl'); subst hplEq
          obtain ⟨hs1, hs2, hall1⟩ := ih (or0.push #[#[lf]]) or1 (qp0.push pl) qp1
            (by simp [hsz0]) (fun i hi => by
              by_cases hlt : i < or0.size
              · obtain ⟨lf', s', hor', heq', hp', hs'⟩ := h0 i hlt
                have hget : (qp0.push pl)[i]! = qp0[i]! := by
                  rw [getElem!_pos (qp0.push pl) i (by simp; omega),
                    Array.getElem_push_lt (by omega), ← getElem!_pos qp0 i (by omega)]
                have horPush : (or0.push #[#[lf]])[i]? = some #[#[lf']] := by
                  rw [Array.getElem?_push_lt hlt]
                  rw [Array.getElem?_eq_getElem hlt] at hor'; exact hor'
                exact ⟨lf', s', horPush, by rw [hget]; exact heq', by rw [hget]; exact hp', hs'⟩
              · have hiEq : i = or0.size := by simp at hi; omega
                subst hiEq
                have hget : (qp0.push pl)[or0.size]! = pl := by
                  rw [getElem!_pos (qp0.push pl) or0.size (by simp; omega)]
                  have hidx : (qp0.push pl)[or0.size]'(by simp; omega) =
                      (qp0.push pl)[qp0.size]'(by simp) := by congr 1
                  rw [hidx, Array.getElem_push_eq]
                exact ⟨lf, salt, by simp, by rw [hget]; exact hlfEq,
                  by rw [hget]; exact hpSz, hsSz⟩) htail
          exact ⟨by simp [hs1]; omega, by simp [hs2]; omega, hall1⟩
      rw [← Array.forIn_toList] at hqFor
      obtain ⟨horSz, hqpSz, hrowProps⟩ := hqInv queries.toList
        (Array.mkEmpty queries.size) oRows (Array.mkEmpty queries.size) qPayloads
        (by simp) (fun i hi => by simp at hi) hqFor
      simp only [Array.mkEmpty_eq, Array.size_empty, zero_add, Array.length_toList] at horSz hqpSz
      exact ⟨hltAll, horSz, hqpSz, fun i hi => hrowProps i (by omega)⟩
    · have hallf := Bool.eq_false_iff.mpr hall; simp [hallf] at h

/-- Monadic leaf-hashing frontier mirroring `Pruned.leaves` for a single matrix (`dims = #[{1, top}]`). -/
noncomputable def prunedLeavesM (leafDom : Blake2bDomain) :
    List (Nat × List (Array ByteArray)) → WhirComp (List (Pruned.Node ByteArray Digest64))
  | [] => .pure []
  | (idx, rows) :: rest =>
    let leaf := (rows.headD #[]).getD 0 ByteArray.empty
    (qHash leafDom leaf).bind fun oy =>
      (prunedLeavesM leafDom rest).bind fun nodes =>
        let dig := match oy with | some y => y 0 | none => whirFallbackDigest
        .pure ({ index := idx, digest := dig, rows := rows, below := [(idx, [])] } :: nodes)

theorem queryBound_prunedLeavesM (leafDom : Blake2bDomain) :
    ∀ l : List (Nat × List (Array ByteArray)), (prunedLeavesM leafDom l).QueryBound l.length
  | [] => queryBound_pure_whir _ 0
  | (_, _) :: rest => by
    unfold prunedLeavesM
    rw [List.length_cons, Nat.add_comm]
    exact (queryBound_qHash _ _).bind fun _ =>
      queryBound_bind_zero (queryBound_prunedLeavesM leafDom rest) fun _ => queryBound_pure_whir _ 0

theorem prunedLeavesM_length (leafDom : Blake2bDomain) (H : WhirQromX → WhirQromY) :
    ∀ l : List (Nat × List (Array ByteArray)),
      ((prunedLeavesM leafDom l).run H).length = l.length
  | [] => rfl
  | (_, _) :: rest => by
    unfold prunedLeavesM
    rw [run_bind_whir, run_bind_whir]
    simp [prunedLeavesM_length leafDom H rest]

/-- Monadic single-level pruned ascend mirroring `Pruned.ascend` when `h < top` (`Merkle.inject = id`). -/
def prunedAscendM :
    List (Pruned.Node ByteArray Digest64) → List Digest64 →
    WhirComp (Option (List (Pruned.Node ByteArray Digest64) × List Digest64))
  | [], supplied => .pure (some ([], supplied))
  | [_node], [] => .pure none
  | [node], sibling :: supplied =>
    let (l, r) := if node.index % 2 = 0 then (node.digest, sibling) else (sibling, node.digest)
    (qCompress .whirNode l r).bind fun parDig =>
      .pure (some ([{
        index := node.index / 2, digest := parDig, rows := node.rows,
        below := Pruned.addSibling sibling node.below }], supplied))
  | node :: next :: rest, supplied =>
    if node.index / 2 = next.index / 2 then
      (prunedAscendM rest supplied).bind fun o =>
        match o with
        | none => .pure none
        | some (parents, sup') =>
          let (l, r) := if node.index % 2 = 0 then (node.digest, next.digest) else (next.digest, node.digest)
          (qCompress .whirNode l r).bind fun parDig =>
            let below := Pruned.addSibling node.digest next.below
            .pure (some ({
              index := node.index / 2, digest := parDig, rows := node.rows,
              below := Pruned.addSibling next.digest node.below ++ below } :: parents, sup'))
    else
      match supplied with
      | [] => .pure none
      | sibling :: supplied' =>
        (prunedAscendM (next :: rest) supplied').bind fun o =>
          match o with
          | none => .pure none
          | some (parents, sup') =>
            let (l, r) := if node.index % 2 = 0 then (node.digest, sibling) else (sibling, node.digest)
            (qCompress .whirNode l r).bind fun parDig =>
              .pure (some ({
                index := node.index / 2, digest := parDig, rows := node.rows,
                below := Pruned.addSibling sibling node.below } :: parents, sup'))

theorem queryBound_prunedAscendM :
    ∀ (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      (prunedAscendM nodes supplied).QueryBound nodes.length
  | [], _ => queryBound_pure_whir _ 0
  | [_], [] => queryBound_pure_whir _ 1
  | [_], _ :: _ => queryBound_bind_zero (queryBound_qCompress _ _ _) fun _ => queryBound_pure_whir _ 0
  | node :: next :: rest, supplied => by
    unfold prunedAscendM; dsimp only
    by_cases heq : node.index / 2 = next.index / 2
    · rw [ite_eq_left heq]
      refine ((queryBound_prunedAscendM rest supplied).bind (m := 1) ?_).mono
        (by simp only [List.length_cons]; omega)
      intro o
      cases o with
      | none => exact queryBound_pure_whir _ 1
      | some p => exact queryBound_bind_zero (queryBound_qCompress _ _ _) fun _ => queryBound_pure_whir _ 0
    · rw [ite_eq_right heq]
      cases supplied with
      | nil => exact queryBound_pure_whir _ _
      | cons sib sup' =>
        refine ((queryBound_prunedAscendM (next :: rest) sup').bind (m := 1) ?_).mono
          (by simp only [List.length_cons]; omega)
        intro o
        cases o with
        | none => exact queryBound_pure_whir _ 1
        | some p => exact queryBound_bind_zero (queryBound_qCompress _ _ _) fun _ => queryBound_pure_whir _ 0

theorem prunedAscendM_length_le (H : WhirQromX → WhirQromY) :
    ∀ (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64)
      (parents : List (Pruned.Node ByteArray Digest64)) (sup' : List Digest64),
      (prunedAscendM nodes supplied).run H = some (parents, sup') →
      parents.length ≤ nodes.length
  | [], _, parents, _, h => by simp [prunedAscendM] at h; rw [← h.1]
  | [_], [], _, _, h => by simp [prunedAscendM] at h
  | [_], _ :: _, parents, _, h => by
    unfold prunedAscendM at h; rw [run_bind_whir] at h
    injection h with heq; rw [← (Prod.mk.inj heq).1]; exact le_rfl
  | node :: next :: rest, supplied, parents, sup', h => by
    unfold prunedAscendM at h; dsimp only at h
    by_cases heq : node.index / 2 = next.index / 2
    · rw [ite_eq_left heq, run_bind_whir] at h
      cases ho : (prunedAscendM rest supplied).run H with
      | none => rw [ho] at h; cases h
      | some p =>
        rw [ho] at h; dsimp only at h; rw [run_bind_whir] at h
        injection h with hEq; rw [← (Prod.mk.inj hEq).1]
        have hle := prunedAscendM_length_le H rest supplied p.1 p.2 ho
        simp; omega
    · rw [ite_eq_right heq] at h
      cases supplied with
      | nil => simp at h
      | cons sib sup0 =>
        dsimp only at h; rw [run_bind_whir] at h
        cases ho : (prunedAscendM (next :: rest) sup0).run H with
        | none => rw [ho] at h; cases h
        | some p =>
          rw [ho] at h; dsimp only at h; rw [run_bind_whir] at h
          injection h with hEq; rw [← (Prod.mk.inj hEq).1]
          have hle := prunedAscendM_length_le H (next :: rest) sup0 p.1 p.2 ho
          simp at hle ⊢; omega

/-- Monadic full pruned walk mirroring `Pruned.walk`. -/
def prunedWalkM :
    Nat → List (Pruned.Node ByteArray Digest64) → List Digest64 →
    WhirComp (Option (List (Pruned.Node ByteArray Digest64) × List Digest64))
  | 0, nodes, supplied => .pure (some (nodes, supplied))
  | h + 1, nodes, supplied =>
    (prunedAscendM nodes supplied).bind fun o =>
      match o with
      | none => .pure none
      | some (parents, sup') =>
        if parents.length ≤ nodes.length then
          prunedWalkM h parents sup'
        else
          .pure none

theorem queryBound_prunedWalkM :
    ∀ (h : Nat) (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      (prunedWalkM h nodes supplied).QueryBound (h * nodes.length)
  | 0, nodes, supplied => queryBound_pure_whir (some (nodes, supplied)) 0
  | h + 1, nodes, supplied => by
    unfold prunedWalkM
    refine ((queryBound_prunedAscendM nodes supplied).bind (m := h * nodes.length) ?_).mono
      (by rw [Nat.succ_mul, Nat.add_comm])
    intro o
    cases o with
    | none => exact queryBound_pure_whir _ (h * nodes.length)
    | some p =>
      dsimp only
      by_cases hle : p.1.length ≤ nodes.length
      · rw [ite_eq_left hle]
        exact (queryBound_prunedWalkM h p.1 p.2).mono (Nat.mul_le_mul_left h hle)
      · rw [ite_eq_right hle]
        exact queryBound_pure_whir _ (h * nodes.length)

/-- Monadic climb querying every `.compress .whirNode` pair along a path (capped at `logLeaves`). -/
def climbM (idx : Nat) (dig : Digest64) : List Digest64 → WhirComp Digest64
  | [] => .pure dig
  | sib :: rest =>
    let (l, r) := if idx % 2 = 0 then (dig, sib) else (sib, dig)
    (qCompress .whirNode l r).bind fun nextDig => climbM (idx / 2) nextDig rest

theorem queryBound_climbM (idx : Nat) (dig : Digest64) :
    ∀ path : List Digest64, (climbM idx dig path).QueryBound path.length
  | [] => queryBound_pure_whir _ 0
  | _ :: rest => by
    unfold climbM
    rw [List.length_cons, Nat.add_comm]
    exact (queryBound_qCompress _ _ _).bind fun d => queryBound_climbM (idx / 2) d rest

theorem climbM_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY} :
    ∀ (path : List Digest64) (idx : Nat) (dig : Digest64),
      AllQueriesInDb H D (climbM idx dig path) →
      ∀ p ∈ whirClimbPairs (whirOracleOfDb D) idx dig path,
        (D (.compress .whirNode p.1 p.2)).isSome
  | [], _, _, _, _, hp => by simp [whirClimbPairs] at hp
  | sib :: rest, idx, dig, hAll, p, hp => by
    unfold climbM at hAll
    unfold whirClimbPairs at hp
    by_cases hmod : idx % 2 = 0
    · rw [ite_eq_left hmod] at hAll hp; dsimp only at hAll hp
      obtain ⟨hC, hRest⟩ := allQueriesInDb_bind.mp hAll
      obtain ⟨hD, hrun, hH⟩ := qCompress_allInDb hC
      rw [hrun, ← hH] at hRest
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hD]; rfl
      · exact climbM_allInDb rest (idx / 2) _ hRest p hmem
    · rw [ite_eq_right hmod] at hAll hp; dsimp only at hAll hp
      obtain ⟨hC, hRest⟩ := allQueriesInDb_bind.mp hAll
      obtain ⟨hD, hrun, hH⟩ := qCompress_allInDb hC
      rw [hrun, ← hH] at hRest
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hD]; rfl
      · exact climbM_allInDb rest (idx / 2) _ hRest p hmem

/-- Monadic verification pass querying every opened leaf hash and every climbed Merkle node pair. -/
noncomputable def verifyOpeningsM (leafDom : Blake2bDomain) (logLeaves : Nat) :
    List (Nat × Array (Array ByteArray) × List Digest64) → WhirComp Unit
  | [] => .pure ()
  | (idx, row, path) :: rest =>
    let leaf := (row.getD 0 #[]).getD 0 ByteArray.empty
    (qHash leafDom leaf).bind fun oy =>
      let dig := match oy with | some y => y 0 | none => whirFallbackDigest
      (climbM idx dig (path.take logLeaves)).bind fun _ =>
        verifyOpeningsM leafDom logLeaves rest

theorem queryBound_verifyOpeningsM (leafDom : Blake2bDomain) (logLeaves : Nat) :
    ∀ xs : List (Nat × Array (Array ByteArray) × List Digest64),
      (verifyOpeningsM leafDom logLeaves xs).QueryBound (xs.length * (1 + logLeaves))
  | [] => queryBound_pure_whir () 0
  | (idx, row, path) :: rest => by
    unfold verifyOpeningsM
    refine ((queryBound_qHash leafDom ((row.getD 0 #[]).getD 0 ByteArray.empty)).bind
      (m := logLeaves + rest.length * (1 + logLeaves)) ?_).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega)
    intro oy
    exact ((queryBound_climbM idx _ (path.take logLeaves)).mono (List.length_take_le _ _)).bind
      fun _ => queryBound_verifyOpeningsM leafDom logLeaves rest

/-- Full monadic pruned binary Merkle opening query pass (`QueryBound (queries.size * (2 * logLeaves + 2))`). -/
noncomputable def prunedOpeningM (leafDom : Blake2bDomain) (logLeaves : Nat)
    (queries : Array Nat) (openedRows : Array (Array (Array ByteArray)))
    (siblings : Array Digest64) : WhirComp Unit :=
  if _hsz : openedRows.size = queries.size then
    let qs := queries.toList.zip (openedRows.toList.map (·.toList))
    let ascending := qs.mergeSort fun a b => a.1 ≤ b.1
    let uniq := ascending.eraseRepsBy fun a b => a.1 == b.1
    if _hlen : uniq.length ≤ queries.size then
      (prunedLeavesM leafDom uniq).bind fun nodes =>
        if _hnl : nodes.length ≤ queries.size then
          (prunedWalkM logLeaves nodes siblings.toList).bind fun o =>
            match o with
            | none => .pure ()
            | some (rootNodes, []) =>
              let found := rootNodes.flatMap (·.below)
              match queries.mapM fun index => (found.lookup index).map List.reverse with
              | none => .pure ()
              | some paths =>
                let triples := queries.toList.zip (openedRows.toList.zip paths.toList)
                verifyOpeningsM leafDom logLeaves
                  (triples.map fun (idx, (r, p)) => (idx, r, p))
            | some (_, _ :: _) => .pure ()
        else .pure ()
    else .pure ()
  else .pure ()

theorem queryBound_prunedOpeningM (leafDom : Blake2bDomain) (logLeaves : Nat)
    (queries : Array Nat) (openedRows : Array (Array (Array ByteArray)))
    (siblings : Array Digest64) :
    (prunedOpeningM leafDom logLeaves queries openedRows siblings).QueryBound
      (queries.size * (2 * logLeaves + 2)) := by
  delta prunedOpeningM; dsimp only
  by_cases hsz : openedRows.size = queries.size
  · rw [dite_eq_left hsz]
    set qs := queries.toList.zip (openedRows.toList.map (·.toList))
    set uniq := (qs.mergeSort fun a b => a.1 ≤ b.1).eraseRepsBy fun a b => a.1 == b.1
    by_cases hlen : uniq.length ≤ queries.size
    · rw [dite_eq_left hlen]
      refine (((queryBound_prunedLeavesM leafDom uniq).mono hlen).bind
        (m := logLeaves * queries.size + queries.size * (1 + logLeaves)) ?_).mono (by
          have : queries.size + (logLeaves * queries.size + queries.size * (1 + logLeaves)) =
              queries.size * (2 * logLeaves + 2) := by ring
          omega)
      intro nodes
      by_cases hnl : nodes.length ≤ queries.size
      · rw [dite_eq_left hnl]
        refine ((queryBound_prunedWalkM logLeaves nodes siblings.toList).mono
          (Nat.mul_le_mul_left logLeaves hnl)).bind (m := queries.size * (1 + logLeaves)) ?_
        intro o
        cases o with
        | none => exact queryBound_pure_whir () _
        | some p =>
          rcases p with ⟨rn, rem⟩
          cases rem with
          | cons _ _ => exact queryBound_pure_whir () _
          | nil =>
            dsimp only
            cases hm : queries.mapM (fun index => ((rn.flatMap (·.below)).lookup index).map List.reverse) with
            | none => exact queryBound_pure_whir () _
            | some paths =>
              have htr : ((queries.toList.zip (openedRows.toList.zip paths.toList)).map
                  fun (idx, (r, p)) => (idx, r, p)).length ≤ queries.size := by
                simp [List.length_zip, Array.length_toList]
              exact (queryBound_verifyOpeningsM leafDom logLeaves _).mono
                (Nat.mul_le_mul_right _ htr)
      · rw [dite_eq_right hnl]; exact queryBound_pure_whir () _
    · rw [dite_eq_right hlen]; exact queryBound_pure_whir () _
  · rw [dite_eq_right hsz]; exact queryBound_pure_whir () _

private theorem eraseRepsBy_loop_length_le {α : Type*} (beq : α → α → Bool) :
    ∀ (a : α) (xs acc : List α),
      (List.eraseRepsBy.loop beq a xs acc).length ≤ xs.length + acc.length + 1
  | _, [], acc => by simp [List.eraseRepsBy.loop]
  | a, b :: xs, acc => by
    unfold List.eraseRepsBy.loop
    cases beq a b with
    | true =>
      have ih := eraseRepsBy_loop_length_le beq a xs acc
      simp only [List.length_cons]; omega
    | false =>
      have ih := eraseRepsBy_loop_length_le beq b xs (a :: acc)
      simp only [List.length_cons] at ih ⊢; omega

private theorem eraseRepsBy_length_le {α : Type*} (beq : α → α → Bool) :
    ∀ (xs : List α), (xs.eraseRepsBy beq).length ≤ xs.length
  | [] => by simp [List.eraseRepsBy]
  | a :: xs => by
    have h := eraseRepsBy_loop_length_le beq a xs []
    simpa [List.eraseRepsBy] using h

private theorem mem_eraseRepsBy_loop {α : Type*} (beq : α → α → Bool) :
    ∀ (a : α) (xs acc : List α) (x : α),
      x ∈ List.eraseRepsBy.loop beq a xs acc → x = a ∨ x ∈ xs ∨ x ∈ acc
  | a, [], acc, x, hx => by
    simp only [List.eraseRepsBy.loop, List.mem_reverse, List.mem_cons] at hx
    rcases hx with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  | a, b :: xs, acc, x, hx => by
    unfold List.eraseRepsBy.loop at hx
    cases hbeq : beq a b with
    | true =>
      rw [hbeq] at hx
      rcases mem_eraseRepsBy_loop beq a xs acc x hx with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      · exact Or.inr (Or.inr h2)
    | false =>
      rw [hbeq] at hx
      rcases mem_eraseRepsBy_loop beq b xs (a :: acc) x hx with rfl | h1 | h2
      · exact Or.inr (Or.inl List.mem_cons_self)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h3)

private theorem mem_of_mem_eraseRepsBy {α : Type*} (beq : α → α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ xs.eraseRepsBy beq → x ∈ xs
  | [], _, hx => by simp [List.eraseRepsBy] at hx
  | a :: xs, x, hx => by
    rcases mem_eraseRepsBy_loop beq a xs [] x hx with rfl | h1 | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h1
    · cases h2

private theorem prunedLeavesM_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze) (top : Nat) :
    ∀ (l : List (Nat × List (Array ByteArray))),
      (∀ p ∈ l, ∃ lf : ByteArray, p.2 = [#[lf]] ∧ lf.size ≤ whirMaxHashBytes) →
      AllQueriesInDb H D (prunedLeavesM leafDom l) →
      (prunedLeavesM leafDom l).run H =
        l.map fun p =>
          { index := p.1, rows := p.2,
            digest := Merkle.groupDigest (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
              [{ width := 1, logHeight := top }] p.2 top,
            below := [(p.1, [])] }
  | [], _, _ => rfl
  | (idx, rows) :: rest, hmem, hAll => by
    obtain ⟨lf, hrows, hsz⟩ := hmem (idx, rows) List.mem_cons_self
    subst hrows
    unfold prunedLeavesM at hAll ⊢
    have hlf : ([#[lf]].headD #[]).getD 0 ByteArray.empty = lf := rfl
    rw [hlf] at hAll ⊢
    obtain ⟨h1, h2⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hD, hrun, hH⟩ := qHash_allInDb hdom hsz h1
    rw [hrun] at h2
    rw [run_bind_whir, hrun]
    obtain ⟨hRest, _⟩ := allQueriesInDb_bind.mp h2
    rw [run_bind_whir, prunedLeavesM_allInDb hdom top rest
      (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) hRest]
    have hget : ([lf] ++ []).toArray.getD 0 ByteArray.empty = lf := rfl
    simp only [OracleComp.run_pure, List.map_cons, Merkle.groupDigest, Merkle.groupRows,
      whirMerkleHasherWith, ↓reduceIte, hget, hH]

private theorem prunedAscendM_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {leafDom : Blake2bDomain} {top h : Nat} (hlt : h < top) :
    ∀ (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      AllQueriesInDb H D (prunedAscendM nodes supplied) →
      (prunedAscendM nodes supplied).run H =
        Pruned.ascend (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
          [{ width := 1, logHeight := top }] h nodes supplied
  | [], _, _ => by simp [prunedAscendM, Pruned.ascend]
  | [node], [], _ => by
    simp [prunedAscendM, Pruned.ascend]
  | [node], sib :: sup, hAll => by
    have hhf : Merkle.hasHeight [{ width := 1, logHeight := top }] h = false := by
      simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
    unfold prunedAscendM at hAll ⊢
    by_cases hmod : node.index % 2 = 0
    · rw [ite_eq_left hmod] at hAll ⊢; dsimp only at hAll ⊢
      obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hAll
      rw [run_bind_whir]
      obtain ⟨_, hrun, hH⟩ := qCompress_allInDb hC
      rw [hrun]
      simp [Pruned.ascend, Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
        whirMerkleHasherWith, hmod, hH]
    · rw [ite_eq_right hmod] at hAll ⊢; dsimp only at hAll ⊢
      obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hAll
      rw [run_bind_whir]
      obtain ⟨_, hrun, hH⟩ := qCompress_allInDb hC
      rw [hrun]
      simp [Pruned.ascend, Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
        whirMerkleHasherWith, hmod, hH]
  | node :: next :: rest, supplied, hAll => by
    have hhf : Merkle.hasHeight [{ width := 1, logHeight := top }] h = false := by
      simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
    unfold prunedAscendM at hAll ⊢; dsimp only at hAll ⊢
    by_cases heq : node.index / 2 = next.index / 2
    · rw [ite_eq_left heq] at hAll ⊢
      obtain ⟨hRec, hCont⟩ := allQueriesInDb_bind.mp hAll
      have hIh := prunedAscendM_allInDb (leafDom := leafDom) hlt rest supplied hRec
      rw [run_bind_whir]
      unfold Pruned.ascend; dsimp only
      rw [ite_eq_left heq, ← hIh]
      cases ho : (prunedAscendM rest supplied).run H with
      | none => rfl
      | some p =>
        rw [ho] at hCont; dsimp only at hCont ⊢
        by_cases hmod : node.index % 2 = 0
        · rw [ite_eq_left hmod] at hCont ⊢; dsimp only at hCont ⊢
          obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
          rw [run_bind_whir]
          obtain ⟨_, hrun, hH⟩ := qCompress_allInDb hC
          rw [hrun]
          simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
            whirMerkleHasherWith, hmod, hH]
        · rw [ite_eq_right hmod] at hCont ⊢; dsimp only at hCont ⊢
          obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
          rw [run_bind_whir]
          obtain ⟨_, hrun, hH⟩ := qCompress_allInDb hC
          rw [hrun]
          simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
            whirMerkleHasherWith, hmod, hH]
    · rw [ite_eq_right heq] at hAll ⊢
      unfold Pruned.ascend; dsimp only; rw [ite_eq_right heq]
      cases supplied with
      | nil => rfl
      | cons sib sup' =>
        dsimp only at hAll ⊢
        obtain ⟨hRec, hCont⟩ := allQueriesInDb_bind.mp hAll
        have hIh := prunedAscendM_allInDb (leafDom := leafDom) hlt (next :: rest) sup' hRec
        rw [run_bind_whir, ← hIh]
        cases ho : (prunedAscendM (next :: rest) sup').run H with
        | none => rfl
        | some p =>
          rw [ho] at hCont; dsimp only at hCont ⊢
          by_cases hmod : node.index % 2 = 0
          · rw [ite_eq_left hmod] at hCont ⊢; dsimp only at hCont ⊢
            obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
            rw [run_bind_whir]
            obtain ⟨_, hrun, hH⟩ := qCompress_allInDb hC
            rw [hrun]
            simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
              whirMerkleHasherWith, hmod, hH]
          · rw [ite_eq_right hmod] at hCont ⊢; dsimp only at hCont ⊢
            obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
            rw [run_bind_whir]
            obtain ⟨_, hrun, hH⟩ := qCompress_allInDb hC
            rw [hrun]
            simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
              whirMerkleHasherWith, hmod, hH]

private theorem prunedWalkM_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {leafDom : Blake2bDomain} {top : Nat} :
    ∀ (h : Nat) (_hle : h ≤ top) (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      AllQueriesInDb H D (prunedWalkM h nodes supplied) →
      (prunedWalkM h nodes supplied).run H =
        Pruned.walk (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
          [{ width := 1, logHeight := top }] h nodes supplied
  | 0, _, _, _, _ => rfl
  | h + 1, hle, nodes, supplied, hAll => by
    unfold prunedWalkM at hAll ⊢
    obtain ⟨hA, hCont⟩ := allQueriesInDb_bind.mp hAll
    have hAeq := prunedAscendM_allInDb (leafDom := leafDom) (by omega : h < top) nodes supplied hA
    rw [run_bind_whir]
    unfold Pruned.walk; rw [← hAeq]
    cases ho : (prunedAscendM nodes supplied).run H with
    | none => rfl
    | some p =>
      rw [ho] at hCont; dsimp only at hCont ⊢
      have hlen := prunedAscendM_length_le H nodes supplied p.1 p.2 ho
      rw [ite_eq_left hlen] at hCont ⊢
      exact prunedWalkM_allInDb h (by omega) p.1 p.2 hCont

private theorem verifyOpeningsM_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze) (logLeaves : Nat) :
    ∀ (xs : List (Nat × Array (Array ByteArray) × List Digest64)),
      AllQueriesInDb H D (verifyOpeningsM leafDom logLeaves xs) →
      ∀ t ∈ xs, ∀ (lf : ByteArray) (hsz : lf.size ≤ whirMaxHashBytes),
        t.2.1 = #[#[lf]] → t.2.2.length = logLeaves →
        (D (.hash leafDom (BoundedBytes.ofByteArray lf hsz))).isSome ∧
        ∀ p ∈ whirClimbPairs (whirOracleOfDb D) t.1 ((whirOracleOfDb D).hashBytes leafDom lf) t.2.2,
          (D (.compress .whirNode p.1 p.2)).isSome
  | [], _, _, ht, _, _, _, _ => by cases ht
  | (idx, row, path) :: rest, hAll, t, ht, lf, hsz, hrow, hlen => by
    unfold verifyOpeningsM at hAll
    obtain ⟨hQ, hCont1⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hCl, hRest⟩ := allQueriesInDb_bind.mp hCont1
    rcases List.mem_cons.mp ht with rfl | hmem
    · dsimp only at hrow hlen
      subst hrow
      have hlf : (#[#[lf]].getD 0 #[]).getD 0 ByteArray.empty = lf := rfl
      rw [hlf] at hQ hCl
      obtain ⟨hD, hrun, hH⟩ := qHash_allInDb hdom hsz hQ
      rw [hrun] at hCl; dsimp only at hCl
      have htake : path.take logLeaves = path := List.take_of_length_le hlen.le
      rw [htake, ← hH] at hCl
      exact ⟨by rw [hD]; rfl, climbM_allInDb path idx _ hCl⟩
    · exact verifyOpeningsM_allInDb hdom logLeaves rest hRest t hmem lf hsz hrow hlen

/-- Exact Merkle key-recording predicate for ANY WHIR round (`r ∈ {0, 1, 2, 3}`). -/
def merkleOpeningKeysInDb (D : WhirQromX → Option WhirQromY) (leafDom : Blake2bDomain)
    (logLeaves : ℕ) (queries : Array ℕ) (openedRows : Array (Array (Array ByteArray)))
    (siblings : Array Digest64) : Prop :=
  let H := whirOracleOfDb D
  ∀ (q idx : ℕ) (leaf : ByteArray) (hsz : leaf.size ≤ whirMaxHashBytes),
    queries[q]? = some idx → openedRows[q]? = some #[#[leaf]] →
    (D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz))).isSome ∧
    ∀ paths path,
      restorePaths (whirMerkleHasherWith H leafDom)
        #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = some paths →
      paths[q]? = some path →
      ∀ p ∈ whirClimbPairs H idx (H.hashBytes leafDom leaf) path,
        (D (.compress .whirNode p.1 p.2)).isSome

private theorem restorePaths_singleton_eq {T D : Type} [DecidableEq D]
    {H : MerkleHasher T D} {logLeaves : Nat} {queries : Array Nat}
    {openedRows : Array (Array (Array T))} {siblings : Array D} {paths : Array (List D)}
    (hsz : openedRows.size = queries.size)
    (h : restorePaths H #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = some paths) :
    ∃ rootNodes,
      Pruned.walk H [{ width := 1, logHeight := logLeaves }] logLeaves
        (Pruned.leaves H [{ width := 1, logHeight := logLeaves }] logLeaves
          (queries.toList.zip (openedRows.toList.map (·.toList))))
        siblings.toList = some (rootNodes, []) ∧
      queries.mapM (fun index => ((rootNodes.flatMap (·.below)).lookup index).map List.reverse) =
        some paths := by
  unfold restorePaths at h
  have hnotNe : (openedRows.size != queries.size) = false := bne_eq_false_iff_eq.mpr hsz
  have hdimE : (#[{ width := 1, logHeight := logLeaves }] : Array Dimensions).isEmpty = false := rfl
  have hdimL : (#[{ width := 1, logHeight := logLeaves }] : Array Dimensions).toList =
      [{ width := 1, logHeight := logLeaves }] := rfl
  have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
    simp [Merkle.maxLogHeight]
  rw [hdimE, hnotNe, Bool.false_or, ite_eq_right Bool.false_ne_true, hdimL, hmax] at h
  dsimp only at h
  cases hw : Pruned.walk H [{ width := 1, logHeight := logLeaves }] logLeaves
      (Pruned.leaves H [{ width := 1, logHeight := logLeaves }] logLeaves
        (queries.toList.zip (openedRows.toList.map (·.toList))))
      siblings.toList with
  | none => rw [hw] at h; cases h
  | some p =>
    cases p with
    | mk rn rem =>
      cases rem with
      | nil => rw [hw] at h; exact ⟨rn, rfl, h⟩
      | cons _ _ => rw [hw] at h; cases h

/-- **Unconditional Pruned-Opening Recording Theorem (`prunedOpeningM_allInDb`):**
If `AllQueriesInDb H D (prunedOpeningM ...)` holds and `prunedMmcs` accepts, then EVERY opened
leaf hash and EVERY climbed `.whirNode` compression pair is recorded (`isSome`) in `D`! -/
theorem prunedOpeningM_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze)
    {root : Digest64} {logLeaves : Nat}
    {queries : Array Nat} {openedRows : Array (Array (Array ByteArray))}
    {siblings : Array Digest64}
    (hacc : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true)
    (hrows : ∀ i (_hi : i < queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (prunedOpeningM leafDom logLeaves queries openedRows siblings)) :
    merkleOpeningKeysInDb D leafDom logLeaves queries openedRows siblings := by
  obtain ⟨paths0, hrest0, hver0⟩ := prunedMmcs_accepts hacc
  have hrestU := hrest0
  unfold restorePaths at hrestU
  have hszEq : openedRows.size = queries.size := by
    by_contra hne
    have hb : (openedRows.size != queries.size) = true := bne_iff_ne.mpr hne
    simp [hb] at hrestU
  set qs := queries.toList.zip (openedRows.toList.map (·.toList))
  set ascending := qs.mergeSort fun a b => a.1 ≤ b.1
  set uniq := ascending.eraseRepsBy fun a b => a.1 == b.1
  have hlenU : uniq.length ≤ queries.size := by
    have h1 : uniq.length ≤ ascending.length :=
      eraseRepsBy_length_le (fun a b : Nat × List (Array ByteArray) => a.1 == b.1) ascending
    have h2 : ascending.length = qs.length := List.length_mergeSort _
    have h3 : qs.length ≤ queries.size := by
      simp only [qs, List.length_zip, Array.length_toList, List.length_map, hszEq, min_self]
      exact le_rfl
    omega
  delta prunedOpeningM at hAll; dsimp only at hAll
  rw [dite_eq_left hszEq, dite_eq_left hlenU] at hAll
  obtain ⟨hL, hCont1⟩ := allQueriesInDb_bind.mp hAll
  have hmemU : ∀ p ∈ uniq, ∃ lf : ByteArray, p.2 = [#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro p hp
    have hpA : p ∈ ascending := mem_of_mem_eraseRepsBy _ _ _ hp
    have hpQ : p ∈ qs := (List.mem_mergeSort (le := fun a b : Nat × List (Array ByteArray) => a.1 ≤ b.1)).mp hpA
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpQ
    have hkQ : k < queries.size := by
      simp only [qs, List.length_zip, Array.length_toList, List.length_map, hszEq, min_self] at hk
      exact hk
    obtain ⟨lf, hor, hszLf⟩ := hrows k hkQ
    have hor' : openedRows[k]'(by omega) = #[#[lf]] := by
      rw [Array.getElem?_eq_getElem (by omega)] at hor; exact Option.some.inj hor
    refine ⟨lf, ?_, hszLf⟩
    rw [← hget]
    simp [qs, hor']
  have hLrun := prunedLeavesM_allInDb hdom logLeaves uniq hmemU hL
  have hLlen : ((prunedLeavesM leafDom uniq).run H).length ≤ queries.size := by
    rw [prunedLeavesM_length]; exact hlenU
  rw [dite_eq_left hLlen] at hCont1
  obtain ⟨hW, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hWrun := prunedWalkM_allInDb (leafDom := leafDom) (top := logLeaves) logLeaves le_rfl _ _ hW
  have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
    simp [Merkle.maxLogHeight]
  have hL_eq : (prunedLeavesM leafDom uniq).run H =
      Pruned.leaves (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
        [{ width := 1, logHeight := logLeaves }] logLeaves qs := hLrun
  rw [hL_eq] at hWrun
  have hWalkSome : ∃ rootNodes,
      Pruned.walk (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
        [{ width := 1, logHeight := logLeaves }] logLeaves
        (Pruned.leaves (whirMerkleHasherWith (whirOracleOfDb D) leafDom)
          [{ width := 1, logHeight := logLeaves }] logLeaves qs)
        siblings.toList = some (rootNodes, []) ∧
      queries.mapM (fun index => ((rootNodes.flatMap (·.below)).lookup index).map List.reverse) =
        some paths0 :=
    restorePaths_singleton_eq hszEq hrest0
  obtain ⟨rootNodes, hWalkEq, hMapEq⟩ := hWalkSome
  rw [hL_eq, hWrun, hWalkEq] at hCont2
  dsimp only at hCont2
  rw [hMapEq] at hCont2
  -- Extract path lengths from `hver0` (`Merkle.verifyOpenings = true`)
  have hVerAll := hver0
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hVerAll
  have hPathsSz : paths0.size = queries.size := by
    have h1 := hVerAll.1.2
    omega
  intro q idx leaf hsz hqi hor
  have hqLt : q < queries.size := (Array.getElem?_eq_some_iff.mp hqi).1
  have hqEq : queries[q]'hqLt = idx := Option.some.inj ((Array.getElem?_eq_getElem hqLt).symm.trans hqi)
  have horEq : openedRows[q]'(by omega) = #[#[leaf]] :=
    Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hor)
  have hp0Some : paths0[q]? = some (paths0[q]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have hop := hVerAll.2 q hqLt
  rw [hqi, hor, hp0Some] at hop
  obtain ⟨_, hplen, _⟩ := Merkle.verifyOpening_eq_true hop
  have hplen' : (paths0[q]'(by omega)).length = logLeaves := by simpa [hmax] using hplen
  -- `(idx, #[#[leaf]], paths0[q])` is at index `q` of `triples.map ...`
  have hmemT : (idx, #[#[leaf]], paths0[q]'(by omega)) ∈
      (queries.toList.zip (openedRows.toList.zip paths0.toList)).map fun (i, (r, p)) => (i, r, p) := by
    refine List.mem_map.mpr ⟨(idx, (#[#[leaf]], paths0[q]'(by omega))), ?_, rfl⟩
    have hltZ : q < (queries.toList.zip (openedRows.toList.zip paths0.toList)).length := by
      simp [List.length_zip, Array.length_toList, hszEq, hPathsSz, hqLt]
    have hgetZ : (queries.toList.zip (openedRows.toList.zip paths0.toList))[q]'hltZ =
        (idx, (#[#[leaf]], paths0[q]'(by omega))) := by
      simp [hqEq, horEq]
    rw [← hgetZ]; exact List.getElem_mem hltZ
  obtain ⟨hRecLeaf, hRecClimb⟩ :=
    verifyOpeningsM_allInDb hdom logLeaves _ hCont2 _ hmemT leaf hsz rfl hplen'
  refine ⟨hRecLeaf, fun paths path hrest hpath => ?_⟩
  have hpEq : paths = paths0 := Option.some.inj (hrest.symm.trans hrest0)
  subst hpEq
  have hpathEq : path = paths[q]'(by omega) := Option.some.inj (hpath.symm.trans hp0Some)
  subst hpathEq
  exact hRecClimb

/-! ## 5. Full 4-Round + Terminal Sumcheck Classical Verifier `whirVerComp` -/

/-- Pure 0-query challenger init byte serialization matching `initWhirChallengerMultiWith`. -/
def whirSeedPreimage (p : WhirParams) (evalPoint targets : Array GoldilocksExt5) : ByteArray :=
  let bs := p.encodeSeedHeader
  let bs := evalPoint.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs
  targets.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs

/-- Unconditional 1-query `.hash` digest matching `(whirOracleOfDb D).hashBytes dom bs` for ANY `bs`! -/
noncomputable def qHashDigest (dom : Blake2bDomain) (bs : ByteArray) : WhirComp Digest64 :=
  (qHash dom bs).bind fun oy =>
    .pure (match oy with | some y => y 0 | none => whirFallbackDigest)

theorem queryBound_qHashDigest (dom : Blake2bDomain) (bs : ByteArray) :
    (qHashDigest dom bs).QueryBound 1 :=
  queryBound_bind_zero (queryBound_qHash dom bs) fun _ => queryBound_pure_whir _ 0

theorem qHashDigest_run_eq {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hAll : AllQueriesInDb H D (qHashDigest dom bs)) :
    (qHashDigest dom bs).run H = (whirOracleOfDb D).hashBytes dom bs := by
  unfold qHashDigest at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  rw [run_bind_whir]
  by_cases hsz : bs.size ≤ whirMaxHashBytes
  · obtain ⟨_, hrun, hH⟩ := qHash_allInDb hdom hsz h1
    rw [hrun, hH]; rfl
  · rw [qHash_run_none hsz]
    unfold whirOracleOfDb whirOracleOfPreds; dsimp only
    rw [beq_false_of_ne hdom, ite_eq_right Bool.false_ne_true, dite_eq_right hsz]; rfl

attribute [irreducible] qHashDigest

/-- 2-query challenger initialization mirroring `initWhirChallengerMultiWith`. -/
noncomputable def qInitChallenger (p : WhirParams) (evalPoint targets : Array GoldilocksExt5) :
    WhirComp V7Challenger :=
  (qHashDigest .whirTranscriptInit (whirSeedPreimage p evalPoint targets)).bind fun dSeed =>
    let seed := pushDigest64 ByteArray.empty dSeed
    (qHashDigest .whirAbsorb (absorbMsg 0 V7Challenger.zeroDigest seed)).bind fun st0 =>
      .pure {
        state := st0
        round := 0
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8
        absorbDomain := .whirAbsorb
        squeezeDomain := .whirSqueeze }

theorem queryBound_qInitChallenger (p : WhirParams) (evalPoint targets : Array GoldilocksExt5) :
    (qInitChallenger p evalPoint targets).QueryBound 2 :=
  (queryBound_qHashDigest _ _).bind fun _ =>
    queryBound_bind_zero (queryBound_qHashDigest _ _) fun _ => queryBound_pure_whir _ 0

private theorem option_match_some {α β : Type*} (a : α) (b : β) (f : α → β) :
    (match (some a : Option α) with | none => b | some x => f x) = f a := rfl

private theorem initWhirChallengerMultiWith_eq (H : WhirHashOracle) (p : WhirParams)
    (evalPoint targets : Array GoldilocksExt5) :
    initWhirChallengerMultiWith H p evalPoint targets =
      chInitWith H (pushDigest64 ByteArray.empty
        (H.hashBytes .whirTranscriptInit (whirSeedPreimage p evalPoint targets)))
        .whirAbsorb .whirSqueeze := rfl

private theorem chInitWith_eq (H : WhirHashOracle) (seed : ByteArray) :
    chInitWith H seed .whirAbsorb .whirSqueeze =
      { state := H.hashBytes .whirAbsorb (absorbMsg 0 V7Challenger.zeroDigest seed),
        round := 0, pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8,
        absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze } := by
  unfold chInitWith
  dsimp only
  rw [absorbMsg_eq_push]

theorem qInitChallenger_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {p : WhirParams} {evalPoint targets : Array GoldilocksExt5}
    (hAll : AllQueriesInDb H D (qInitChallenger p evalPoint targets)) :
    (qInitChallenger p evalPoint targets).run H =
      initWhirChallengerMultiWith (whirOracleOfDb D) p evalPoint targets := by
  unfold qInitChallenger at hAll ⊢
  obtain ⟨h1, hCont⟩ := allQueriesInDb_bind.mp hAll
  have hr1 := qHashDigest_run_eq (by decide : Blake2bDomain.whirTranscriptInit ≠ .whirSqueeze) h1
  rw [hr1] at hCont
  rw [run_bind_whir, hr1]
  obtain ⟨h2, _⟩ := allQueriesInDb_bind.mp hCont
  have hr2 := qHashDigest_run_eq (by decide : Blake2bDomain.whirAbsorb ≠ .whirSqueeze) h2
  rw [run_bind_whir, hr2, initWhirChallengerMultiWith_eq, chInitWith_eq]
  rfl

attribute [irreducible] qInitChallenger

/-- Pure helper advancing a flushed challenger by `n` OOD challenge draws via `xofOnlyOracle`. -/
noncomputable def sampleOodPtsXof (xof : Fin 24 → Digest64) : ℕ → V7Challenger → Option V7Challenger
  | 0, ch => some ch
  | n + 1, ch =>
    match sampleChallengeExt5With (xofOnlyOracle xof) ch with
    | some (ch', _) => sampleOodPtsXof xof n ch'
    | none => none

/-- Monadic 2-OOD-sample reader & observer mirroring `readOodSamplesWith ... 2` (`QueryBound 2`). -/
noncomputable def qReadOod2 (cur : TwoCursor) (ch : V7Challenger) (xof : Fin 24 → Digest64) :
    WhirComp (Option (TwoCursor × V7Challenger)) :=
  match sampleOodPtsXof xof 2 ch with
  | none => .pure none
  | some chP =>
    match cur.readFrontExt5 with
    | none => .pure none
    | some (c1, v0) =>
      (qObserveTagged chP .whirOod (GoldilocksExt5.pushBytes ByteArray.empty v0)).bind fun ch1 =>
        match c1.readFrontExt5 with
        | none => .pure none
        | some (c2, v1) =>
          (qObserveTagged ch1 .whirOod (GoldilocksExt5.pushBytes ByteArray.empty v1)).bind fun ch2 =>
            .pure (some (c2, ch2))

theorem queryBound_qReadOod2 (cur : TwoCursor) (ch : V7Challenger) (xof : Fin 24 → Digest64) :
    (qReadOod2 cur ch xof).QueryBound 2 := by
  delta qReadOod2
  cases sampleOodPtsXof xof 2 ch with
  | none => exact queryBound_pure_whir _ 2
  | some chP =>
    cases cur.readFrontExt5 with
    | none => exact queryBound_pure_whir _ 2
    | some p1 =>
      rcases p1 with ⟨c1, v0⟩
      refine (queryBound_qObserveTagged chP .whirOod
        (GoldilocksExt5.pushBytes ByteArray.empty v0)).bind (m := 1) ?_
      intro ch1
      cases c1.readFrontExt5 with
      | none => exact queryBound_pure_whir _ 1
      | some p2 =>
        rcases p2 with ⟨c2, v1⟩
        exact queryBound_bind_zero
          (queryBound_qObserveTagged ch1 .whirOod (GoldilocksExt5.pushBytes ByteArray.empty v1))
          fun _ => queryBound_pure_whir _ 0

private theorem chFlushWith_eq_of_empty {H : WhirHashOracle} {c : V7Challenger}
    (h : c.pending = ByteArray.empty) : chFlushWith H c = c := by
  unfold chFlushWith; rw [h]; rfl

theorem qReadOod2_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {cur cur' : TwoCursor} {ch ch' : V7Challenger} {oods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {r : UInt64} {st : Digest64} {xof : Fin 24 → Digest64}
    (hm : ChMeta ch r st ByteArray.empty)
    (hEq : ∀ ctr : UInt64,
      (whirOracleOfDb D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        (xofOnlyOracle xof).hashBytes .whirSqueeze (squeezeMsg r st ctr))
    (hoods : readOodSamplesWith (whirOracleOfDb D) cur ch 2 = some (cur', ch', oods))
    (hAll : AllQueriesInDb H D (qReadOod2 cur ch xof)) :
    ∃ (yO0 yO1 : WhirQromY),
      D (ext5HashKey .whirOod (oods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (oods[1]!).2) = some yO1 ∧
      (qReadOod2 cur ch xof).run H = some (cur', ch') ∧
      ChMeta ch' r st (digest64PairBytes (yO0 0) (yO1 0)) := by
  obtain ⟨hsz, chs1, curs2, chs2, h10, h20, h2L, hc0, hcL, h1st, h2st⟩ :=
    readOodSamplesWith_extract hoods
  have ho0E : oods[0]! = oods[0]'(by omega) := getElem!_pos oods 0 (by omega)
  have ho1E : oods[1]! = oods[1]'(by omega) := getElem!_pos oods 1 (by omega)
  have hs0 := h1st 0
  have hs1 := h1st 1
  change sampleChallengeExt5With (whirOracleOfDb D) (chs1 0) = some (chs1 1, (oods[0]'(by omega)).1) at hs0
  change sampleChallengeExt5With (whirOracleOfDb D) (chs1 1) = some (chs1 (Fin.last 2), (oods[1]'(by omega)).1) at hs1
  rw [h10] at hs0
  have hfl0 : chFlushWith (whirOracleOfDb D) ch = ch := chFlushWith_eq_of_empty hm.2.2.2.2
  have hm1 := sampleChallengeExt5With_meta (by rwa [hfl0]) hs0
  have hfl1 : chFlushWith (whirOracleOfDb D) (chs1 1) = chs1 1 := chFlushWith_eq_of_empty hm1.2.2.2.2
  have hm2 : ChMeta (chs2 0) r st ByteArray.empty := by
    rw [h20]; exact sampleChallengeExt5With_meta (by rwa [hfl1]) hs1
  have hpts : sampleOodPtsXof xof 2 ch = some (chs2 0) := by
    have hs0X : sampleChallengeExt5With (xofOnlyOracle xof) ch = some (chs1 1, (oods[0]'(by omega)).1) := by
      rw [← sampleChallengeExt5With_congr_flushed hm hEq]; exact hs0
    have hs1X : sampleChallengeExt5With (xofOnlyOracle xof) (chs1 1) =
        some (chs1 (Fin.last 2), (oods[1]'(by omega)).1) := by
      rw [← sampleChallengeExt5With_congr_flushed hm1 hEq]; exact hs1
    simp only [sampleOodPtsXof, hs0X, hs1X, h20]
  obtain ⟨hr0, hobs0⟩ := h2st 0
  obtain ⟨hr1, hobs1⟩ := h2st 1
  change (curs2 0).readFrontExt5 = some (curs2 1, (oods[0]'(by omega)).2) at hr0
  change chs2 1 = observeTaggedWith (whirOracleOfDb D) (chs2 0) .whirOod
    (GoldilocksExt5.pushBytes ByteArray.empty (oods[0]'(by omega)).2) at hobs0
  change (curs2 1).readFrontExt5 = some (curs2 (Fin.last 2), (oods[1]'(by omega)).2) at hr1
  change chs2 (Fin.last 2) = observeTaggedWith (whirOracleOfDb D) (chs2 1) .whirOod
    (GoldilocksExt5.pushBytes ByteArray.empty (oods[1]'(by omega)).2) at hobs1
  rw [hc0] at hr0; rw [hcL] at hr1; rw [h2L] at hobs1
  delta qReadOod2 at hAll ⊢
  rw [hpts] at hAll ⊢; dsimp only at hAll ⊢
  rw [hr0] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hO0, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hDO0, hRunO0, hHO0⟩ :=
    qObserveTagged_allInDb (by decide) (ext5Bytes_size_le _) hO0
  rw [hRunO0, ← hobs0] at hCont1
  rw [run_bind_whir, hRunO0, ← hobs0]
  rw [hr1] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hO1, _⟩ := allQueriesInDb_bind.mp hCont1
  obtain ⟨hDO1, hRunO1, hHO1⟩ :=
    qObserveTagged_allInDb (by decide) (ext5Bytes_size_le _) hO1
  rw [run_bind_whir, hRunO1, ← hobs1]
  have hmO0 : ChMeta (chs2 1) r st (digest64Bytes ((H (ext5HashKey .whirOod (oods[0]'(by omega)).2)) 0)) := by
    rw [hobs0]; unfold observeTaggedWith; rw [hHO0]
    exact observeDigest64_meta_empty hm2 _
  have hmO1 : ChMeta ch' r st (digest64PairBytes
      ((H (ext5HashKey .whirOod (oods[0]'(by omega)).2)) 0)
      ((H (ext5HashKey .whirOod (oods[1]'(by omega)).2)) 0)) := by
    rw [hobs1]; unfold observeTaggedWith; rw [hHO1]
    exact observeDigest64_meta_one hmO0 _
  refine ⟨H (ext5HashKey .whirOod (oods[0]'(by omega)).2),
    H (ext5HashKey .whirOod (oods[1]'(by omega)).2),
    by rw [ho0E]; exact hDO0, by rw [ho1E]; exact hDO1, rfl, hmO1⟩

attribute [irreducible] qReadOod2

/-- Monadic sumcheck runner mirroring `runSumcheckRoundsWith` (`QueryBound (2 * n)`). -/
noncomputable def qRunSumcheckRounds : ℕ → TwoCursor → V7Challenger → WhirComp (Option (TwoCursor × V7Challenger))
  | 0, cur, ch => .pure (some (cur, ch))
  | n + 1, cur, ch =>
    match cur.readFrontExt5 with
    | none => .pure none
    | some (c1, c0) =>
      match c1.readFrontExt5 with
      | none => .pure none
      | some (c2, c2c) =>
        (qObserveTagged ch .whirSumcheck (encodeSumcheckRound c0 c2c)).bind fun ch1 =>
          (qFlush ch1).bind fun (chFl, xof) =>
            match sampleChallengeExt5With (xofOnlyOracle xof) chFl with
            | none => .pure none
            | some (ch2, _) => qRunSumcheckRounds n c2 ch2

theorem queryBound_qRunSumcheckRounds :
    ∀ (n : ℕ) (cur : TwoCursor) (ch : V7Challenger),
      (qRunSumcheckRounds n cur ch).QueryBound (2 * n)
  | 0, nodes, supplied => queryBound_pure_whir (some (nodes, supplied)) 0
  | n + 1, cur, ch => by
    unfold qRunSumcheckRounds
    cases cur.readFrontExt5 with
    | none => exact queryBound_pure_whir _ (2 * (n + 1))
    | some p1 =>
      rcases p1 with ⟨c1, c0⟩
      dsimp only
      cases c1.readFrontExt5 with
      | none => exact queryBound_pure_whir _ (2 * (n + 1))
      | some p2 =>
        rcases p2 with ⟨c2, c2c⟩
        dsimp only
        refine ((queryBound_qObserveTagged ch .whirSumcheck (encodeSumcheckRound c0 c2c)).bind
          (m := 1 + 2 * n) ?_).mono (by omega)
        intro ch1
        refine (queryBound_qFlush ch1).bind (m := 2 * n) ?_
        rintro ⟨chFl, xof⟩
        cases sampleChallengeExt5With (xofOnlyOracle xof) chFl with
        | none => exact queryBound_pure_whir _ (2 * n)
        | some p3 =>
          rcases p3 with ⟨ch2, _⟩
          exact queryBound_qRunSumcheckRounds n c2 ch2

/-- Recorded sumcheck keys across `n` steps starting at challenger round `rStart`. -/
def AllScStepsInDb (D : WhirQromX → Option WhirQromY) (rStart : UInt64) (n : ℕ)
    (c0s c2s : Fin n → GoldilocksExt5) (chs : Fin (n + 1) → V7Challenger) : Prop :=
  ∀ j : Fin n,
    ∃ (ySc yAbs : WhirQromY),
      D (scHashKey (c0s j) (c2s j)) = some ySc ∧
      D (absorb1Key (rStart + (j.val + 1).toUInt64) (chs j.castSucc).state (ySc 0)) = some yAbs ∧
      ChMeta (chs j.succ) (rStart + (j.val + 1).toUInt64) (yAbs 0) ByteArray.empty

theorem qRunSumcheckRounds_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) :
    ∀ (n : ℕ) (rStart : UInt64) (stIn : Digest64) (cur cur' : TwoCursor) (ch ch' : V7Challenger)
      (chs : Fin (n + 1) → V7Challenger) (curs : Fin (n + 1) → TwoCursor)
      (c0s c2s : Fin n → GoldilocksExt5) (alphas : Fin n → GoldilocksExt5),
      ChMeta ch rStart stIn ByteArray.empty →
      curs 0 = cur → curs (Fin.last n) = cur' →
      chs 0 = ch → chs (Fin.last n) = ch' →
      (∀ j : Fin n, isWhirAbsSqzRound (rStart + (j.val + 1).toUInt64) = true) →
      (∀ j : Fin n, ∃ cMid,
        (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
        cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
        sampleChallengeExt5With (whirOracleOfDb D)
          (observeTaggedWith (whirOracleOfDb D) (chs j.castSucc) .whirSumcheck
            (encodeSumcheckRound (c0s j) (c2s j))) = some (chs j.succ, alphas j)) →
      AllQueriesInDb H D (qRunSumcheckRounds n cur ch) →
      (qRunSumcheckRounds n cur ch).run H = some (cur', ch') ∧
      ChMeta ch' (rStart + n.toUInt64) ch'.state ByteArray.empty ∧
      AllScStepsInDb D rStart n c0s c2s chs
  | 0, rStart, stIn, cur, cur', ch, ch', chs, curs, _, _, _, hm, hc0, hcL, hch0, hchL, _, _, _ => by
    have hcurEq : cur = cur' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
      rw [← hc0, this, hcL]
    have hchEq : ch = ch' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
      rw [← hch0, this, hchL]
    subst hcurEq hchEq
    refine ⟨rfl, ?_, fun j => Fin.elim0 j⟩
    have hr0 : rStart + (0 : ℕ).toUInt64 = rStart := by
      change rStart + 0 = rStart; exact add_zero rStart
    rw [hr0]; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl, hm.2.2.2.2⟩
  | n + 1, rStart, stIn, cur, cur', ch, ch', chs, curs, c0s, c2s, alphas,
      hm, hc0, hcL, hch0, hchL, hrAbs, hstep, hAll => by
    obtain ⟨cMid0, hr0a, hr0b, hs0⟩ := hstep 0
    change (curs 0).readFrontExt5 = some (cMid0, c0s 0) at hr0a
    change cMid0.readFrontExt5 = some (curs (0 : Fin (n + 1)).succ, c2s 0) at hr0b
    change sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chs 0) .whirSumcheck
        (encodeSumcheckRound (c0s 0) (c2s 0))) = some (chs (0 : Fin (n + 1)).succ, alphas 0) at hs0
    rw [hc0] at hr0a; rw [hch0] at hs0
    unfold qRunSumcheckRounds at hAll ⊢
    rw [hr0a] at hAll ⊢; dsimp only at hAll ⊢
    rw [hr0b] at hAll ⊢; dsimp only at hAll ⊢
    obtain ⟨hObs, hCont1⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hDSc, hRunObs, hHSc⟩ := qObserveTagged_allInDb (by decide) (scRoundBytes_size_le _ _) hObs
    rw [hRunObs] at hCont1
    rw [run_bind_whir, hRunObs]
    have hmObs : ChMeta (observeTaggedWith (whirOracleOfDb D) ch .whirSumcheck
        (encodeSumcheckRound (c0s 0) (c2s 0))) rStart stIn
        (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)) := by
      unfold observeTaggedWith; rw [hHSc]
      exact observeDigest64_meta_empty hm _
    obtain ⟨hFl, hCont2⟩ := allQueriesInDb_bind.mp hCont1
    have hneB : (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)).size ≠ 0 := by
      rw [digest64Bytes_size]; decide
    obtain ⟨hDAbs, hRunFl, hmFl⟩ :=
      qFlush_allInDb hmObs hneB (absorbMsg_digest64_size_le (rStart + 1) stIn _) hFl
    rw [hRunFl] at hCont2; dsimp only at hCont2
    rw [run_bind_whir, hRunFl]; dsimp only
    have hr1 : isWhirAbsSqzRound (rStart + 1) = true := by
      have h0 := hrAbs 0
      simpa using h0
    have hXofEq := xofOnlyOracle_eq_db_abs hNoCol hr1 hDAbs
    have hs0Fl : sampleChallengeExt5With
        (xofOnlyOracle fun i => (H (WhirQromX.hash .whirAbsorb
          (BoundedBytes.ofByteArray (absorbMsg (rStart + 1) stIn
            (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)))
            (absorbMsg_digest64_size_le (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))))) i.succ)
        (chFlushWith (whirOracleOfDb D) (observeTaggedWith (whirOracleOfDb D) ch .whirSumcheck
          (encodeSumcheckRound (c0s 0) (c2s 0)))) =
        some (chs (0 : Fin (n + 1)).succ, alphas 0) := by
      rw [← sampleChallengeExt5With_congr_flushed hmFl hXofEq, ← sampleChallengeExt5With_eq_flush]
      exact hs0
    rw [hs0Fl] at hCont2 ⊢; dsimp only at hCont2 ⊢
    have hmNext : ChMeta (chs (0 : Fin (n + 1)).succ) (rStart + 1)
        ((H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))) 0) ByteArray.empty :=
      sampleChallengeExt5With_meta hmFl hs0
    have hAddShift : ∀ k : ℕ, (rStart + 1) + (k + 1).toUInt64 = rStart + ((k + 1) + 1).toUInt64 := fun k => by
      have hnat : (1 : UInt64) + (k + 1).toUInt64 = ((k + 1) + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [Nat.toUInt64, UInt64.toNat_add, Nat.add_comm]
      rw [add_assoc, hnat]
    have hAddN : (rStart + 1) + n.toUInt64 = rStart + (n + 1).toUInt64 := by
      have hnat : (1 : UInt64) + n.toUInt64 = (n + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [Nat.toUInt64, UInt64.toNat_add, Nat.add_comm]
      rw [add_assoc, hnat]
    obtain ⟨hRunTail, hmFin, hScTail⟩ := qRunSumcheckRounds_allInDb hNoCol n (rStart + 1)
      ((H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))) 0)
      (curs (0 : Fin (n + 1)).succ) cur' (chs (0 : Fin (n + 1)).succ) ch'
      (fun k => chs k.succ) (fun k => curs k.succ)
      (fun j => c0s j.succ) (fun j => c2s j.succ) (fun j => alphas j.succ)
      hmNext rfl hcL rfl hchL
      (fun j => by rw [hAddShift j.val]; exact hrAbs j.succ)
      (fun j => hstep j.succ) hCont2
    refine ⟨hRunTail, by rwa [hAddN] at hmFin, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · have h01 : (0 + 1 : ℕ).toUInt64 = 1 := rfl
      have hst0 : (chs 0).state = stIn := by rw [hch0]; exact hm.2.2.2.1
      refine ⟨H (scHashKey (c0s 0) (c2s 0)),
        H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0)), hDSc, ?_, ?_⟩
      · dsimp only [Fin.castSucc_zero, Fin.val_zero]
        rw [h01, hst0]
        exact hDAbs
      · dsimp only [Fin.val_zero]
        rw [h01]
        exact hmNext
    · intro k
      obtain ⟨ySc, yAbs, h1, h2, h3⟩ := hScTail k
      rw [hAddShift k.val] at h2 h3
      exact ⟨ySc, yAbs, h1, h2, h3⟩

/-- Pure helper reading `n` `GoldilocksExt5` coefficients from front cursor and pushing bytes. -/
def qReadResCoeffs : ℕ → TwoCursor → ByteArray → Option (TwoCursor × ByteArray)
  | 0, cur, bs => some (cur, bs)
  | n + 1, cur, bs =>
    match cur.readFrontExt5 with
    | none => none
    | some (c', x) => qReadResCoeffs n c' (GoldilocksExt5.pushBytes bs x)

private theorem qReadResCoeffs_eq_of_extract {resVals : Array GoldilocksExt5} :
    ∀ (n : ℕ) (cur cur' : TwoCursor) (bs : ByteArray) (curs : Fin (n + 1) → TwoCursor)
      (hsz : resVals.size = n), curs 0 = cur → curs (Fin.last n) = cur' →
      (∀ j : Fin n, (curs j.castSucc).readFrontExt5 = some (curs j.succ, resVals[j.val]'(by omega))) →
      qReadResCoeffs n cur bs =
        some (cur', resVals.toList.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) bs)
  | 0, cur, cur', bs, curs, hsz, hc0, hcL, _ => by
    have hcur : cur = cur' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl; rw [← hc0, this, hcL]
    have hnil : resVals.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
    rw [hcur, hnil]; rfl
  | n + 1, cur, cur', bs, curs, hsz, hc0, hcL, hst => by
    have h0 := hst 0
    change (curs 0).readFrontExt5 = some (curs (0 : Fin (n + 1)).succ, resVals[0]'(by omega)) at h0
    rw [hc0] at h0
    unfold qReadResCoeffs; rw [h0]
    let tailArr := resVals.extract 1 (n + 1)
    have htailSz : tailArr.size = n := by simp [tailArr, Array.size_extract, hsz]
    have htailEq : resVals.toList = resVals[0]'(by omega) :: tailArr.toList := by
      apply List.ext_getElem
      · simp [htailSz, hsz]
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ k =>
          simp only [List.getElem_cons_succ, Array.getElem_toList, tailArr, Array.getElem_extract]
          congr 1; omega
    rw [htailEq, List.foldl_cons]
    refine qReadResCoeffs_eq_of_extract (resVals := tailArr) n
      (curs (0 : Fin (n + 1)).succ) cur' _ (fun k => curs k.succ) htailSz rfl hcL fun j => ?_
    have hj := hst j.succ
    have hget : tailArr[j.val]'(by omega) = resVals[j.val + 1]'(by omega) := by
      simp [tailArr, Array.getElem_extract, Nat.add_comm]
    rw [hget]; exact hj

/-- Monadic intermediate WHIR round (`r ∈ {0, 1, 2}`): 3 sumcheck steps, nextRoot, 2 OOD samples,
PoW + flush, pruned Merkle opening, and `shiftRand` draw. -/
noncomputable def qInterRound (pAct : WhirParams) (r : Nat) (cur : TwoCursor) (ch : V7Challenger)
    (r0Cols : Nat) : WhirComp (Option (TwoCursor × V7Challenger)) :=
  match pAct.queries[r]? with
  | none => .pure none
  | some qCount =>
    let logLeaves := pAct.roundLeaves r
    let payloadBytes := if r == 0 then r0Cols * 8 * 8 else 8 * 40
    (qRunSumcheckRounds 3 cur ch).bind fun o1 =>
      match o1 with
      | none => .pure none
      | some (c1, t1) =>
        match c1.readFrontDigest64 with
        | none => .pure none
        | some (c2, nr) =>
          (qFlush (t1.observeDigest64 nr)).bind fun (t1Fl, xofR) =>
            (qReadOod2 c2 t1Fl xofR).bind fun o2 =>
              match o2 with
              | none => .pure none
              | some (c3, t3) =>
                match c3.readFrontBase with
                | none => .pure none
                | some (c4, nonce) =>
                  (qPowFlush t3 nonce).bind fun (t4Fl, xofPow) =>
                    match sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl logLeaves qCount with
                    | none => .pure none
                    | some (t5, queries) =>
                      match parsePrunedOpening c4 logLeaves queries payloadBytes pAct.zkSaltBytes with
                      | none => .pure none
                      | some (c5, openedRows, _, siblings) =>
                        (if queries.size ≤ qCount then
                          prunedOpeningM pAct.mode.leafDomain logLeaves queries openedRows siblings
                        else .pure ()).bind fun _ =>
                          match sampleChallengeExt5With (xofOnlyOracle xofPow) t5 with
                          | none => .pure none
                          | some (t6, _) => .pure (some (c5, t6))

theorem queryBound_qInterRound (pAct : WhirParams) (r : Nat) (cur : TwoCursor) (ch : V7Challenger)
    (r0Cols qCount : Nat) (hqr : pAct.queries[r]? = some qCount) :
    (qInterRound pAct r cur ch r0Cols).QueryBound (12 + qCount * (2 * pAct.roundLeaves r + 2)) := by
  delta qInterRound; rw [hqr]; dsimp only
  set Q := qCount * (2 * pAct.roundLeaves r + 2)
  refine ((queryBound_qRunSumcheckRounds 3 cur ch).bind (m := 6 + Q) ?_).mono (by omega)
  intro o1
  cases o1 with
  | none => exact queryBound_pure_whir _ (6 + Q)
  | some p1 =>
    rcases p1 with ⟨c1, t1⟩
    dsimp only
    cases c1.readFrontDigest64 with
    | none => exact queryBound_pure_whir _ (6 + Q)
    | some p2 =>
      rcases p2 with ⟨c2, nr⟩
      dsimp only
      refine ((queryBound_qFlush (t1.observeDigest64 nr)).bind (m := 5 + Q) ?_).mono (by omega)
      rintro ⟨t1Fl, xofR⟩
      refine ((queryBound_qReadOod2 c2 t1Fl xofR).bind (m := 3 + Q) ?_).mono (by omega)
      intro o2
      cases o2 with
      | none => exact queryBound_pure_whir _ (3 + Q)
      | some p3 =>
        rcases p3 with ⟨c3, t3⟩
        dsimp only
        cases c3.readFrontBase with
        | none => exact queryBound_pure_whir _ (3 + Q)
        | some p4 =>
          rcases p4 with ⟨c4, nonce⟩
          dsimp only
          refine (queryBound_qPowFlush t3 nonce).bind (m := Q) ?_
          rintro ⟨t4Fl, xofPow⟩
          cases sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl (pAct.roundLeaves r) qCount with
          | none => exact queryBound_pure_whir _ Q
          | some p5 =>
            rcases p5 with ⟨t5, queries⟩
            dsimp only
            cases parsePrunedOpening c4 (pAct.roundLeaves r) queries
                (if r == 0 then r0Cols * 8 * 8 else 8 * 40) pAct.zkSaltBytes with
            | none => exact queryBound_pure_whir _ Q
            | some p6 =>
              rcases p6 with ⟨c5, openedRows, _, siblings⟩
              dsimp only
              by_cases hq : queries.size ≤ qCount
              · rw [ite_eq_left hq]
                refine queryBound_bind_zero
                  ((queryBound_prunedOpeningM pAct.mode.leafDomain (pAct.roundLeaves r)
                    queries openedRows siblings).mono (Nat.mul_le_mul_right _ hq)) ?_
                intro _
                cases sampleChallengeExt5With (xofOnlyOracle xofPow) t5 with
                | none => exact queryBound_pure_whir _ 0
                | some p7 =>
                  rcases p7 with ⟨t6, _⟩
                  exact queryBound_pure_whir _ 0
              · rw [ite_eq_right hq]
                refine queryBound_bind_zero (queryBound_pure_whir () Q) ?_
                intro _
                cases sampleChallengeExt5With (xofOnlyOracle xofPow) t5 with
                | none => exact queryBound_pure_whir _ 0
                | some p7 =>
                  rcases p7 with ⟨t6, _⟩
                  exact queryBound_pure_whir _ 0

/-- Monadic final WHIR round (`r = 3`): 3 sumcheck steps, residual coeffs, PoW + flush, pruned opening. -/
noncomputable def qFinalRound (pAct : WhirParams) (cur : TwoCursor) (ch : V7Challenger) :
    WhirComp (Option (TwoCursor × V7Challenger)) :=
  match pAct.queries[3]? with
  | none => .pure none
  | some q3 =>
    let logLeaves := pAct.roundLeaves 3
    (qRunSumcheckRounds 3 cur ch).bind fun o1 =>
      match o1 with
      | none => .pure none
      | some (c1, t1) =>
        match qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
        | none => .pure none
        | some (c2, resBytes) =>
          (qObserveTagged t1 .whirSumcheck resBytes).bind fun t2 =>
            match c2.readFrontBase with
            | none => .pure none
            | some (c4, nonce) =>
              (qPowFlush t2 nonce).bind fun (t4Fl, xofPow) =>
                match sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl logLeaves q3 with
                | none => .pure none
                | some (t5, queries) =>
                  match parsePrunedOpening c4 logLeaves queries (8 * 40) pAct.zkSaltBytes with
                  | none => .pure none
                  | some (c5, openedRows, _, siblings) =>
                    (if queries.size ≤ q3 then
                      prunedOpeningM pAct.mode.leafDomain logLeaves queries openedRows siblings
                    else .pure ()).bind fun _ => .pure (some (c5, t5))

theorem queryBound_qFinalRound (pAct : WhirParams) (cur : TwoCursor) (ch : V7Challenger)
    (q3 : Nat) (hq3 : pAct.queries[3]? = some q3) :
    (qFinalRound pAct cur ch).QueryBound (10 + q3 * (2 * pAct.roundLeaves 3 + 2)) := by
  delta qFinalRound; rw [hq3]; dsimp only
  set Q := q3 * (2 * pAct.roundLeaves 3 + 2)
  refine ((queryBound_qRunSumcheckRounds 3 cur ch).bind (m := 4 + Q) ?_).mono (by omega)
  intro o1
  cases o1 with
  | none => exact queryBound_pure_whir _ (4 + Q)
  | some p1 =>
    rcases p1 with ⟨c1, t1⟩
    dsimp only
    cases qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
    | none => exact queryBound_pure_whir _ (4 + Q)
    | some p2 =>
      rcases p2 with ⟨c2, resBytes⟩
      dsimp only
      refine ((queryBound_qObserveTagged t1 .whirSumcheck resBytes).bind (m := 3 + Q) ?_).mono (by omega)
      intro t2
      cases c2.readFrontBase with
      | none => exact queryBound_pure_whir _ (3 + Q)
      | some p4 =>
        rcases p4 with ⟨c4, nonce⟩
        dsimp only
        refine (queryBound_qPowFlush t2 nonce).bind (m := Q) ?_
        rintro ⟨t4Fl, xofPow⟩
        cases sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl (pAct.roundLeaves 3) q3 with
        | none => exact queryBound_pure_whir _ Q
        | some p5 =>
          rcases p5 with ⟨t5, queries⟩
          dsimp only
          cases parsePrunedOpening c4 (pAct.roundLeaves 3) queries (8 * 40) pAct.zkSaltBytes with
          | none => exact queryBound_pure_whir _ Q
          | some p6 =>
            rcases p6 with ⟨c5, openedRows, _, siblings⟩
            dsimp only
            by_cases hq : queries.size ≤ q3
            · rw [ite_eq_left hq]
              exact queryBound_bind_zero
                ((queryBound_prunedOpeningM pAct.mode.leafDomain (pAct.roundLeaves 3)
                  queries openedRows siblings).mono (Nat.mul_le_mul_right _ hq))
                fun _ => queryBound_pure_whir _ 0
            · rw [ite_eq_right hq]
              exact queryBound_bind_zero (queryBound_pure_whir () Q) fun _ => queryBound_pure_whir _ 0

/-- Monadic 4-round + terminal sumcheck core verifier query pass. -/
noncomputable def qWhirCore (ctx : WhirQromCtx) (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    WhirComp Unit :=
  (qInterRound ctx.pAct 0 cur ch r0Cols).bind fun o0 =>
    match o0 with
    | none => .pure ()
    | some (c0, t0) =>
      (qInterRound ctx.pAct 1 c0 t0 r0Cols).bind fun o1 =>
        match o1 with
        | none => .pure ()
        | some (c1, t1) =>
          (qInterRound ctx.pAct 2 c1 t1 r0Cols).bind fun o2 =>
            match o2 with
            | none => .pure ()
            | some (c2, t2) =>
              (qFinalRound ctx.pAct c2 t2).bind fun o3 =>
                match o3 with
                | none => .pure ()
                | some (c3, t3) =>
                  (qRunSumcheckRounds ctx.fln c3 t3).bind fun _ => .pure ()

/-- Setup + core oracle computation for transparent mode (`r = 1, 2` + `qWhirCore`). -/
noncomputable def qSetupTransparent (ctx : WhirQromCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  (qFlush (ch0.observeDigest64 root0)).bind fun pFl1 =>
    match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
    | none => .pure ()
    | some (ch2, _) =>
      (qReadOod2 cur1 ch2 pFl1.2).bind fun oOod =>
        match oOod with
        | none => .pure ()
        | some (cur2, ch3) =>
          (qFlush ch3).bind fun pFl2 =>
            match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
            | none => .pure ()
            | some (ch4, _) => qWhirCore ctx cur2 ch4 ctx.p.numCols

/-- Setup + core oracle computation for ZK mode (`maskTarget`, `r = 1, 2` + `qWhirCore`). -/
noncomputable def qSetupZk (ctx : WhirQromCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  match cur1.readFrontExt5 with
  | none => .pure ()
  | some (cur2, maskTarget) =>
    (qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind fun ch2 =>
      (qFlush ch2).bind fun pFl1 =>
        match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
        | none => .pure ()
        | some (ch3, _) =>
          match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch3 with
          | none => .pure ()
          | some (ch4, _) =>
            (qReadOod2 cur2 ch4 pFl1.2).bind fun oOod =>
              match oOod with
              | none => .pure ()
              | some (cur3, ch5) =>
                (qFlush ch5).bind fun pFl2 =>
                  match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
                  | none => .pure ()
                  | some (ch6, _) => qWhirCore ctx cur3 ch6 (ctx.p.numCols + 5)

/-- **Full Bounded-Query Classical WHIR Verifier (`whirVerComp`):**
Runs ALL `.hash` and `.compress` queries of `verifyTransparentMultiWith` (when `ctx.p.mode = .transparent`)
or `verifyZkMultiWith` (when `ctx.p.mode = .zk`) across Init, Setup (`r = 1, 2`), Rounds `0, 1, 2, 3`,
and Terminal Sumcheck (`fln` steps). -/
noncomputable def whirVerComp (ctx : WhirQromCtx) (proof : ByteArray) : WhirComp Unit :=
  match TwoCursor.init proof with
  | none => .pure ()
  | some (mode, cur0) =>
    if mode != ctx.p.mode then .pure ()
    else
      match cur0.readFrontDigest64 with
      | none => .pure ()
      | some (cur1, root0) =>
        (qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind fun ch0 =>
          match ctx.p.mode with
          | .transparent => qSetupTransparent ctx cur1 ch0 root0
          | .zk => qSetupZk ctx cur1 ch0 root0

/-- Explicit worst-case classical verifier query bound (`32,768` covers ALL 4 locked presets). -/
def whirVerifierQueryBound : ℕ := 32768

private theorem roundQueryBound_le {ctx : WhirQromCtx} (hctx : ctx.OK) (r : Fin 4) :
    (ctx.rcAt r).numQueries * (2 * ctx.pAct.roundLeaves r.val + 2) ≤ 7920 := by
  have hq : (ctx.rcAt r).numQueries ≤ 132 := by have := hctx.qBound r; omega
  have hl : ctx.pAct.roundLeaves r.val ≤ 29 := by
    have h1 := hctx.domEq r; have h2 := hctx.domLe32 r
    change ctx.logLeavesAt r ≤ 29; omega
  have hl2 : 2 * ctx.pAct.roundLeaves r.val + 2 ≤ 60 := by omega
  exact (Nat.mul_le_mul hq hl2).trans (by decide)

theorem queryBound_qWhirCore {ctx : WhirQromCtx} (hctx : ctx.OK)
    (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    (qWhirCore ctx cur ch r0Cols).QueryBound 32000 := by
  have hb0 : (ctx.rcAt 0).numQueries * (2 * ctx.pAct.roundLeaves 0 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 0
  have hb1 : (ctx.rcAt 1).numQueries * (2 * ctx.pAct.roundLeaves 1 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 1
  have hb2 : (ctx.rcAt 2).numQueries * (2 * ctx.pAct.roundLeaves 2 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 2
  have hb3 : (ctx.rcAt 3).numQueries * (2 * ctx.pAct.roundLeaves 3 + 2) ≤ 7920 :=
    roundQueryBound_le hctx 3
  have hfl : ctx.fln ≤ 9 := hctx.flnLe9
  delta qWhirCore
  have hq0 := (queryBound_qInterRound ctx.pAct 0 cur ch r0Cols _ (hctx.qEq 0)).mono
    (show 12 + (ctx.rcAt 0).numQueries * (2 * ctx.pAct.roundLeaves 0 + 2) ≤ 7940 by omega)
  refine (hq0.bind (m := 24060) ?_).mono (by omega)
  intro o0
  cases o0 with
  | none => exact queryBound_pure_whir () 24060
  | some p0 =>
    rcases p0 with ⟨c0, t0⟩
    have hq1 := (queryBound_qInterRound ctx.pAct 1 c0 t0 r0Cols _ (hctx.qEq 1)).mono
      (show 12 + (ctx.rcAt 1).numQueries * (2 * ctx.pAct.roundLeaves 1 + 2) ≤ 7940 by omega)
    refine (hq1.bind (m := 16120) ?_).mono (by omega)
    intro o1
    cases o1 with
    | none => exact queryBound_pure_whir () 16120
    | some p1 =>
      rcases p1 with ⟨c1, t1⟩
      have hq2 := (queryBound_qInterRound ctx.pAct 2 c1 t1 r0Cols _ (hctx.qEq 2)).mono
        (show 12 + (ctx.rcAt 2).numQueries * (2 * ctx.pAct.roundLeaves 2 + 2) ≤ 7940 by omega)
      refine (hq2.bind (m := 8180) ?_).mono (by omega)
      intro o2
      cases o2 with
      | none => exact queryBound_pure_whir () 8180
      | some p2 =>
        rcases p2 with ⟨c2, t2⟩
        have hq3 := (queryBound_qFinalRound ctx.pAct c2 t2 _ (hctx.qEq 3)).mono
          (show 10 + (ctx.rcAt 3).numQueries * (2 * ctx.pAct.roundLeaves 3 + 2) ≤ 7940 by omega)
        refine (hq3.bind (m := 18) ?_).mono (by omega)
        intro o3
        cases o3 with
        | none => exact queryBound_pure_whir () 18
        | some p3 =>
          rcases p3 with ⟨c3, t3⟩
          exact queryBound_bind_zero
            ((queryBound_qRunSumcheckRounds ctx.fln c3 t3).mono (show 2 * ctx.fln ≤ 18 by omega))
            fun _ => queryBound_pure_whir () 0

/-- Unconditional query bound `(whirVerComp ctx proof).QueryBound whirVerifierQueryBound`. -/
theorem queryBound_whirVerComp {ctx : WhirQromCtx} (hctx : ctx.OK) (proof : ByteArray) :
    (whirVerComp ctx proof).QueryBound whirVerifierQueryBound := by
  delta whirVerComp whirVerifierQueryBound
  cases TwoCursor.init proof with
  | none => exact queryBound_pure_whir () 32768
  | some p0 =>
    rcases p0 with ⟨mode, cur0⟩
    dsimp only
    by_cases hne : (mode != ctx.p.mode) = true
    · rw [ite_eq_left hne]; exact queryBound_pure_whir () 32768
    · rw [ite_eq_right hne]
      cases cur0.readFrontDigest64 with
      | none => exact queryBound_pure_whir () 32768
      | some p1 =>
        rcases p1 with ⟨cur1, root0⟩
        dsimp only
        refine ((queryBound_qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind
          (m := 32010) ?_).mono (by omega)
        intro ch0
        cases ctx.p.mode with
        | transparent =>
          delta qSetupTransparent
          refine ((queryBound_qFlush (ch0.observeDigest64 root0)).bind (m := 32005) ?_).mono (by omega)
          rintro ⟨ch1Fl, xof1⟩
          cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
          | none => exact queryBound_pure_whir () 32005
          | some p2 =>
            rcases p2 with ⟨ch2, _⟩
            dsimp only
            refine ((queryBound_qReadOod2 cur1 ch2 xof1).bind (m := 32002) ?_).mono (by omega)
            intro oOod
            cases oOod with
            | none => exact queryBound_pure_whir () 32002
            | some p3 =>
              rcases p3 with ⟨cur2, ch3⟩
              dsimp only
              refine ((queryBound_qFlush ch3).bind (m := 32000) ?_).mono (by omega)
              rintro ⟨ch3Fl, xof2⟩
              cases sampleChallengeExt5With (xofOnlyOracle xof2) ch3Fl with
              | none => exact queryBound_pure_whir () 32000
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩
                exact queryBound_qWhirCore hctx cur2 ch4 ctx.p.numCols
        | zk =>
          delta qSetupZk
          cases cur1.readFrontExt5 with
          | none => exact queryBound_pure_whir () 32010
          | some p2 =>
            rcases p2 with ⟨cur2, maskTarget⟩
            dsimp only
            refine ((queryBound_qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind (m := 32006) ?_).mono (by omega)
            intro ch2
            refine ((queryBound_qFlush ch2).bind (m := 32005) ?_).mono (by omega)
            rintro ⟨ch1Fl, xof1⟩
            cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
            | none => exact queryBound_pure_whir () 32005
            | some p3 =>
              rcases p3 with ⟨ch3, _⟩
              dsimp only
              cases sampleChallengeExt5With (xofOnlyOracle xof1) ch3 with
              | none => exact queryBound_pure_whir () 32005
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩
                dsimp only
                refine ((queryBound_qReadOod2 cur2 ch4 xof1).bind (m := 32002) ?_).mono (by omega)
                intro oOod
                cases oOod with
                | none => exact queryBound_pure_whir () 32002
                | some p5 =>
                  rcases p5 with ⟨cur3, ch5⟩
                  dsimp only
                  refine ((queryBound_qFlush ch5).bind (m := 32000) ?_).mono (by omega)
                  rintro ⟨ch5Fl, xof2⟩
                  cases sampleChallengeExt5With (xofOnlyOracle xof2) ch5Fl with
                  | none => exact queryBound_pure_whir () 32000
                  | some p6 =>
                    rcases p6 with ⟨ch6, _⟩
                    exact queryBound_qWhirCore hctx cur3 ch6 (ctx.p.numCols + 5)

/-! ### Exact Recorded-Keys Extraction from `AllQueriesInDb H D (whirVerComp ctx proof)` -/

/-- Flat witness of ALL transcript, PoW, and Merkle keys recorded in `D` for one intermediate
WHIR round `r ∈ {0, 1, 2}` starting at challenger round `rBase` (`2, 8, 14`). -/
structure InterRoundKeysInDb (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (r : Nat) (rBase : UInt64) (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5)
    (curRoot : Digest64) (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (qCount foldStartOut : Nat)
    (rd : WhirInterRoundData (whirOracleOfDb D) pAct r curIn chIn claimIn curRoot batchGamma
      zookRhoOpt qCount foldStartOut) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claim1
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D rBase 3 c0s c2s chsSc
  yRoot : WhirQromY
  hRootDb : D (absorb1Key (rBase + 4) rd.t1.state rd.nextRoot) = some yRoot
  yOod0 : WhirQromY
  yOod1 : WhirQromY
  hOod0Db : D (ext5HashKey .whirOod (rd.nextOod[0]!).2) = some yOod0
  hOod1Db : D (ext5HashKey .whirOod (rd.nextOod[1]!).2) = some yOod1
  yFl : WhirQromY
  hFlDb : D (absorb2Key (rBase + 5) (yRoot 0) (yOod0 0) (yOod1 0)) = some yFl
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c3.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDb D) rd.t3 nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (yFl 0)) = some yPow
  hPow0 : yPow 0 = dPow
  yAbsPow : WhirQromY
  hAbsPowDb : D (absorb1Key (rBase + 6) (yFl 0) (yPow 0)) = some yAbsPow
  hMetaOut : ChMeta rd.t6 (rBase + 6) (yAbsPow 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves r) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size =
        (if r == 0 then whirRound0Cols pAct.numCols zookRhoOpt *
          (2 ^ pAct.foldingFactor) * 8 else (2 ^ pAct.foldingFactor) * 40) ∧
      salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves r }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDb D pAct.mode.leafDomain (pAct.roundLeaves r) rd.queries openedRows siblings

/-- Flat witness of ALL transcript, residual, PoW, and Merkle keys recorded in `D` for Round `3`. -/
structure FinalRoundKeysInDb (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5) (curRoot : Digest64)
    (q3 : Nat) (rd : WhirFinalRoundData (whirOracleOfDb D) pAct 3 curIn chIn claimIn curRoot q3) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claimOut
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D 20 3 c0s c2s chsSc
  hResLe : rd.residual.size ≤ 512
  yRes : WhirQromY
  hResDb : D (resHashKey rd.residual hResLe) = some yRes
  y24 : WhirQromY
  h24Db : D (absorb1Key 24 rd.t1.state (yRes 0)) = some y24
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c2.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) rd.t1 .whirSumcheck rd.resBytes) nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (y24 0)) = some yPow
  hPow0 : yPow 0 = dPow
  y25 : WhirQromY
  h25Db : D (absorb1Key 25 (y24 0) (yPow 0)) = some y25
  hMetaOut : ChMeta rd.t5 25 (y25 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves 3) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size = (2 ^ pAct.foldingFactor) * 40 ∧ salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves 3 }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDb D pAct.mode.leafDomain (pAct.roundLeaves 3) rd.queries openedRows siblings

/-- Flat witness of ALL terminal sumcheck keys recorded in `D` (`fln` steps, `r = 26 .. 25+fln`). -/
structure TermKeysInDb (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
    (residual : Array GoldilocksExt5)
    (td : WhirTermData (whirOracleOfDb D) pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual) : Type where
  cursSc : Fin (pAct.logFinalPolyLen + 1) → TwoCursor
  chsSc : Fin (pAct.logFinalPolyLen + 1) → V7Challenger
  sigmasSc : Fin (pAct.logFinalPolyLen + 1) → GoldilocksExt5
  c0s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  c2s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  hTailSz : td.tail.size = pAct.logFinalPolyLen
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last pAct.logFinalPolyLen) = td.tFin ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last pAct.logFinalPolyLen) = td.claimFin
  hScStep : ∀ j : Fin pAct.logFinalPolyLen, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) td.tail[j.val]!
  hScDb : AllScStepsInDb D 25 pAct.logFinalPolyLen c0s c2s chsSc

private theorem readOodSamplesWith_eq_flush (H : WhirHashOracle) (cur : TwoCursor)
    (ch : V7Challenger) (k : Nat) :
    readOodSamplesWith H cur (chFlushWith H ch) (k + 1) = readOodSamplesWith H cur ch (k + 1) := by
  unfold readOodSamplesWith
  dsimp only
  have hloop : forIn (m := Option) [0:k + 1] (chFlushWith H ch, Array.mkEmpty (k + 1))
      (fun _ s => do
        let (t1, oodPt) ← sampleChallengeExt5With H s.1
        pure (ForInStep.yield (t1, s.2.push oodPt))) =
      forIn (m := Option) [0:k + 1] (ch, Array.mkEmpty (k + 1))
      (fun _ s => do
        let (t1, oodPt) ← sampleChallengeExt5With H s.1
        pure (ForInStep.yield (t1, s.2.push oodPt))) := by
    rw [range_zero_forIn_eq_list, range_zero_forIn_eq_list]
    have hcons : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hcons, List.forIn_cons, List.forIn_cons]
    dsimp only [Bind.bind, Option.bind]
    rw [← sampleChallengeExt5With_eq_flush]
  rw [hloop]

private theorem whirRound0Cols_le_25 {n : Nat} (hn : n = 20) (o : Option GoldilocksExt5) :
    whirRound0Cols n o ≤ 25 := by subst hn; cases o <;> simp [whirRound0Cols]

private theorem qObserveTagged_allInDb_ex {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    ∃ y : WhirQromY,
      D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = some y ∧
      (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDb D) ch dom bs ∧
      (whirOracleOfDb D).hashBytes dom bs = y 0 :=
  ⟨_, qObserveTagged_allInDb hdom hsz hAll⟩

private theorem qFlush_allInDb_ex {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {r r' : UInt64} {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hr : r + 1 = r') (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r' st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    ∃ y : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r' st pend) hsz)) = some y ∧
      (qFlush ch).run H = (chFlushWith (whirOracleOfDb D) ch, fun i => y i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDb D) ch) r' (y 0) ByteArray.empty := by
  subst hr; exact ⟨_, qFlush_allInDb hm hne hsz hAll⟩

private theorem qPowFlush_allInDb_ex {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r r1 r2 : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hr1 : r + 1 = r1) (hr2 : r + 2 = r2) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r1 st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDb D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    ∃ yF yP yA : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r1 st pend) hsz)) = some yF ∧
      D (powKey nonce.val (yF 0)) = some yP ∧
      D (absorb1Key r2 (yF 0) (yP 0)) = some yA ∧
      tPow = chFlushWith (whirOracleOfDb D) ch ∧ dPow = yP 0 ∧
      (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDb D) t4, fun i => yP i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDb D) t4) r2 (yA 0) ByteArray.empty := by
  subst hr1; subst hr2; exact ⟨_, _, _, qPowFlush_allInDb hm hne hsz hpowDig ht4 hAll⟩

private theorem qInterRound_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromCtx} (hctx : ctx.OK)
    (r : Fin 4) (_hrLt : r.val < 3) (rBase : UInt64)
    (hrSc : ∀ j : Fin 3, isWhirAbsSqzRound (rBase + (j.val + 1).toUInt64) = true)
    (hrRoot : isWhirAbsSqzRound (rBase + 4) = true)
    (hrPow : isWhirPowRound (rBase + 6) = true)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {foldStartOut : Nat}
    (hmIn : ChMeta chIn rBase stIn ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirInterRoundData (whirOracleOfDb D) ctx.pAct r.val curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt r).numQueries foldStartOut)
    (hAll : AllQueriesInDb H D (qInterRound ctx.pAct r.val curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    (qInterRound ctx.pAct r.val curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (rd.c5, rd.t6) ∧
    Nonempty (InterRoundKeysInDb D ctx.pAct r.val rBase curIn chIn claimIn curRoot batchGamma zookRhoOpt
      (ctx.rcAt r).numQueries foldStartOut rd) := by
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2 : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hcols20 : ctx.pAct.numCols = 20 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.numCols20
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDb D)
        (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  delta qInterRound at hAll ⊢
  rw [hctx.qEq r] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb hNoCol 3 rBase stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL hrSc (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  rw [rd.hroot] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hFlR, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hmNR : ChMeta (rd.t1.observeDigest64 rd.nextRoot) (rBase + 3) rd.t1.state
      (digest64Bytes rd.nextRoot) :=
    observeDigest64_meta_empty (by simpa using hmT1) rd.nextRoot
  have hneNR : (digest64Bytes rd.nextRoot).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hr4eq : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  obtain ⟨yRoot, hDRoot, hRunFlR, hmFlR⟩ :=
    qFlush_allInDb_ex hmNR hr4eq hneNR (absorbMsg_digest64_size_le (rBase + 4) _ _) hFlR
  rw [hRunFlR] at hCont2; dsimp only at hCont2
  rw [run_bind_whir, hRunFlR]; dsimp only
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDb D) rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2]; exact rd.hoods
  have hoods2Fl : readOodSamplesWith (whirOracleOfDb D) rd.c2
      (chFlushWith (whirOracleOfDb D) (rd.t1.observeDigest64 rd.nextRoot)) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by
    rw [readOodSamplesWith_eq_flush]; exact hoods2
  have hXofR := xofOnlyOracle_eq_db_abs hNoCol hrRoot hDRoot
  obtain ⟨yOod0, yOod1, hDO0, hDO1, hRunOod, hmT3⟩ :=
    qReadOod2_allInDb hmFlR hXofR hoods2Fl hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunOod]; dsimp only
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq r]; have := hctx.qpowPos r; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont3 ⊢; dsimp only at hCont3 ⊢
  obtain ⟨hPowAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hnePair : (digest64PairBytes (yOod0 0) (yOod1 0)).size ≠ 0 := by
    rw [digest64PairBytes_size]; decide
  have hr5eq : rBase + 4 + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr6eq : rBase + 4 + 2 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨yFl, yPow, yAbsPow, hDFl, hDPow, hDAbsPow, htPowEq, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex hmT3 hr5eq hr6eq hnePair (absorbMsg_digest64Pair_size_le (rBase + 5) _ _ _)
      hpowDig ht4Eq hPowAll
  rw [hRunPow] at hCont4; dsimp only at hCont4
  rw [run_bind_whir, hRunPow]; dsimp only
  have hXofPow := xofOnlyOracle_eq_db_pow hNoCol hrPow hDAbsPow hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDb D) rd.t4) (ctx.pAct.roundLeaves r.val) (ctx.rcAt r).numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (hctx.qPos r)]
    exact rd.hqs
  rw [hqsXof] at hCont4 ⊢
  dsimp only at hCont4 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen
  rw [hk3, h23, hr0Cols] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  have hparseEq : openedRows.size = rd.queries.size ∧
      (∀ i (hi : i < rd.queries.size), ∃ lf salt,
        openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
        rd.payloads[i]!.size =
          (if r.val == 0 then whirRound0Cols ctx.pAct.numCols zookRhoOpt *
            (2 ^ ctx.pAct.foldingFactor) * 8 else (2 ^ ctx.pAct.foldingFactor) * 40) ∧
        salt.size = ctx.pAct.zkSaltBytes) := by
    refine ⟨horSz, fun i hi => ?_⟩
    obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
    refine ⟨lf, salt, hor, hlf, ?_, hs⟩
    rw [hk3, h23, hr0Cols]; exact hp
  rw [hparse] at hCont4 ⊢; dsimp only at hCont4 ⊢
  have hqSz : rd.queries.size = (ctx.rcAt r).numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont4 ⊢
  obtain ⟨hMkAll, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hmrLe : whirRound0Cols ctx.pAct.numCols zookRhoOpt ≤ 25 :=
    whirRound0Cols_le_25 hcols20 zookRhoOpt
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hparseEq.2 i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hk3, h23]
    split_ifs <;> (unfold whirMaxHashBytes; omega)
  have hMkDb := prunedOpeningM_allInDb hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos r) hmT4Fl rd.hqs
  rw [run_bind_whir, ← sampleChallengeExt5With_congr_flushed hmT5 hXofPow, rd.hshift]; dsimp only
  have hflT5 : chFlushWith (whirOracleOfDb D) rd.t5 = rd.t5 := chFlushWith_eq_of_empty hmT5.2.2.2.2
  have hmT6 := sampleChallengeExt5With_meta (by rwa [hflT5]) rd.hshift
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, yRoot := yRoot, hRootDb := hDRoot, yOod0 := yOod0, yOod1 := yOod1,
    hOod0Db := hDO0, hOod1Db := hDO1, yFl := yFl, hFlDb := hDFl,
    nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    yAbsPow := yAbsPow, hAbsPowDb := hDAbsPow, hMetaOut := hmT6,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨hparseEq.1, hqsLt, hparseEq.2, hvm⟩, hMkDb := hMkDb }⟩⟩

private theorem qFinalRound_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromCtx} (hctx : ctx.OK)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64}
    (hmIn : ChMeta chIn 20 stIn ByteArray.empty)
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 curIn chIn claimIn curRoot ctx.rc3.numQueries)
    (hAll : AllQueriesInDb H D (qFinalRound ctx.pAct curIn chIn)) :
    (qFinalRound ctx.pAct curIn chIn).run H = some (rd.c5, rd.t5) ∧
    Nonempty (FinalRoundKeysInDb D ctx.pAct curIn chIn claimIn curRoot ctx.rc3.numQueries rd) := by
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDb D)
        (observeTaggedWith (whirOracleOfDb D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrSc3 : ∀ j : Fin 3, isWhirAbsSqzRound (20 + (j.val + 1).toUInt64) = true := by
    intro j; fin_cases j <;> decide
  have hq3 : ctx.pAct.queries[3]? = some ctx.rc3.numQueries := hctx.qEq 3
  delta qFinalRound at hAll ⊢
  rw [hq3] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb hNoCol 3 20 stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL hrSc3 (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  obtain ⟨cursRes, hr0, hrL, hrSt⟩ := rd.hresRead
  have hReadRes := qReadResCoeffs_eq_of_extract (2 ^ ctx.pAct.logFinalPolyLen) rd.c1 rd.c2
    ByteArray.empty cursRes rd.hresSz hr0 hrL hrSt
  have hResBytesEq : rd.residual.toList.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty =
      encodeExt5Arr rd.residual := by
    unfold encodeExt5Arr; rw [← Array.foldl_toList]
  have hRdResBytes : rd.resBytes = encodeExt5Arr rd.residual := rd.hresBytes
  rw [hResBytesEq] at hReadRes
  rw [hReadRes] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hObsAll, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hResLe : rd.residual.size ≤ 512 := by
    rw [rd.hresSz]
    have hfl : ctx.pAct.logFinalPolyLen ≤ 9 := hctx.flnLe9
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfl).trans (by decide)
  obtain ⟨yRes, hDRes, hRunObs, hHObs⟩ := qObserveTagged_allInDb_ex
    (by decide : Blake2bDomain.whirSumcheck ≠ .whirSqueeze) (resArrBytes_size_le hResLe) hObsAll
  rw [hRunObs] at hCont2
  rw [run_bind_whir, hRunObs]
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq 3]; have := hctx.qpowPos 3; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont2 ⊢; dsimp only at hCont2 ⊢
  obtain ⟨hPowAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hmT2 : ChMeta (observeTaggedWith (whirOracleOfDb D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual))
      23 rd.t1.state (digest64Bytes (yRes 0)) := by
    unfold observeTaggedWith; rw [hHObs]
    exact observeDigest64_meta_empty (by simpa using hmT1) _
  have hneResD : (digest64Bytes (yRes 0)).size ≠ 0 := by
    rw [digest64Bytes_size]; decide
  have hpowDig' : powDigestWith (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual)) nonce =
      (tPow, dPow) := by rw [← hRdResBytes]; exact hpowDig
  have h231 : (23 : UInt64) + 1 = 24 := rfl
  have h232 : (23 : UInt64) + 2 = 25 := rfl
  obtain ⟨y24, yPow, y25, hD24, hDPow, hD25, _, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex hmT2 h231 h232 hneResD (absorbMsg_digest64_size_le 24 _ _) hpowDig' ht4Eq hPowAll
  rw [hRunPow] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunPow]; dsimp only
  have hXofPow := xofOnlyOracle_eq_db_pow hNoCol (by decide : isWhirPowRound 25 = true) hD25 hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDb D) rd.t4) (ctx.pAct.roundLeaves 3) ctx.rc3.numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (show 0 < ctx.rc3.numQueries from hctx.qPos 3)]
    exact rd.hqs
  rw [hqsXof] at hCont3 ⊢
  dsimp only at hCont3 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen; rw [hk3, h23] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  rw [hparse] at hCont3 ⊢; dsimp only at hCont3 ⊢
  have hqSz : rd.queries.size = ctx.rc3.numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont3 ⊢
  obtain ⟨hMkAll, _⟩ := allQueriesInDb_bind.mp hCont3
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hrowProps i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
  have hMkDb := prunedOpeningM_allInDb hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos 3) hmT4Fl rd.hqs
  rw [run_bind_whir]
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, hResLe := hResLe, yRes := yRes, hResDb := hDRes,
    y24 := y24, h24Db := hD24, nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    y25 := y25, h25Db := hD25, hMetaOut := hmT5,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨horSz, hqsLt, fun i hi => by
      obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
      exact ⟨lf, salt, hor, hlf, by rw [hk3, h23]; exact hp, hs⟩, hvm⟩,
    hMkDb := hMkDb }⟩⟩

private theorem shapeValid_zkSaltBytes_le {ctx : WhirQromCtx} (hctx : ctx.OK) :
    ctx.pAct.zkSaltBytes ≤ 64 := by
  have hs := hctx.shapeOk
  unfold WhirParams.shapeValid at hs
  simp only [Bool.and_eq_true] at hs
  have htail := hs.2
  unfold WhirQromCtx.pAct
  cases hm : ctx.p.mode
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [beq_iff_eq] at htail; omega
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at htail
    change ctx.p.zkSaltBytes ≤ 64; omega

private theorem qWhirCore_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromCtx} (hctx : ctx.OK)
    {curInit : TwoCursor} {chInit : V7Challenger} {stInit : Digest64}
    {evalPoint : Array GoldilocksExt5} {claimInit : GoldilocksExt5} {root0 : Digest64}
    {batchGamma : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hmInit : ChMeta chInit 2 stInit ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hcore : verifyWhirCoreWith (whirOracleOfDb D) ctx.pAct curInit chInit evalPoint claimInit root0
      batchGamma baseOods combRand zookRhoOpt = true)
    (hAll : AllQueriesInDb H D (qWhirCore ctx curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    ∃ (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 curInit chInit claimInit root0
        batchGamma zookRhoOpt ctx.rc0.numQueries ctx.pAct.foldingFactor)
      (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
        batchGamma zookRhoOpt ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
      (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
        batchGamma zookRhoOpt ctx.rc2.numQueries
        (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
      (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
        ctx.rc3.numQueries)
      (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut
        baseOods combRand
        (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
        ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
      Nonempty (InterRoundKeysInDb D ctx.pAct 0 2 curInit chInit claimInit root0 batchGamma zookRhoOpt
        ctx.rc0.numQueries ctx.pAct.foldingFactor rd0) ∧
      Nonempty (InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma
        zookRhoOpt ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1) ∧
      Nonempty (InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma
        zookRhoOpt ctx.rc2.numQueries
        (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2) ∧
      Nonempty (FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3) ∧
      Nonempty (TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 evalPoint rd3.claimOut baseOods combRand
        (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
        ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td) := by
  have hnr4 : ctx.pAct.numRounds = 4 := by
    unfold WhirQromCtx.pAct; cases ctx.p.mode <;> exact hctx.numRounds4
  have hsaltLe := shapeValid_zkSaltBytes_le hctx
  obtain ⟨rd0, rd1, rd2, rd3, td, _⟩ := verifyWhirCoreWith_full4_extract hnr4
    (hctx.qEq 0) (hctx.qEq 1) (hctx.qEq 2) (hctx.qEq 3) hcore
  delta qWhirCore at hAll
  obtain ⟨hA0, hC1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hR0, ⟨k0⟩⟩ := qInterRound_allInDb hNoCol hctx 0 (by decide) 2
    (fun j => by fin_cases j <;> decide) (by decide) (by decide) hmInit hr0Cols hsaltLe rd0 hA0
  change (qInterRound ctx.pAct 0 _ _ _).run H = _ at hR0
  rw [hR0] at hC1; dsimp only at hC1
  obtain ⟨hA1, hC2⟩ := allQueriesInDb_bind.mp hC1
  obtain ⟨hR1, ⟨k1⟩⟩ := qInterRound_allInDb hNoCol hctx 1 (by decide) 8
    (fun j => by fin_cases j <;> decide) (by decide) (by decide) k0.hMetaOut hr0Cols hsaltLe rd1 hA1
  change (qInterRound ctx.pAct 1 _ _ _).run H = _ at hR1
  rw [hR1] at hC2; dsimp only at hC2
  obtain ⟨hA2, hC3⟩ := allQueriesInDb_bind.mp hC2
  obtain ⟨hR2, ⟨k2⟩⟩ := qInterRound_allInDb hNoCol hctx 2 (by decide) 14
    (fun j => by fin_cases j <;> decide) (by decide) (by decide) k1.hMetaOut hr0Cols hsaltLe rd2 hA2
  change (qInterRound ctx.pAct 2 _ _ _).run H = _ at hR2
  rw [hR2] at hC3; dsimp only at hC3
  obtain ⟨hA3, hC4⟩ := allQueriesInDb_bind.mp hC3
  obtain ⟨hR3, ⟨k3⟩⟩ := qFinalRound_allInDb hNoCol hctx k2.hMetaOut hsaltLe rd3 hA3
  rw [hR3] at hC4; dsimp only at hC4
  obtain ⟨hAT, _⟩ := allQueriesInDb_bind.mp hC4
  obtain ⟨hTailSz, cursT, chsT, sigsT, c0T, c2T, hc0, hcL, hch0, hchL, hsig0, hsigL, hstT⟩ :=
    runSumcheckRoundsWith_extract td.hsc
  have hstT' : ∀ j : Fin ctx.pAct.logFinalPolyLen, ∃ cMid,
      (cursT j.castSucc).readFrontExt5 = some (cMid, c0T j) ∧
      cMid.readFrontExt5 = some (cursT j.succ, c2T j) ∧
      sampleChallengeExt5With (whirOracleOfDb D)
        (observeTaggedWith (whirOracleOfDb D) (chsT j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0T j) (c2T j))) = some (chsT j.succ, td.tail[j.val]!) ∧
      sigsT j.succ = sumcheckEvalDeg2 (c0T j)
        (sumcheckRecoverC1 (sigsT j.castSucc) (c0T j) (c2T j)) (c2T j) td.tail[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hstT j
    have haE : td.tail[j.val]'(by omega) = td.tail[j.val]! := (getElem!_pos td.tail j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrTerm : ∀ j : Fin ctx.fln, isWhirAbsSqzRound ((25 : UInt64) + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 9 := lt_of_lt_of_le j.isLt hctx.flnLe9
    have htn : ((25 : UInt64) + (j.val + 1).toUInt64).toNat = 26 + j.val := by
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRound
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, htn]
    exact Or.inr ⟨by omega, by omega⟩
  obtain ⟨_, _, hScDbT⟩ := qRunSumcheckRounds_allInDb hNoCol ctx.fln 25 (k3.y25 0) rd3.c5 td.cFin
    rd3.t5 td.tFin chsT cursT c0T c2T (fun j => td.tail[j.val]!)
    k3.hMetaOut hc0 hcL hch0 hchL hrTerm
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hstT' j; exact ⟨c, a, b, d⟩) hAT
  exact ⟨rd0, rd1, rd2, rd3, td, ⟨k0⟩, ⟨k1⟩, ⟨k2⟩, ⟨k3⟩, ⟨{
    cursSc := cursT, chsSc := chsT, sigmasSc := sigsT, c0s := c0T, c2s := c2T,
    hTailSz := hTailSz, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩,
    hScStep := hstT', hScDb := hScDbT }⟩⟩

private theorem qSetupTransparent_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {cur1 cur2 : TwoCursor} {ch0 ch2 ch3 ch4 : V7Challenger} {root0 : Digest64}
    {batchGamma combRand : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hgamma : sampleChallengeExt5With (whirOracleOfDb D) (ch0.observeDigest64 root0) = some (ch2, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDb D) cur1 ch2 ctx.p.oodSamples = some (cur2, ch3, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, combRand))
    (hAll : AllQueriesInDb H D (qSetupTransparent ctx cur1 ch0 root0)) :
    ∃ (y1 yO0 yO1 y2 : WhirQromY),
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCore ctx cur2 ch4 ctx.p.numCols) := by
  delta qSetupTransparent at hAll
  have hmObs : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hFl1, hCont2⟩ := allQueriesInDb_bind.mp hAll
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex hmObs h01
    (by rw [digest64Bytes_size]; decide) (absorbMsg_digest64_size_le 1 _ _) hFl1
  rw [hRunFl1] at hCont2; dsimp only at hCont2
  have hXof1 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 1 = true) hD1
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDb D) (ch0.observeDigest64 root0)) = some (ch2, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hgamma
  rw [hgammaXof] at hCont2; dsimp only at hCont2
  have hmCh2 := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDb D) cur1 ch2 2 = some (cur2, ch3, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh3⟩ := qReadOod2_allInDb hmCh2 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  obtain ⟨hFl2, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex hmCh3 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont4; dsimp only at hCont4
  have hXof2 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 2 = true) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDb D) ch3) = some (ch4, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont4; dsimp only at hCont4
  exact ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, sampleChallengeExt5With_meta hmFl2 hcomb, hCont4⟩

private theorem qSetupZk_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    {cur1 cur2 cur3 : TwoCursor} {ch0 ch3 ch4 ch5 ch6 : V7Challenger} {root0 : Digest64}
    {maskTarget zookRho batchGamma combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hmask : cur1.readFrontExt5 = some (cur2, maskTarget))
    (hrho : sampleChallengeExt5With (whirOracleOfDb D)
      (observeTaggedWith (whirOracleOfDb D) (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)) = some (ch3, zookRho))
    (hgamma : sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDb D) cur2 ch4 ctx.p.oodSamples = some (cur3, ch5, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDb D) ch5 = some (ch6, combRand))
    (hAll : AllQueriesInDb H D (qSetupZk ctx cur1 ch0 root0)) :
    ∃ (yMask y1 yO0 yO1 y2 : WhirQromY),
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCore ctx cur3 ch6 (ctx.p.numCols + 5)) := by
  delta qSetupZk at hAll
  rw [hmask] at hAll; dsimp only at hAll
  have hmObsR : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hMaskAll, hCont2⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨yMask, hDMask, hRunMask, hHMask⟩ :=
    qObserveTagged_allInDb_ex (by decide) (ext5Bytes_size_le _) hMaskAll
  rw [hRunMask] at hCont2
  set ch2 := observeTaggedWith (whirOracleOfDb D) (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  have hmCh2 : ChMeta ch2 0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    dsimp only [ch2]; unfold observeTaggedWith; rw [hHMask]
    exact observeDigest64_meta_one hmObsR _
  obtain ⟨hFl1, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex hmCh2 h01
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 1 _ _ _) hFl1
  rw [hRunFl1] at hCont3; dsimp only at hCont3
  have hXof1 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 1 = true) hD1
  have hrhoXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDb D) ch2) = some (ch3, zookRho) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hrho
  rw [hrhoXof] at hCont3; dsimp only at hCont3
  have hmCh3 := sampleChallengeExt5With_meta hmFl1 hrho
  have hflCh3 : chFlushWith (whirOracleOfDb D) ch3 = ch3 := chFlushWith_eq_of_empty hmCh3.2.2.2.2
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch3 =
      some (ch4, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh3 hXof1]
    exact hgamma
  rw [hgammaXof] at hCont3; dsimp only at hCont3
  have hmCh4 := sampleChallengeExt5With_meta (by rwa [hflCh3]) hgamma
  obtain ⟨hOodAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hoods2 : readOodSamplesWith (whirOracleOfDb D) cur2 ch4 2 = some (cur3, ch5, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh5⟩ := qReadOod2_allInDb hmCh4 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont4; dsimp only at hCont4
  obtain ⟨hFl2, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex hmCh5 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont5; dsimp only at hCont5
  have hXof2 := xofOnlyOracle_eq_db_abs hNoCol (by decide : isWhirAbsSqzRound 2 = true) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDb D) ch5) = some (ch6, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont5; dsimp only at hCont5
  exact ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2,
    sampleChallengeExt5With_meta hmFl2 hcomb, hCont5⟩

/-- **Full Transparent Key-Recording Theorem (`whirVerComp_records_all_keys_transparent`):**
If `¬ DbHasCollision whirObs D`, `verifyTransparentMultiWith (whirOracleOfDb D) = true`, and
`AllQueriesInDb H D (whirVerComp ctx proof)`, then EVERY Setup, Round `0..3`, PoW, Merkle,
and Terminal Sumcheck key is genuinely recorded in `D`! -/
theorem whirVerComp_records_all_keys_transparent {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    {proof : ByteArray}
    (hacc : verifyTransparentMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerComp ctx proof)) :
    ∃ (cur0 cur1 cur2 : TwoCursor) (ch2 ch3 ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDb D) (ch0.observeDigest64 root0) = some (ch2, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDb D) cur1 ch2 ctx.p.oodSamples = some (cur2, ch3, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        (∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      ∃ (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 cur2 ch4 claim0 root0
          batchGamma none ctx.rc0.numQueries ctx.pAct.foldingFactor)
        (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
          batchGamma none ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
          batchGamma none ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
          ctx.rc3.numQueries)
        (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 ctx.evalPointArr rd3.claimOut
          baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
        Nonempty (InterRoundKeysInDb D ctx.pAct 0 2 cur2 ch4 claim0 root0 batchGamma none
          ctx.rc0.numQueries ctx.pAct.foldingFactor rd0) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma
          none ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma
          none ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2) ∧
        Nonempty (FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3) ∧
        Nonempty (TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 ctx.evalPointArr rd3.claimOut baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td) := by
  obtain ⟨_, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0,
    batchGamma, baseOods, combRand, hcur0, hroot0, hgamma, hoods, hcomb, hcl0, hcore⟩ :=
    verifyTransparentMultiWith_guards_full hacc
  have hinitT : TwoCursor.init proof = some (.transparent, cur0) :=
    (twoCursor_init_transparent_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerComp at hAll
  rw [hinitT, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr)
      0 (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr).state
      ByteArray.empty := chInitWith_meta _ _
  obtain ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, hmCh4, hCont4⟩ :=
    qSetupTransparent_allInDb hNoCol hctx hm0 hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDb D) ctx.pAct cur2 ch4 ctx.evalPointArr claim0
      root0 batchGamma baseOods combRand none = true := by rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols none =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]
  have hContCore : AllQueriesInDb H D (qWhirCore ctx cur2 ch4
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont4
  obtain ⟨rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩ :=
    qWhirCore_allInDb hNoCol hctx hmCh4 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    y1, yO0, yO1, y2, hcur0, hroot0, hD1, hDO0, hDO1, hD2, hmCh4, hgamma, hoods, hcomb, hcl0,
    rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩

/-- **Full ZK Key-Recording Theorem (`whirVerComp_records_all_keys_zk`):**
If `¬ DbHasCollision whirObs D`, `verifyZkMultiWith (whirOracleOfDb D) = true`, and
`AllQueriesInDb H D (whirVerComp ctx proof)`, then EVERY Setup (incl. `maskTarget`), Round `0..3`,
PoW, Merkle, and Terminal Sumcheck key is genuinely recorded in `D`! -/
theorem whirVerComp_records_all_keys_zk {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {proof : ByteArray}
    (hacc : verifyZkMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerComp ctx proof)) :
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (maskTarget zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (yMask y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr
      let ch2 := observeTaggedWith (whirOracleOfDb D) (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch3 = some (ch4, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDb D) cur2 ch4 ctx.p.oodSamples = some (cur3, ch5, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDb D) ch5 = some (ch6, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      ∃ (rd0 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 0 cur3 ch6 claim0 root0
          batchGamma (some zookRho) ctx.rc0.numQueries ctx.pAct.foldingFactor)
        (rd1 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 1 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot
          batchGamma (some zookRho) ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd2 : WhirInterRoundData (whirOracleOfDb D) ctx.pAct 2 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot
          batchGamma (some zookRho) ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor))
        (rd3 : WhirFinalRoundData (whirOracleOfDb D) ctx.pAct 3 rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot
          ctx.rc3.numQueries)
        (td : WhirTermData (whirOracleOfDb D) ctx.pAct rd3.c5 rd3.t5 (ctx.evalPointArr.push GoldilocksExt5.zero)
          rd3.claimOut baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual),
        Nonempty (InterRoundKeysInDb D ctx.pAct 0 2 cur3 ch6 claim0 root0 batchGamma (some zookRho)
          ctx.rc0.numQueries ctx.pAct.foldingFactor rd0) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 1 8 rd0.c5 rd0.t6 rd0.claimOut rd0.nextRoot batchGamma
          (some zookRho) ctx.rc1.numQueries (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd1) ∧
        Nonempty (InterRoundKeysInDb D ctx.pAct 2 14 rd1.c5 rd1.t6 rd1.claimOut rd1.nextRoot batchGamma
          (some zookRho) ctx.rc2.numQueries
          (ctx.pAct.foldingFactor + ctx.pAct.foldingFactor + ctx.pAct.foldingFactor) rd2) ∧
        Nonempty (FinalRoundKeysInDb D ctx.pAct rd2.c5 rd2.t6 rd2.claimOut rd2.nextRoot ctx.rc3.numQueries rd3) ∧
        Nonempty (TermKeysInDb D ctx.pAct rd3.c5 rd3.t5 (ctx.evalPointArr.push GoldilocksExt5.zero) rd3.claimOut
          baseOods combRand
          (((rd0.roundAlphas ++ rd1.roundAlphas) ++ rd2.roundAlphas) ++ rd3.roundAlphas)
          ((rd0.gluedAdded ++ rd1.gluedAdded) ++ rd2.gluedAdded) rd3.residual td) := by
  obtain ⟨_, _, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6,
    claim0, root0, maskTarget, zookRho, batchGamma, baseOods, combRand, hcur0, hroot0, hmask,
    hrho, hgamma, hoods, hcomb, hcl0, hcore⟩ := verifyZkMultiWith_guards_full hacc
  have hinitZ : TwoCursor.init proof = some (.zk, cur0) :=
    (twoCursor_init_zk_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerComp at hAll
  rw [hinitZ, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr)
      0 (initWhirChallengerMultiWith (whirOracleOfDb D) ctx.p ctx.evalPointArr ctx.targetsArr).state
      ByteArray.empty := chInitWith_meta _ _
  obtain ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hCont5⟩ :=
    qSetupZk_allInDb hNoCol hctx hm0 hmask hrho hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDb D) ctx.pAct cur3 ch6
      (ctx.evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
      (some zookRho) = true := by rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols (some zookRho) =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]; rfl
  have hContCore : AllQueriesInDb H D (qWhirCore ctx cur3 ch6
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont5
  obtain ⟨rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩ :=
    qWhirCore_allInDb hNoCol hctx hmCh6 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho,
    batchGamma, baseOods, combRand, yMask, y1, yO0, yO1, y2,
    hcur0, hroot0, hmask, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hrho, hgamma, hoods, hcomb, hcl0,
    rd0, rd1, rd2, rd3, td, k0, k1, k2, k3, kt⟩

/-! ## 6. `runVerifierInQrom` & Unconditional QROM Reduction (Discharging `Nv`!) -/

/-- **Concrete QROM Experiment with `Nv`-Query Reversible Classical WHIR Verifier (`runVerifierInQrom`):**
Runs an arbitrary `Q`-query quantum adversary `(advU, ψ0)` against the standard XOR quantum
random oracle `permOracleV whirOpY`, followed by the `Nv`-query reversible classical verifier
`verUOfComp (fun a => whirVerComp ctx (proofOf a)) whirX0 whirY0 Nv` and finalization
`verFinalOfComp whirX0 Nv` in Zhandry's compressed-oracle representation. -/
noncomputable def runVerifierInQrom {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromCtx)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QState (COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg (fun a => whirVerComp ctx (proofOf a)) whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv)
      (Q + Nv))

/-- `liftAdv U` preserves the Born probability of any database-only predicate `P : (X → Option Y) → Prop`. -/
theorem measProb_db_liftAdv {A X Y : Type*} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y]
    {U : QState A → QState A} (hU : IsUnitary U)
    (P : (X → Option Y) → Prop) [DecidablePred P]
    (ψ : QState (COState A X Y)) :
    measProb (fun s : COState A X Y => P s.2) (liftAdv U ψ) =
      measProb (fun s : COState A X Y => P s.2) ψ := by
  unfold measProb
  simp only [sqNorm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hP : P D
  · simp only [proj, hP, ↓reduceIte]
    exact hU.preserve_sqNorm (fun a => ψ (a, D))
  · simp [proj, hP]

private theorem stdRun_ver_support_spec {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromCtx) (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (WhirQromX × (WhirQromY × W_aux)))
    (Q Nv : ℕ) (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY)
    (hne : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp (fun a => whirVerComp ctx (proofOf a)) whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val (whirVerComp ctx (proofOf (verSavedAdv s)))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0)) := by
  let comp := fun a => whirVerComp ctx (proofOf a)
  have hAdvExt : ∀ j, IsUnitary (liftAdvStep (Nv := Nv) (advU j)) := fun j =>
    isUnitary_liftAdvStep (hAdvU j)
  have hVerU : ∀ j, IsUnitary (verUOfComp comp whirX0 whirY0 Nv j) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  set M : ℝ := (Fintype.card (WhirQromX → WhirQromY) : ℝ)
  have hpt : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) =
      verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
        (permOracleV whirOpY)
        (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s /
        ((Real.sqrt M : ℝ) : ℂ) := by
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' =>
        stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
            (verUOfComp comp whirX0 whirY0 Nv))
          (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) =
        c • runWithOracle H (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
            (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvExt hVerU) (isUnitary_permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Nv, div_eq_inv_mul]
      rfl
    change verFinalOfComp whirX0 Nv (fun a' =>
      stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) s = _
    rw [hfn, hVerFin.map_smul, div_eq_inv_mul]; rfl
  have hne' : verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
      (permOracleV whirOpY)
      (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s ≠ 0 := by
    intro hz; apply hne; rw [hpt, hz, zero_div]
  rw [verFinal_runWithOracle_verUOfComp_eq_perm] at hne'
  let π := verFullPerm comp whirOpY whirX0 whirY0 Nv H
  let pre := π.symm s
  have hpre_reg : pre.2.2.2 = verRegInit whirX0 whirY0 Nv := by
    by_contra hnot; apply hne'
    change runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
      (liftAdvInit whirX0 whirY0 Nv ψ0) Q pre = 0
    rw [runWithOracle_liftAdvStep whirOpY whirX0 whirY0 Nv H hAdvU ψ0 Q pre]; simp [hnot]
  have hs_eq : s = π (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
    have hpre_eq : pre = (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
      rcases pre with ⟨xP, yP, wP, rP⟩; dsimp only at hpre_reg; rw [hpre_reg]
    rw [← hpre_eq]; exact (π.apply_symm_apply s).symm
  have hspec := verFullPerm_spec comp whirOpY whirX0 whirY0 whirOpY_zero Nv H (pre.1, (pre.2.1, pre.2.2.1))
  rw [← hs_eq] at hspec
  rw [hspec.1]
  exact hspec.2

/-- **Unconditional QROM Reduction Theorem (`runVerifierInQrom_measProb_le`):**
For ANY `Q`-query quantum adversary `(advU, ψ0)`, ANY verifier query budget `Nv ≥ whirVerifierQueryBound`
with `Q + Nv ≤ 2 ^ 128`, and ANY event `Forge` on `COState (VerState ...) WhirQromX WhirQromY`:
if `AllQueriesInDb H D (whirVerComp ctx (proofOf (verSavedAdv s)))` and `Forge (s, D)` imply
`WhirDbBad ctx D`, then:
`measProb Forge (runVerifierInQrom ctx proofOf hAdvU hψ0 Q Nv) ≤ (63 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`! -/
theorem runVerifierInQrom_measProb_le {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromCtx} (hctx : ctx.OK)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop)
    [DecidablePred Forge]
    (hRed : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (D : WhirQromX → Option WhirQromY),
      (∃ H : WhirQromX → WhirQromY,
        AllQueriesInDb H D (whirVerComp ctx (proofOf (verSavedAdv s)))) →
      Forge (s, D) → WhirDbBad ctx D) :
    measProb Forge (runVerifierInQrom ctx proofOf hAdvU hψ0 Q Nv) ≤
      (63 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  let comp := fun a => whirVerComp ctx (proofOf a)
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp whirX0 whirY0 Nv k) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit whirX0 whirY0 Nv ψ0) :=
    isUnitState_liftAdvInit whirX0 whirY0 Nv hψ0
  set coAlg := verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv
  set ψ_co := runVerifierInQrom ctx proofOf hAdvU hψ0 Q Nv
  set φ_std : QState (StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
    liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv))
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, runVerifierInQrom, φ_std, coAlg, verCOAlg]
    rw [decompAll_liftAdv hVerFin,
      decompAll_runAlg_eq_embedStd (isUnitary_permOracleV whirOpY) _ (fun _ => rfl)
        (liftAdvInit whirX0 whirY0 Nv ψ0) rfl (Q + Nv),
      liftAdv_embedStd hVerFin]
    rfl
  have hφ_unit : IsUnitState φ_std :=
    (isUnitary_liftAdvStd hVerFin).preserve_unit
      (isUnitState_stdRun (isUnitary_combinedSteps Q hAdvExt hVerU)
        (isUnitary_permOracleV whirOpY) hψ0Ext (Q + Nv))
  let ErrRec : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop :=
    fun st => True ∧ ∃ (k : Fin Nv) (p : WhirQromX × WhirQromY),
      verTranscript st.1 k = some p ∧ st.2 p.1 ≠ some p.2
  have hCons : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY),
      φ_std (s, H) ≠ 0 → ∀ (k : Fin Nv) (p : WhirQromX × WhirQromY),
        verTranscript s k = some p → H p.1 = p.2 := by
    intro s H hne k p hp
    have hsp := (stdRun_ver_support_spec ctx proofOf hAdvU ψ0 Q Nv s H hne).2 k
    unfold verTranscript at hp
    cases htk : verTrX s k with
    | none => simp [htk] at hp
    | some x =>
      simp only [htk, Option.map_some, Option.some.injEq] at hp
      subst hp; rw [htk, Option.getD_some] at hsp; exact hsp.symm
  -- Support lemma: any `(s, D)` in the support of `ψ_co` has some `H` with `φ_std (s, H) ≠ 0`.
  have hSupp : ∀ s D, ψ_co (s, D) ≠ 0 → ∃ H : WhirQromX → WhirQromY, φ_std (s, H) ≠ 0 := by
    intro s D hne
    by_contra hall
    push Not at hall
    have hzeroEmb : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) (embedStd φ_std) = 0 := by
      rw [measProb_embedStd _ (fun st => st.1 = s) (fun st => st.1 = s) (fun _ _ => Iff.rfl)]
      rw [measProb, sqNorm]
      refine Finset.sum_eq_zero fun ⟨a, H⟩ _ => ?_
      by_cases ha : a = s
      · subst ha; simp [proj, hall H]
      · simp [proj, ha]
    have hzeroCo : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co = 0 := by
      rw [← measProb_adv_decompAll (P := fun a => a = s) ψ_co, hdecomp, hzeroEmb]
    have hle : ‖ψ_co (s, D)‖ ^ 2 ≤ measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co := by
      rw [measProb, sqNorm]
      have hterm : ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co (s, D)‖ ^ 2 =
          ‖ψ_co (s, D)‖ ^ 2 := by simp [proj]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun st _ => sq_nonneg ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co st‖)
        (Finset.mem_univ (s, D))
    rw [hzeroCo] at hle
    have hnorm0 : ‖ψ_co (s, D)‖ = 0 := by nlinarith [norm_nonneg (ψ_co (s, D))]
    exact hne (norm_eq_zero.mp hnorm0)
  -- Pointwise split on the support of `ψ_co`: `Forge (s, D) → WhirDbBad ctx D ∨ ErrRec (s, D)`.
  have hUnion : measProb Forge ψ_co ≤
      measProb (fun st => WhirDbBad ctx st.2) ψ_co + measProb ErrRec ψ_co := by
    simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨s, D⟩ _ => ?_
    by_cases hF : Forge (s, D)
    · by_cases hz : ψ_co (s, D) = 0
      · simp [proj, hz]
      · by_cases hE : ErrRec (s, D)
        · simp only [proj, hF, hE, ↓reduceIte]
          linarith [sq_nonneg ‖if WhirDbBad ctx D then ψ_co (s, D) else 0‖]
        · obtain ⟨H, hHne⟩ := hSupp s D hz
          obtain ⟨hTrX, hTrY⟩ := stdRun_ver_support_spec ctx proofOf hAdvU ψ0 Q Nv s H hHne
          have hAllIn : AllQueriesInDb H D (whirVerComp ctx (proofOf (verSavedAdv s))) := by
            refine allQueriesInDb_of_verTrace ((queryBound_whirVerComp hctx _).mono hNv)
              (H := H) (D := D) (ans := trYFun whirY0 (verTrY s)) fun k hk x hq => ?_
            let kf : Fin Nv := ⟨k, hk⟩
            have htx : verTrX s kf = some x := (hTrX kf).trans hq
            have hty : verTrY s kf = H x := by
              have h1 := hTrY kf; rw [htx, Option.getD_some] at h1; exact h1
            have hDx : D x = some (H x) := by
              by_contra hneD
              exact hE ⟨trivial, kf, (x, verTrY s kf), by simp [verTranscript, htx], by rwa [hty]⟩
            exact ⟨by simp [trYFun, hk, kf, hty], hDx⟩
          have hBad : WhirDbBad ctx D := hRed s D ⟨H, hAllIn⟩ hF
          simp only [proj, hF, hBad, ↓reduceIte]
          linarith [sq_nonneg ‖if ErrRec (s, D) then ψ_co (s, D) else 0‖]
    · simp only [proj, hF, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Bound part 1 (`WhirDbBad ctx st.2`): `≤ (31 / 32) * ((Q + Nv) / 2 ^ 128) ^ 2`.
  have hDbBound : measProb (fun st => WhirDbBad ctx st.2) ψ_co ≤
      (31 / 32 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    dsimp only [ψ_co, runVerifierInQrom]
    rw [measProb_db_liftAdv hVerFin (WhirDbBad ctx)]
    exact whir_qrom_db_bound_128_arith hctx (isUnitary_permOracleV whirOpY) coAlg (fun _ => rfl) hN
  -- Bound part 2 (`ErrRec`): `≤ (1 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`.
  have hRecBound : measProb ErrRec ψ_co ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    have h1 := zhandry_recording_error_bound hdecomp verTranscript hCons (fun _ => True)
    have hTrue : measProb (fun _ : StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY => True)
        φ_std = 1 := by
      rw [measProb, sqNorm]
      have : ∀ st, ‖proj (fun _ => True) φ_std st‖ ^ 2 = ‖φ_std st‖ ^ 2 := fun _ => by simp [proj]
      simp_rw [this]; exact hφ_unit
    rw [hTrue, mul_one] at h1
    have hNv1 : 1 ≤ Nv := le_trans (by unfold whirVerifierQueryBound; decide) hNv
    exact h1.trans (whir_recording_error_le hNv1)
  have hSum := add_le_add hDbBound hRecBound
  linarith [hUnion, hSum]

/-! ## 7. Generalized `R`-Round Verifier QROM (`R ∈ {4, 5, 6}`, `whirOracleOfDbFor R`) -/

theorem chFlushWith_meta_for {R : ℕ} {D : WhirQromX → Option WhirQromY} {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDbFor R D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    cFl.squeezeCtr = 0 ∧ cFl.outPos = 8 ∧ cFl.outWords.size ≤ 8 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  have hbeq : (pend.size == 0) = false := beq_false_of_ne hne
  have hst : (chFlushWith (whirOracleOfDbFor R D) c).state = yAbs 0 := by
    unfold chFlushWith
    simp only [h1, h3, h4, h5, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact whirOracleOfDbFor_hashBytes_ne_sqz (by decide) hsz hAbs
  have hfl : chFlushWith (whirOracleOfDbFor R D) c =
      { c with
        state := (chFlushWith (whirOracleOfDbFor R D) c).state
        round := r + 1
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 } := by
    unfold chFlushWith
    simp only [h5, hbeq, Bool.false_eq_true, ↓reduceIte, h3]
  rw [hfl, hst]
  exact ⟨⟨h1, h2, rfl, rfl, rfl⟩, rfl, rfl, by simp⟩

theorem chFlushWith_aligned_abs_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {st : Digest64} {pend : ByteArray} {yAbs : WhirQromY}
    (hm : ChMeta c r st pend) (hne : pend.size ≠ 0)
    (hrAbs : isWhirAbsSqzRoundFor R (r + 1) = true)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)) = some yAbs) :
    let cFl := chFlushWith (whirOracleOfDbFor R D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDbFor R D) (xofWords fun i : Fin 24 => yAbs i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDbFor R D) c
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta_for (R := R) hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hsq : cFl.squeezeDomain = .whirSqueeze := hmFl.2.1
  have hrAbs' : isWhirAbsSqzRoundFor R cFl.round = true := by rw [hrEq]; exact hrAbs
  have hsz' : (absorbMsg cFl.round st pend).size ≤ whirMaxHashBytes := by rw [hrEq]; exact hsz
  have hAbs' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg cFl.round st pend) hsz')) = some yAbs := by
    revert hsz'; rw [hrEq]; intro _; exact hAbs
  exact ⟨hmFl, xofStreamAligned_abs_zero_for hNoCol hemp hsq hrAbs' hctr hpos hws hAbs' hmFl.2.2.2.1.symm⟩

theorem chFlushWith_aligned_pow_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {c : V7Challenger}
    {r : UInt64} {stPrev dPow : Digest64} {nonce : UInt64} {yAbs yPow : WhirQromY}
    (hm : ChMeta c r stPrev (digest64Bytes dPow))
    (hrPow : isWhirPowRoundFor R (r + 1) = true)
    (hAbs : D (absorb1Key (r + 1) stPrev dPow) = some yAbs)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    let cFl := chFlushWith (whirOracleOfDbFor R D) c
    ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty ∧
    XofStreamAligned (whirOracleOfDbFor R D) (xofWords fun i : Fin 24 => yPow i.succ) cFl 0 := by
  dsimp only
  set cFl := chFlushWith (whirOracleOfDbFor R D) c
  have hne : (digest64Bytes dPow).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hsz := absorbMsg_digest64_size_le (r + 1) stPrev dPow
  obtain ⟨hmFl, hctr, hpos, hws⟩ := chFlushWith_meta_for (R := R) hm hne hsz hAbs
  change ChMeta cFl (r + 1) (yAbs 0) ByteArray.empty at hmFl
  have hrEq : cFl.round = r + 1 := hmFl.2.2.1
  have hemp : cFl.pending.size = 0 := by rw [hmFl.2.2.2.2]; rfl
  have hrPow' : isWhirPowRoundFor R cFl.round = true := by rw [hrEq]; exact hrPow
  have hAbs' : D (absorb1Key cFl.round stPrev dPow) = some yAbs := by rw [hrEq]; exact hAbs
  exact ⟨hmFl, xofStreamAligned_pow_zero_for hNoCol hemp hmFl.2.1 hrPow' hctr hpos hws
    hAbs' hmFl.2.2.2.1.symm hPow hPow0⟩

theorem xofOnlyOracle_eq_db_abs_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {r : UInt64} {stPrev : Digest64} {pend : ByteArray}
    {hsz : (absorbMsg r stPrev pend).size ≤ whirMaxHashBytes} {yAbs : WhirQromY}
    (hrAbs : isWhirAbsSqzRoundFor R r = true)
    (hAbs : D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r stPrev pend) hsz)) = some yAbs) :
    ∀ ctr : UInt64,
      (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) =
        (xofOnlyOracle fun i => yAbs i.succ).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) := by
  intro ctr
  rw [xofOnlyOracle_hashBytes_sqz]
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hap := absorbParentYOfDb_eq_of_noCol hNoCol hAbs rfl
    exact whirOracleOfDbFor_hashBytes_sqz_abs hrAbs hctr hap
  · rw [dite_eq_right hctr]
    exact whirOracleOfDbFor_hashBytes_sqz_ge24 hctr

theorem xofOnlyOracle_eq_db_pow_for {R : ℕ} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {r : UInt64} {stPrev dPow : Digest64} {nonce : UInt64}
    {yAbs yPow : WhirQromY} (hrPow : isWhirPowRoundFor R r = true)
    (hAbs : D (absorb1Key r stPrev dPow) = some yAbs)
    (hPow : D (powKey nonce stPrev) = some yPow) (hPow0 : yPow 0 = dPow) :
    ∀ ctr : UInt64,
      (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) =
        (xofOnlyOracle fun i => yPow i.succ).hashBytes .whirSqueeze (squeezeMsg r (yAbs 0) ctr) := by
  intro ctr
  rw [xofOnlyOracle_hashBytes_sqz]
  by_cases hctr : ctr.toNat < 24
  · rw [dite_eq_left hctr]
    have hpp := powParentOfDb_eq_of_noCol hNoCol hAbs rfl hPow hPow0
    exact whirOracleOfDbFor_hashBytes_sqz_pow hrPow hctr hpp
  · rw [dite_eq_right hctr]
    exact whirOracleOfDbFor_hashBytes_sqz_ge24 hctr

theorem qHash_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qHash dom bs)) :
    let x := WhirQromX.hash dom (BoundedBytes.ofByteArray bs hsz)
    D x = some (H x) ∧ (qHash dom bs).run H = some (H x) ∧
    (whirOracleOfDbFor R D).hashBytes dom bs = (H x) 0 := by
  unfold qHash at hAll ⊢
  rw [dite_eq_left hsz] at hAll ⊢
  have hD : D (.hash dom (BoundedBytes.ofByteArray bs hsz)) =
      some (H (.hash dom (BoundedBytes.ofByteArray bs hsz))) := hAll.1
  exact ⟨hD, rfl, whirOracleOfDbFor_hashBytes_ne_sqz hdom hsz hD⟩

theorem qCompress_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {l r : Digest64} (hAll : AllQueriesInDb H D (qCompress dom l r)) :
    let x := WhirQromX.compress dom l r
    D x = some (H x) ∧ (qCompress dom l r).run H = (H x) 0 ∧
    (whirOracleOfDbFor R D).compressPair dom l r = (H x) 0 := by
  have hD : D (.compress dom l r) = some (H (.compress dom l r)) := hAll.1
  exact ⟨hD, rfl, whirOracleOfDbFor_compressPair_some hD⟩

theorem qObserveTagged_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    let x := WhirQromX.hash dom (BoundedBytes.ofByteArray bs hsz)
    D x = some (H x) ∧
    (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDbFor R D) ch dom bs ∧
    (whirOracleOfDbFor R D).hashBytes dom bs = (H x) 0 := by
  unfold qObserveTagged at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz h1
  refine ⟨hD, ?_, hH⟩
  unfold observeTaggedWith
  rw [run_bind_whir, hrun, hH]; rfl

private theorem qObserveTagged_allInDb_ex_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {ch : V7Challenger} {dom : Blake2bDomain} {bs : ByteArray}
    (hdom : dom ≠ .whirSqueeze) (hsz : bs.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qObserveTagged ch dom bs)) :
    ∃ y : WhirQromY,
      D (.hash dom (BoundedBytes.ofByteArray bs hsz)) = some y ∧
      (qObserveTagged ch dom bs).run H = observeTaggedWith (whirOracleOfDbFor R D) ch dom bs ∧
      (whirOracleOfDbFor R D).hashBytes dom bs = y 0 :=
  ⟨_, qObserveTagged_allInDb_for (R := R) hdom hsz hAll⟩

theorem qFlush_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch : V7Challenger} {r : UInt64} {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    let x := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
    D x = some (H x) ∧
    (qFlush ch).run H = (chFlushWith (whirOracleOfDbFor R D) ch, fun i => (H x) i.succ) ∧
    ChMeta (chFlushWith (whirOracleOfDbFor R D) ch) (r + 1) ((H x) 0) ByteArray.empty := by
  set x := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
  have hneCh : ch.pending.size ≠ 0 := by rw [hm.2.2.2.2]; exact hne
  have hbeq : (ch.pending.size == 0) = false := by rw [hm.2.2.2.2]; exact beq_false_of_ne hne
  have hmsg : absorbMsg (ch.round + 1) ch.state ch.pending = absorbMsg (r + 1) st pend := by
    rw [hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  delta qFlush at hAll ⊢
  rw [ite_eq_right hneCh, hmsg] at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) (by decide) hsz h1
  obtain ⟨hmFl, _, _, _⟩ := chFlushWith_meta_for (R := R) hm hne hsz hD
  refine ⟨hD, ?_, hmFl⟩
  rw [run_bind_whir, hrun]
  change ({ ch with
      state := (H x) 0, round := ch.round + 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }, fun (i : Fin 24) => (H x) i.succ) =
    (chFlushWith (whirOracleOfDbFor R D) ch, fun (i : Fin 24) => (H x) i.succ)
  refine Prod.ext ?_ rfl
  unfold chFlushWith
  rw [hbeq, ite_eq_right Bool.false_ne_true, hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  dsimp only
  rw [absorbMsg_eq_push, hH]

private theorem qFlush_allInDb_ex_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {ch : V7Challenger} {r r' : UInt64}
    {st : Digest64} {pend : ByteArray}
    (hm : ChMeta ch r st pend) (hr : r + 1 = r') (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r' st pend).size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (qFlush ch)) :
    ∃ y : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r' st pend) hsz)) = some y ∧
      (qFlush ch).run H = (chFlushWith (whirOracleOfDbFor R D) ch, fun i => y i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDbFor R D) ch) r' (y 0) ByteArray.empty := by
  subst hr; exact ⟨_, qFlush_allInDb_for (R := R) hm hne hsz hAll⟩

theorem qPowFlush_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg (r + 1) st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDbFor R D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    let xF := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
    let stF := (H xF) 0
    let xP := powKey nonce.val stF
    let xA := absorb1Key (r + 2) stF ((H xP) 0)
    D xF = some (H xF) ∧ D xP = some (H xP) ∧ D xA = some (H xA) ∧
    tPow = chFlushWith (whirOracleOfDbFor R D) ch ∧ dPow = (H xP) 0 ∧
    (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDbFor R D) t4, fun i => (H xP) i.succ) ∧
    ChMeta (chFlushWith (whirOracleOfDbFor R D) t4) (r + 2) ((H xA) 0) ByteArray.empty := by
  set xF := WhirQromX.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg (r + 1) st pend) hsz)
  set stF := (H xF) 0
  set xP := powKey nonce.val stF
  set xA := absorb1Key (r + 2) stF ((H xP) 0)
  delta qPowFlush at hAll ⊢
  obtain ⟨hFl, hRest1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hDF, hRunF, hmF⟩ := qFlush_allInDb_for (R := R) hm hne hsz hFl
  rw [hRunF] at hRest1
  obtain ⟨hP, hRest2⟩ := allQueriesInDb_bind.mp hRest1
  rw [hmF.2.2.2.1] at hP
  obtain ⟨hDP, hRunP, hHP⟩ := qHash_allInDb_for (R := R) (by decide) (powMsg_size_le nonce.val stF) hP
  have hRunP' : (qHash .whirPow (powMsg nonce.val (chFlushWith (whirOracleOfDbFor R D) ch).state)).run H =
      some (H xP) := by rw [hmF.2.2.2.1]; exact hRunP
  rw [hRunP'] at hRest2
  obtain ⟨hA, _⟩ := allQueriesInDb_bind.mp hRest2
  have hr2 : (chFlushWith (whirOracleOfDbFor R D) ch).round + 1 = r + 2 := by
    rw [hmF.2.2.1, add_assoc]; rfl
  rw [hr2, hmF.2.2.2.1] at hA
  obtain ⟨hDA, hRunA, hHA⟩ :=
    qHash_allInDb_for (R := R) (by decide) (absorbMsg_digest64_size_le (r + 2) stF ((H xP) 0)) hA
  have hpowUnp : tPow = chFlushWith (whirOracleOfDbFor R D) ch ∧ dPow = (H xP) 0 :=
    powDigestWith_unp_aux (st := stF) (d := (H xP) 0) hpowDig hmF.2.2.2.1 hHP
  have hm4 : ChMeta t4 (r + 1) stF (digest64Bytes ((H xP) 0)) := by
    rw [ht4, hpowUnp.1, hpowUnp.2]
    exact observeDigest64_meta_empty hmF _
  have hneD : (digest64Bytes ((H xP) 0)).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hr11 : r + 1 + 1 = r + 2 := by rw [add_assoc]; rfl
  have hDA' : D (.hash .whirAbsorb (BoundedBytes.ofByteArray
      (absorbMsg (r + 1 + 1) stF (digest64Bytes ((H xP) 0)))
      (absorbMsg_digest64_size_le (r + 1 + 1) stF ((H xP) 0)))) = some (H xA) := by
    have hAux : ∀ r' : UInt64, r' = r + 2 →
        D (.hash .whirAbsorb (BoundedBytes.ofByteArray
          (absorbMsg r' stF (digest64Bytes ((H xP) 0)))
          (absorbMsg_digest64_size_le r' stF ((H xP) 0)))) = some (H xA) := by
      rintro _ rfl; exact hDA
    exact hAux (r + 1 + 1) hr11
  obtain ⟨hm4Fl, _, _, _⟩ := chFlushWith_meta_for (R := R) hm4 hneD
    (absorbMsg_digest64_size_le (r + 1 + 1) stF ((H xP) 0)) hDA'
  rw [hr11] at hm4Fl
  refine ⟨hDF, hDP, hDA, hpowUnp.1, hpowUnp.2, ?_, hm4Fl⟩
  rw [run_bind_whir, hRunF, run_bind_whir, hRunP', run_bind_whir]
  have hRunA' : (qHash .whirAbsorb (absorbMsg ((chFlushWith (whirOracleOfDbFor R D) ch).round + 1)
      (chFlushWith (whirOracleOfDbFor R D) ch).state (digest64Bytes ((H xP) 0)))).run H =
      some (H xA) := by rw [hr2, hmF.2.2.2.1]; exact hRunA
  rw [hRunA']
  set cf := chFlushWith (whirOracleOfDbFor R D) ch
  change ({ cf with
      state := (H xA) 0, round := cf.round + 1, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }, fun (i : Fin 24) => (H xP) i.succ) =
    (chFlushWith (whirOracleOfDbFor R D) t4, fun (i : Fin 24) => (H xP) i.succ)
  refine Prod.ext ?_ rfl
  unfold chFlushWith
  have hbeq4 : (t4.pending.size == 0) = false := by rw [hm4.2.2.2.2]; exact beq_false_of_ne hneD
  rw [hbeq4, ite_eq_right Bool.false_ne_true, hm4.1, hm4.2.2.1, hm4.2.2.2.1, hm4.2.2.2.2]
  dsimp only
  rw [absorbMsg_eq_push, hr11, hHA]
  exact v7Challenger_eq hmF.1 (hmF.2.1.trans hm4.2.1.symm) rfl hr2 rfl rfl rfl rfl

private theorem qPowFlush_allInDb_ex_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY}
    {ch tPow t4 : V7Challenger} {r r1 r2 : UInt64} {st : Digest64} {pend : ByteArray}
    {nonce : Goldilocks} {dPow : Digest64}
    (hm : ChMeta ch r st pend) (hr1 : r + 1 = r1) (hr2 : r + 2 = r2) (hne : pend.size ≠ 0)
    (hsz : (absorbMsg r1 st pend).size ≤ whirMaxHashBytes)
    (hpowDig : powDigestWith (whirOracleOfDbFor R D) ch nonce = (tPow, dPow))
    (ht4 : t4 = tPow.observeDigest64 dPow)
    (hAll : AllQueriesInDb H D (qPowFlush ch nonce)) :
    ∃ yF yP yA : WhirQromY,
      D (.hash .whirAbsorb (BoundedBytes.ofByteArray (absorbMsg r1 st pend) hsz)) = some yF ∧
      D (powKey nonce.val (yF 0)) = some yP ∧
      D (absorb1Key r2 (yF 0) (yP 0)) = some yA ∧
      tPow = chFlushWith (whirOracleOfDbFor R D) ch ∧ dPow = yP 0 ∧
      (qPowFlush ch nonce).run H = (chFlushWith (whirOracleOfDbFor R D) t4, fun i => yP i.succ) ∧
      ChMeta (chFlushWith (whirOracleOfDbFor R D) t4) r2 (yA 0) ByteArray.empty := by
  subst hr1; subst hr2; exact ⟨_, _, _, qPowFlush_allInDb_for (R := R) hm hne hsz hpowDig ht4 hAll⟩

theorem climbM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY} :
    ∀ (path : List Digest64) (idx : Nat) (dig : Digest64),
      AllQueriesInDb H D (climbM idx dig path) →
      ∀ p ∈ whirClimbPairs (whirOracleOfDbFor R D) idx dig path,
        (D (.compress .whirNode p.1 p.2)).isSome
  | [], _, _, _, _, hp => by simp [whirClimbPairs] at hp
  | sib :: rest, idx, dig, hAll, p, hp => by
    unfold climbM at hAll
    unfold whirClimbPairs at hp
    by_cases hmod : idx % 2 = 0
    · rw [ite_eq_left hmod] at hAll hp; dsimp only at hAll hp
      obtain ⟨hC, hRest⟩ := allQueriesInDb_bind.mp hAll
      obtain ⟨hD, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun, ← hH] at hRest
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hD]; rfl
      · exact climbM_allInDb_for rest (idx / 2) _ hRest p hmem
    · rw [ite_eq_right hmod] at hAll hp; dsimp only at hAll hp
      obtain ⟨hC, hRest⟩ := allQueriesInDb_bind.mp hAll
      obtain ⟨hD, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun, ← hH] at hRest
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [hD]; rfl
      · exact climbM_allInDb_for rest (idx / 2) _ hRest p hmem

private theorem prunedLeavesM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain}
    (hdom : leafDom ≠ .whirSqueeze) (top : Nat) :
    ∀ (l : List (Nat × List (Array ByteArray))),
      (∀ p ∈ l, ∃ lf : ByteArray, p.2 = [#[lf]] ∧ lf.size ≤ whirMaxHashBytes) →
      AllQueriesInDb H D (prunedLeavesM leafDom l) →
      (prunedLeavesM leafDom l).run H =
        l.map fun p =>
          { index := p.1, rows := p.2,
            digest := Merkle.groupDigest (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
              [{ width := 1, logHeight := top }] p.2 top,
            below := [(p.1, [])] }
  | [], _, _ => rfl
  | (idx, rows) :: rest, hmem, hAll => by
    obtain ⟨lf, hrows, hsz⟩ := hmem (idx, rows) List.mem_cons_self
    subst hrows
    unfold prunedLeavesM at hAll ⊢
    have hlf : ([#[lf]].headD #[]).getD 0 ByteArray.empty = lf := rfl
    rw [hlf] at hAll ⊢
    obtain ⟨h1, h2⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz h1
    rw [hrun] at h2
    rw [run_bind_whir, hrun]
    obtain ⟨hRest, _⟩ := allQueriesInDb_bind.mp h2
    rw [run_bind_whir, prunedLeavesM_allInDb_for (R := R) hdom top rest
      (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) hRest]
    have hget : ([lf] ++ []).toArray.getD 0 ByteArray.empty = lf := rfl
    simp only [OracleComp.run_pure, List.map_cons, Merkle.groupDigest, Merkle.groupRows,
      whirMerkleHasherWith, ↓reduceIte, hget, hH]

private theorem prunedAscendM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} {top h : Nat} (hlt : h < top) :
    ∀ (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      AllQueriesInDb H D (prunedAscendM nodes supplied) →
      (prunedAscendM nodes supplied).run H =
        Pruned.ascend (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
          [{ width := 1, logHeight := top }] h nodes supplied
  | [], _, _ => by simp [prunedAscendM, Pruned.ascend]
  | [node], [], _ => by simp [prunedAscendM, Pruned.ascend]
  | [node], sib :: sup, hAll => by
    have hhf : Merkle.hasHeight [{ width := 1, logHeight := top }] h = false := by
      simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
    unfold prunedAscendM at hAll ⊢
    by_cases hmod : node.index % 2 = 0
    · rw [ite_eq_left hmod] at hAll ⊢; dsimp only at hAll ⊢
      obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hAll
      rw [run_bind_whir]
      obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun]
      simp [Pruned.ascend, Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
        whirMerkleHasherWith, hmod, hH]
    · rw [ite_eq_right hmod] at hAll ⊢; dsimp only at hAll ⊢
      obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hAll
      rw [run_bind_whir]
      obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
      rw [hrun]
      simp [Pruned.ascend, Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
        whirMerkleHasherWith, hmod, hH]
  | node :: next :: rest, supplied, hAll => by
    have hhf : Merkle.hasHeight [{ width := 1, logHeight := top }] h = false := by
      simp [Merkle.hasHeight, Nat.ne_of_gt hlt]
    unfold prunedAscendM at hAll ⊢; dsimp only at hAll ⊢
    by_cases heq : node.index / 2 = next.index / 2
    · rw [ite_eq_left heq] at hAll ⊢
      obtain ⟨hRec, hCont⟩ := allQueriesInDb_bind.mp hAll
      have hIh := prunedAscendM_allInDb_for (R := R) (leafDom := leafDom) hlt rest supplied hRec
      rw [run_bind_whir]
      unfold Pruned.ascend; dsimp only
      rw [ite_eq_left heq, ← hIh]
      cases ho : (prunedAscendM rest supplied).run H with
      | none => rfl
      | some p =>
        rw [ho] at hCont; dsimp only at hCont ⊢
        by_cases hmod : node.index % 2 = 0
        · rw [ite_eq_left hmod] at hCont ⊢; dsimp only at hCont ⊢
          obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
          rw [run_bind_whir]
          obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
          rw [hrun]
          simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
            whirMerkleHasherWith, hmod, hH]
        · rw [ite_eq_right hmod] at hCont ⊢; dsimp only at hCont ⊢
          obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
          rw [run_bind_whir]
          obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
          rw [hrun]
          simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
            whirMerkleHasherWith, hmod, hH]
    · rw [ite_eq_right heq] at hAll ⊢
      unfold Pruned.ascend; dsimp only; rw [ite_eq_right heq]
      cases supplied with
      | nil => rfl
      | cons sib sup' =>
        dsimp only at hAll ⊢
        obtain ⟨hRec, hCont⟩ := allQueriesInDb_bind.mp hAll
        have hIh := prunedAscendM_allInDb_for (R := R) (leafDom := leafDom) hlt (next :: rest) sup' hRec
        rw [run_bind_whir, ← hIh]
        cases ho : (prunedAscendM (next :: rest) sup').run H with
        | none => rfl
        | some p =>
          rw [ho] at hCont; dsimp only at hCont ⊢
          by_cases hmod : node.index % 2 = 0
          · rw [ite_eq_left hmod] at hCont ⊢; dsimp only at hCont ⊢
            obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
            rw [run_bind_whir]
            obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
            rw [hrun]
            simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
              whirMerkleHasherWith, hmod, hH]
          · rw [ite_eq_right hmod] at hCont ⊢; dsimp only at hCont ⊢
            obtain ⟨hC, _⟩ := allQueriesInDb_bind.mp hCont
            rw [run_bind_whir]
            obtain ⟨_, hrun, hH⟩ := qCompress_allInDb_for (R := R) hC
            rw [hrun]
            simp [Pruned.Node.parent, Merkle.inject, hhf, Merkle.parent,
              whirMerkleHasherWith, hmod, hH]

private theorem prunedWalkM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} {top : Nat} :
    ∀ (h : Nat) (_hle : h ≤ top) (nodes : List (Pruned.Node ByteArray Digest64)) (supplied : List Digest64),
      AllQueriesInDb H D (prunedWalkM h nodes supplied) →
      (prunedWalkM h nodes supplied).run H =
        Pruned.walk (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
          [{ width := 1, logHeight := top }] h nodes supplied
  | 0, _, _, _, _ => rfl
  | h + 1, hle, nodes, supplied, hAll => by
    unfold prunedWalkM at hAll ⊢
    obtain ⟨hA, hCont⟩ := allQueriesInDb_bind.mp hAll
    have hAeq := prunedAscendM_allInDb_for (R := R) (leafDom := leafDom) (by omega : h < top) nodes supplied hA
    rw [run_bind_whir]
    unfold Pruned.walk; rw [← hAeq]
    cases ho : (prunedAscendM nodes supplied).run H with
    | none => rfl
    | some p =>
      rw [ho] at hCont; dsimp only at hCont ⊢
      have hlen := prunedAscendM_length_le H nodes supplied p.1 p.2 ho
      rw [ite_eq_left hlen] at hCont ⊢
      exact prunedWalkM_allInDb_for h (by omega) p.1 p.2 hCont

private theorem verifyOpeningsM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain}
    (hdom : leafDom ≠ .whirSqueeze) (logLeaves : Nat) :
    ∀ (xs : List (Nat × Array (Array ByteArray) × List Digest64)),
      AllQueriesInDb H D (verifyOpeningsM leafDom logLeaves xs) →
      ∀ t ∈ xs, ∀ (lf : ByteArray) (hsz : lf.size ≤ whirMaxHashBytes),
        t.2.1 = #[#[lf]] → t.2.2.length = logLeaves →
        (D (.hash leafDom (BoundedBytes.ofByteArray lf hsz))).isSome ∧
        ∀ p ∈ whirClimbPairs (whirOracleOfDbFor R D) t.1 ((whirOracleOfDbFor R D).hashBytes leafDom lf) t.2.2,
          (D (.compress .whirNode p.1 p.2)).isSome
  | [], _, _, ht, _, _, _, _ => by cases ht
  | (idx, row, path) :: rest, hAll, t, ht, lf, hsz, hrow, hlen => by
    unfold verifyOpeningsM at hAll
    obtain ⟨hQ, hCont1⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hCl, hRest⟩ := allQueriesInDb_bind.mp hCont1
    rcases List.mem_cons.mp ht with rfl | hmem
    · dsimp only at hrow hlen
      subst hrow
      have hlf : (#[#[lf]].getD 0 #[]).getD 0 ByteArray.empty = lf := rfl
      rw [hlf] at hQ hCl
      obtain ⟨hD, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz hQ
      rw [hrun] at hCl; dsimp only at hCl
      have htake : path.take logLeaves = path := List.take_of_length_le hlen.le
      rw [htake, ← hH] at hCl
      exact ⟨by rw [hD]; rfl, climbM_allInDb_for path idx _ hCl⟩
    · exact verifyOpeningsM_allInDb_for hdom logLeaves rest hRest t hmem lf hsz hrow hlen

/-- Exact Merkle key-recording predicate for ANY WHIR round under `whirOracleOfDbFor R D`. -/
def merkleOpeningKeysInDbFor (R : ℕ) (D : WhirQromX → Option WhirQromY) (leafDom : Blake2bDomain)
    (logLeaves : ℕ) (queries : Array ℕ) (openedRows : Array (Array (Array ByteArray)))
    (siblings : Array Digest64) : Prop :=
  let H := whirOracleOfDbFor R D
  ∀ (q idx : ℕ) (leaf : ByteArray) (hsz : leaf.size ≤ whirMaxHashBytes),
    queries[q]? = some idx → openedRows[q]? = some #[#[leaf]] →
    (D (.hash leafDom (BoundedBytes.ofByteArray leaf hsz))).isSome ∧
    ∀ paths path,
      restorePaths (whirMerkleHasherWith H leafDom)
        #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = some paths →
      paths[q]? = some path →
      ∀ p ∈ whirClimbPairs H idx (H.hashBytes leafDom leaf) path,
        (D (.compress .whirNode p.1 p.2)).isSome

theorem prunedOpeningM_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {leafDom : Blake2bDomain} (hdom : leafDom ≠ .whirSqueeze)
    {root : Digest64} {logLeaves : Nat}
    {queries : Array Nat} {openedRows : Array (Array (Array ByteArray))}
    {siblings : Array Digest64}
    (hacc : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] queries openedRows ⟨siblings⟩ = true)
    (hrows : ∀ i (_hi : i < queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes)
    (hAll : AllQueriesInDb H D (prunedOpeningM leafDom logLeaves queries openedRows siblings)) :
    merkleOpeningKeysInDbFor R D leafDom logLeaves queries openedRows siblings := by
  obtain ⟨paths0, hrest0, hver0⟩ := prunedMmcs_accepts hacc
  have hrestU := hrest0
  unfold restorePaths at hrestU
  have hszEq : openedRows.size = queries.size := by
    by_contra hne
    have hb : (openedRows.size != queries.size) = true := bne_iff_ne.mpr hne
    simp [hb] at hrestU
  set qs := queries.toList.zip (openedRows.toList.map (·.toList))
  set ascending := qs.mergeSort fun a b => a.1 ≤ b.1
  set uniq := ascending.eraseRepsBy fun a b => a.1 == b.1
  have hlenU : uniq.length ≤ queries.size := by
    have h1 : uniq.length ≤ ascending.length :=
      eraseRepsBy_length_le (fun a b : Nat × List (Array ByteArray) => a.1 == b.1) ascending
    have h2 : ascending.length = qs.length := List.length_mergeSort _
    have h3 : qs.length ≤ queries.size := by
      simp only [qs, List.length_zip, Array.length_toList, List.length_map, hszEq, min_self]
      exact le_rfl
    omega
  delta prunedOpeningM at hAll; dsimp only at hAll
  rw [dite_eq_left hszEq, dite_eq_left hlenU] at hAll
  obtain ⟨hL, hCont1⟩ := allQueriesInDb_bind.mp hAll
  have hmemU : ∀ p ∈ uniq, ∃ lf : ByteArray, p.2 = [#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro p hp
    have hpA : p ∈ ascending := mem_of_mem_eraseRepsBy _ _ _ hp
    have hpQ : p ∈ qs := (List.mem_mergeSort (le := fun a b : Nat × List (Array ByteArray) => a.1 ≤ b.1)).mp hpA
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hpQ
    have hkQ : k < queries.size := by
      simp only [qs, List.length_zip, Array.length_toList, List.length_map, hszEq, min_self] at hk
      exact hk
    obtain ⟨lf, hor, hszLf⟩ := hrows k hkQ
    have hor' : openedRows[k]'(by omega) = #[#[lf]] := by
      rw [Array.getElem?_eq_getElem (by omega)] at hor; exact Option.some.inj hor
    refine ⟨lf, ?_, hszLf⟩
    rw [← hget]; simp [qs, hor']
  have hLrun := prunedLeavesM_allInDb_for (R := R) hdom logLeaves uniq hmemU hL
  have hLlen : ((prunedLeavesM leafDom uniq).run H).length ≤ queries.size := by
    rw [prunedLeavesM_length]; exact hlenU
  rw [dite_eq_left hLlen] at hCont1
  obtain ⟨hW, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hWrun := prunedWalkM_allInDb_for (R := R) (leafDom := leafDom) (top := logLeaves) logLeaves le_rfl _ _ hW
  have hmax : Merkle.maxLogHeight [{ width := 1, logHeight := logLeaves }] = logLeaves := by
    simp [Merkle.maxLogHeight]
  have hL_eq : (prunedLeavesM leafDom uniq).run H =
      Pruned.leaves (whirMerkleHasherWith (whirOracleOfDbFor R D) leafDom)
        [{ width := 1, logHeight := logLeaves }] logLeaves qs := hLrun
  rw [hL_eq] at hWrun
  obtain ⟨rootNodes, hWalkEq, hMapEq⟩ := restorePaths_singleton_eq hszEq hrest0
  rw [hL_eq, hWrun, hWalkEq] at hCont2; dsimp only at hCont2
  rw [hMapEq] at hCont2
  have hVerAll := hver0
  simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hVerAll
  have hPathsSz : paths0.size = queries.size := by have h1 := hVerAll.1.2; omega
  intro q idx leaf hsz hqi hor
  have hqLt : q < queries.size := (Array.getElem?_eq_some_iff.mp hqi).1
  have hqEq : queries[q]'hqLt = idx := Option.some.inj ((Array.getElem?_eq_getElem hqLt).symm.trans hqi)
  have horEq : openedRows[q]'(by omega) = #[#[leaf]] :=
    Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hor)
  have hp0Some : paths0[q]? = some (paths0[q]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have hop := hVerAll.2 q hqLt
  rw [hqi, hor, hp0Some] at hop
  obtain ⟨_, hplen, _⟩ := Merkle.verifyOpening_eq_true hop
  have hplen' : (paths0[q]'(by omega)).length = logLeaves := by simpa [hmax] using hplen
  have hmemT : (idx, #[#[leaf]], paths0[q]'(by omega)) ∈
      (queries.toList.zip (openedRows.toList.zip paths0.toList)).map fun (i, (r, p)) => (i, r, p) := by
    refine List.mem_map.mpr ⟨(idx, (#[#[leaf]], paths0[q]'(by omega))), ?_, rfl⟩
    have hltZ : q < (queries.toList.zip (openedRows.toList.zip paths0.toList)).length := by
      simp [List.length_zip, Array.length_toList, hszEq, hPathsSz, hqLt]
    have hgetZ : (queries.toList.zip (openedRows.toList.zip paths0.toList))[q]'hltZ =
        (idx, (#[#[leaf]], paths0[q]'(by omega))) := by simp [hqEq, horEq]
    rw [← hgetZ]; exact List.getElem_mem hltZ
  obtain ⟨hRecLeaf, hRecClimb⟩ :=
    verifyOpeningsM_allInDb_for (R := R) hdom logLeaves _ hCont2 _ hmemT leaf hsz rfl hplen'
  refine ⟨hRecLeaf, fun paths path hrest hpath => ?_⟩
  have hpEq : paths = paths0 := Option.some.inj (hrest.symm.trans hrest0)
  subst hpEq
  have hpathEq : path = paths[q]'(by omega) := Option.some.inj (hpath.symm.trans hp0Some)
  subst hpathEq
  exact hRecClimb

theorem qHashDigest_run_eq_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {dom : Blake2bDomain} {bs : ByteArray} (hdom : dom ≠ .whirSqueeze)
    (hAll : AllQueriesInDb H D (qHashDigest dom bs)) :
    (qHashDigest dom bs).run H = (whirOracleOfDbFor R D).hashBytes dom bs := by
  unfold qHashDigest at hAll ⊢
  obtain ⟨h1, _⟩ := allQueriesInDb_bind.mp hAll
  rw [run_bind_whir]
  by_cases hsz : bs.size ≤ whirMaxHashBytes
  · obtain ⟨_, hrun, hH⟩ := qHash_allInDb_for (R := R) hdom hsz h1
    rw [hrun, hH]; rfl
  · rw [qHash_run_none hsz]
    unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
    rw [beq_false_of_ne hdom, ite_eq_right Bool.false_ne_true, dite_eq_right hsz]; rfl

theorem qInitChallenger_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} {p : WhirParams} {evalPoint targets : Array GoldilocksExt5}
    (hAll : AllQueriesInDb H D (qInitChallenger p evalPoint targets)) :
    (qInitChallenger p evalPoint targets).run H =
      initWhirChallengerMultiWith (whirOracleOfDbFor R D) p evalPoint targets := by
  unfold qInitChallenger at hAll ⊢
  obtain ⟨h1, hCont⟩ := allQueriesInDb_bind.mp hAll
  have hr1 := qHashDigest_run_eq_for (R := R) (by decide : Blake2bDomain.whirTranscriptInit ≠ .whirSqueeze) h1
  rw [hr1] at hCont
  rw [run_bind_whir, hr1]
  obtain ⟨h2, _⟩ := allQueriesInDb_bind.mp hCont
  have hr2 := qHashDigest_run_eq_for (R := R) (by decide : Blake2bDomain.whirAbsorb ≠ .whirSqueeze) h2
  rw [run_bind_whir, hr2, initWhirChallengerMultiWith_eq, chInitWith_eq]
  rfl

theorem qReadOod2_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    {cur cur' : TwoCursor} {ch ch' : V7Challenger} {oods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {r : UInt64} {st : Digest64} {xof : Fin 24 → Digest64}
    (hm : ChMeta ch r st ByteArray.empty)
    (hEq : ∀ ctr : UInt64,
      (whirOracleOfDbFor R D).hashBytes .whirSqueeze (squeezeMsg r st ctr) =
        (xofOnlyOracle xof).hashBytes .whirSqueeze (squeezeMsg r st ctr))
    (hoods : readOodSamplesWith (whirOracleOfDbFor R D) cur ch 2 = some (cur', ch', oods))
    (hAll : AllQueriesInDb H D (qReadOod2 cur ch xof)) :
    ∃ (yO0 yO1 : WhirQromY),
      D (ext5HashKey .whirOod (oods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (oods[1]!).2) = some yO1 ∧
      (qReadOod2 cur ch xof).run H = some (cur', ch') ∧
      ChMeta ch' r st (digest64PairBytes (yO0 0) (yO1 0)) := by
  obtain ⟨hsz, chs1, curs2, chs2, h10, h20, h2L, hc0, hcL, h1st, h2st⟩ :=
    readOodSamplesWith_extract hoods
  have ho0E : oods[0]! = oods[0]'(by omega) := getElem!_pos oods 0 (by omega)
  have ho1E : oods[1]! = oods[1]'(by omega) := getElem!_pos oods 1 (by omega)
  have hs0 := h1st 0
  have hs1 := h1st 1
  change sampleChallengeExt5With (whirOracleOfDbFor R D) (chs1 0) = some (chs1 1, (oods[0]'(by omega)).1) at hs0
  change sampleChallengeExt5With (whirOracleOfDbFor R D) (chs1 1) = some (chs1 (Fin.last 2), (oods[1]'(by omega)).1) at hs1
  rw [h10] at hs0
  have hfl0 : chFlushWith (whirOracleOfDbFor R D) ch = ch := chFlushWith_eq_of_empty hm.2.2.2.2
  have hm1 := sampleChallengeExt5With_meta (by rwa [hfl0]) hs0
  have hfl1 : chFlushWith (whirOracleOfDbFor R D) (chs1 1) = chs1 1 := chFlushWith_eq_of_empty hm1.2.2.2.2
  have hm2 : ChMeta (chs2 0) r st ByteArray.empty := by
    rw [h20]; exact sampleChallengeExt5With_meta (by rwa [hfl1]) hs1
  have hpts : sampleOodPtsXof xof 2 ch = some (chs2 0) := by
    have hs0X : sampleChallengeExt5With (xofOnlyOracle xof) ch = some (chs1 1, (oods[0]'(by omega)).1) := by
      rw [← sampleChallengeExt5With_congr_flushed hm hEq]; exact hs0
    have hs1X : sampleChallengeExt5With (xofOnlyOracle xof) (chs1 1) =
        some (chs1 (Fin.last 2), (oods[1]'(by omega)).1) := by
      rw [← sampleChallengeExt5With_congr_flushed hm1 hEq]; exact hs1
    simp only [sampleOodPtsXof, hs0X, hs1X, h20]
  obtain ⟨hr0, hobs0⟩ := h2st 0
  obtain ⟨hr1, hobs1⟩ := h2st 1
  change (curs2 0).readFrontExt5 = some (curs2 1, (oods[0]'(by omega)).2) at hr0
  change chs2 1 = observeTaggedWith (whirOracleOfDbFor R D) (chs2 0) .whirOod
    (GoldilocksExt5.pushBytes ByteArray.empty (oods[0]'(by omega)).2) at hobs0
  change (curs2 1).readFrontExt5 = some (curs2 (Fin.last 2), (oods[1]'(by omega)).2) at hr1
  change chs2 (Fin.last 2) = observeTaggedWith (whirOracleOfDbFor R D) (chs2 1) .whirOod
    (GoldilocksExt5.pushBytes ByteArray.empty (oods[1]'(by omega)).2) at hobs1
  rw [hc0] at hr0; rw [hcL] at hr1; rw [h2L] at hobs1
  delta qReadOod2 at hAll ⊢
  rw [hpts] at hAll ⊢; dsimp only at hAll ⊢
  rw [hr0] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hO0, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hDO0, hRunO0, hHO0⟩ :=
    qObserveTagged_allInDb_for (R := R) (by decide) (ext5Bytes_size_le _) hO0
  rw [hRunO0, ← hobs0] at hCont1
  rw [run_bind_whir, hRunO0, ← hobs0]
  rw [hr1] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hO1, _⟩ := allQueriesInDb_bind.mp hCont1
  obtain ⟨hDO1, hRunO1, hHO1⟩ :=
    qObserveTagged_allInDb_for (R := R) (by decide) (ext5Bytes_size_le _) hO1
  rw [run_bind_whir, hRunO1, ← hobs1]
  have hmO0 : ChMeta (chs2 1) r st (digest64Bytes ((H (ext5HashKey .whirOod (oods[0]'(by omega)).2)) 0)) := by
    rw [hobs0]; unfold observeTaggedWith; rw [hHO0]
    exact observeDigest64_meta_empty hm2 _
  have hmO1 : ChMeta ch' r st (digest64PairBytes
      ((H (ext5HashKey .whirOod (oods[0]'(by omega)).2)) 0)
      ((H (ext5HashKey .whirOod (oods[1]'(by omega)).2)) 0)) := by
    rw [hobs1]; unfold observeTaggedWith; rw [hHO1]
    exact observeDigest64_meta_one hmO0 _
  refine ⟨H (ext5HashKey .whirOod (oods[0]'(by omega)).2),
    H (ext5HashKey .whirOod (oods[1]'(by omega)).2),
    by rw [ho0E]; exact hDO0, by rw [ho1E]; exact hDO1, rfl, hmO1⟩

theorem qRunSumcheckRounds_allInDb_for {R : ℕ} {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D) :
    ∀ (n : ℕ) (rStart : UInt64) (stIn : Digest64) (cur cur' : TwoCursor) (ch ch' : V7Challenger)
      (chs : Fin (n + 1) → V7Challenger) (curs : Fin (n + 1) → TwoCursor)
      (c0s c2s : Fin n → GoldilocksExt5) (alphas : Fin n → GoldilocksExt5),
      ChMeta ch rStart stIn ByteArray.empty →
      curs 0 = cur → curs (Fin.last n) = cur' →
      chs 0 = ch → chs (Fin.last n) = ch' →
      (∀ j : Fin n, isWhirAbsSqzRoundFor R (rStart + (j.val + 1).toUInt64) = true) →
      (∀ j : Fin n, ∃ cMid,
        (curs j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
        cMid.readFrontExt5 = some (curs j.succ, c2s j) ∧
        sampleChallengeExt5With (whirOracleOfDbFor R D)
          (observeTaggedWith (whirOracleOfDbFor R D) (chs j.castSucc) .whirSumcheck
            (encodeSumcheckRound (c0s j) (c2s j))) = some (chs j.succ, alphas j)) →
      AllQueriesInDb H D (qRunSumcheckRounds n cur ch) →
      (qRunSumcheckRounds n cur ch).run H = some (cur', ch') ∧
      ChMeta ch' (rStart + n.toUInt64) ch'.state ByteArray.empty ∧
      AllScStepsInDb D rStart n c0s c2s chs
  | 0, rStart, stIn, cur, cur', ch, ch', chs, curs, _, _, _, hm, hc0, hcL, hch0, hchL, _, _, _ => by
    have hcurEq : cur = cur' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl; rw [← hc0, this, hcL]
    have hchEq : ch = ch' := by
      have : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl; rw [← hch0, this, hchL]
    subst hcurEq hchEq
    refine ⟨rfl, ?_, fun j => Fin.elim0 j⟩
    have hr0 : rStart + (0 : ℕ).toUInt64 = rStart := by
      change rStart + 0 = rStart; exact add_zero rStart
    rw [hr0]; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl, hm.2.2.2.2⟩
  | n + 1, rStart, stIn, cur, cur', ch, ch', chs, curs, c0s, c2s, alphas,
      hm, hc0, hcL, hch0, hchL, hrAbs, hstep, hAll => by
    obtain ⟨cMid0, hr0a, hr0b, hs0⟩ := hstep 0
    change (curs 0).readFrontExt5 = some (cMid0, c0s 0) at hr0a
    change cMid0.readFrontExt5 = some (curs (0 : Fin (n + 1)).succ, c2s 0) at hr0b
    change sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chs 0) .whirSumcheck
        (encodeSumcheckRound (c0s 0) (c2s 0))) = some (chs (0 : Fin (n + 1)).succ, alphas 0) at hs0
    rw [hc0] at hr0a; rw [hch0] at hs0
    unfold qRunSumcheckRounds at hAll ⊢
    rw [hr0a] at hAll ⊢; dsimp only at hAll ⊢
    rw [hr0b] at hAll ⊢; dsimp only at hAll ⊢
    obtain ⟨hObs, hCont1⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hDSc, hRunObs, hHSc⟩ := qObserveTagged_allInDb_for (R := R) (by decide) (scRoundBytes_size_le _ _) hObs
    rw [hRunObs] at hCont1
    rw [run_bind_whir, hRunObs]
    have hmObs : ChMeta (observeTaggedWith (whirOracleOfDbFor R D) ch .whirSumcheck
        (encodeSumcheckRound (c0s 0) (c2s 0))) rStart stIn
        (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)) := by
      unfold observeTaggedWith; rw [hHSc]
      exact observeDigest64_meta_empty hm _
    obtain ⟨hFl, hCont2⟩ := allQueriesInDb_bind.mp hCont1
    have hneB : (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)).size ≠ 0 := by
      rw [digest64Bytes_size]; decide
    obtain ⟨hDAbs, hRunFl, hmFl⟩ :=
      qFlush_allInDb_for (R := R) hmObs hneB (absorbMsg_digest64_size_le (rStart + 1) stIn _) hFl
    rw [hRunFl] at hCont2; dsimp only at hCont2
    rw [run_bind_whir, hRunFl]; dsimp only
    have hr1 : isWhirAbsSqzRoundFor R (rStart + 1) = true := by
      have h0 := hrAbs 0; simpa using h0
    have hXofEq := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol hr1 hDAbs
    have hs0Fl : sampleChallengeExt5With
        (xofOnlyOracle fun i => (H (WhirQromX.hash .whirAbsorb
          (BoundedBytes.ofByteArray (absorbMsg (rStart + 1) stIn
            (digest64Bytes ((H (scHashKey (c0s 0) (c2s 0))) 0)))
            (absorbMsg_digest64_size_le (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))))) i.succ)
        (chFlushWith (whirOracleOfDbFor R D) (observeTaggedWith (whirOracleOfDbFor R D) ch .whirSumcheck
          (encodeSumcheckRound (c0s 0) (c2s 0)))) =
        some (chs (0 : Fin (n + 1)).succ, alphas 0) := by
      rw [← sampleChallengeExt5With_congr_flushed hmFl hXofEq, ← sampleChallengeExt5With_eq_flush]
      exact hs0
    rw [hs0Fl] at hCont2 ⊢; dsimp only at hCont2 ⊢
    have hmNext : ChMeta (chs (0 : Fin (n + 1)).succ) (rStart + 1)
        ((H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))) 0) ByteArray.empty :=
      sampleChallengeExt5With_meta hmFl hs0
    have hAddShift : ∀ k : ℕ, (rStart + 1) + (k + 1).toUInt64 = rStart + ((k + 1) + 1).toUInt64 := fun k => by
      have hnat : (1 : UInt64) + (k + 1).toUInt64 = ((k + 1) + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [Nat.toUInt64, UInt64.toNat_add, Nat.add_comm]
      rw [add_assoc, hnat]
    have hAddN : (rStart + 1) + n.toUInt64 = rStart + (n + 1).toUInt64 := by
      have hnat : (1 : UInt64) + n.toUInt64 = (n + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        simp [Nat.toUInt64, UInt64.toNat_add, Nat.add_comm]
      rw [add_assoc, hnat]
    obtain ⟨hRunTail, hmFin, hScTail⟩ := qRunSumcheckRounds_allInDb_for (R := R) hNoCol n (rStart + 1)
      ((H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0))) 0)
      (curs (0 : Fin (n + 1)).succ) cur' (chs (0 : Fin (n + 1)).succ) ch'
      (fun k => chs k.succ) (fun k => curs k.succ)
      (fun j => c0s j.succ) (fun j => c2s j.succ) (fun j => alphas j.succ)
      hmNext rfl hcL rfl hchL
      (fun j => by rw [hAddShift j.val]; exact hrAbs j.succ)
      (fun j => hstep j.succ) hCont2
    refine ⟨hRunTail, by rwa [hAddN] at hmFin, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · have h01 : (0 + 1 : ℕ).toUInt64 = 1 := rfl
      have hst0 : (chs 0).state = stIn := by rw [hch0]; exact hm.2.2.2.1
      refine ⟨H (scHashKey (c0s 0) (c2s 0)),
        H (absorb1Key (rStart + 1) stIn ((H (scHashKey (c0s 0) (c2s 0))) 0)), hDSc, ?_, ?_⟩
      · dsimp only [Fin.castSucc_zero, Fin.val_zero]; rw [h01, hst0]; exact hDAbs
      · dsimp only [Fin.val_zero]; rw [h01]; exact hmNext
    · intro k
      obtain ⟨ySc, yAbs, h1, h2, h3⟩ := hScTail k
      rw [hAddShift k.val] at h2 h3
      exact ⟨ySc, yAbs, h1, h2, h3⟩

/-- Monadic final WHIR round at arbitrary round index `rFin` (`R - 1`). -/
noncomputable def qFinalRoundFor (pAct : WhirParams) (rFin : Nat) (cur : TwoCursor) (ch : V7Challenger) :
    WhirComp (Option (TwoCursor × V7Challenger)) :=
  match pAct.queries[rFin]? with
  | none => .pure none
  | some qFin =>
    let logLeaves := pAct.roundLeaves rFin
    (qRunSumcheckRounds 3 cur ch).bind fun o1 =>
      match o1 with
      | none => .pure none
      | some (c1, t1) =>
        match qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
        | none => .pure none
        | some (c2, resBytes) =>
          (qObserveTagged t1 .whirSumcheck resBytes).bind fun t2 =>
            match c2.readFrontBase with
            | none => .pure none
            | some (c4, nonce) =>
              (qPowFlush t2 nonce).bind fun (t4Fl, xofPow) =>
                match sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl logLeaves qFin with
                | none => .pure none
                | some (t5, queries) =>
                  match parsePrunedOpening c4 logLeaves queries (8 * 40) pAct.zkSaltBytes with
                  | none => .pure none
                  | some (c5, openedRows, _, siblings) =>
                    (if queries.size ≤ qFin then
                      prunedOpeningM pAct.mode.leafDomain logLeaves queries openedRows siblings
                    else .pure ()).bind fun _ => .pure (some (c5, t5))

theorem queryBound_qFinalRoundFor (pAct : WhirParams) (rFin : Nat) (cur : TwoCursor) (ch : V7Challenger)
    (qFin : Nat) (hqFin : pAct.queries[rFin]? = some qFin) :
    (qFinalRoundFor pAct rFin cur ch).QueryBound (10 + qFin * (2 * pAct.roundLeaves rFin + 2)) := by
  delta qFinalRoundFor; rw [hqFin]; dsimp only
  set Q := qFin * (2 * pAct.roundLeaves rFin + 2)
  refine ((queryBound_qRunSumcheckRounds 3 cur ch).bind (m := 4 + Q) ?_).mono (by omega)
  intro o1
  cases o1 with
  | none => exact queryBound_pure_whir _ (4 + Q)
  | some p1 =>
    rcases p1 with ⟨c1, t1⟩; dsimp only
    cases qReadResCoeffs (2 ^ pAct.logFinalPolyLen) c1 ByteArray.empty with
    | none => exact queryBound_pure_whir _ (4 + Q)
    | some p2 =>
      rcases p2 with ⟨c2, resBytes⟩; dsimp only
      refine ((queryBound_qObserveTagged t1 .whirSumcheck resBytes).bind (m := 3 + Q) ?_).mono (by omega)
      intro t2
      cases c2.readFrontBase with
      | none => exact queryBound_pure_whir _ (3 + Q)
      | some p4 =>
        rcases p4 with ⟨c4, nonce⟩; dsimp only
        refine (queryBound_qPowFlush t2 nonce).bind (m := Q) ?_
        rintro ⟨t4Fl, xofPow⟩
        cases sampleQueryIndicesWith (xofOnlyOracle xofPow) t4Fl (pAct.roundLeaves rFin) qFin with
        | none => exact queryBound_pure_whir _ Q
        | some p5 =>
          rcases p5 with ⟨t5, queries⟩; dsimp only
          cases parsePrunedOpening c4 (pAct.roundLeaves rFin) queries (8 * 40) pAct.zkSaltBytes with
          | none => exact queryBound_pure_whir _ Q
          | some p6 =>
            rcases p6 with ⟨c5, openedRows, _, siblings⟩; dsimp only
            by_cases hq : queries.size ≤ qFin
            · rw [ite_eq_left hq]
              exact queryBound_bind_zero
                ((queryBound_prunedOpeningM pAct.mode.leafDomain (pAct.roundLeaves rFin)
                  queries openedRows siblings).mono (Nat.mul_le_mul_right _ hq))
                fun _ => queryBound_pure_whir _ 0
            · rw [ite_eq_right hq]
              exact queryBound_bind_zero (queryBound_pure_whir () Q) fun _ => queryBound_pure_whir _ 0

/-- Recursive `rem`-round intermediate verifier pass starting at round index `r`. -/
noncomputable def qInterRoundsFor (pAct : WhirParams) :
    ℕ → ℕ → TwoCursor → V7Challenger → Nat → WhirComp (Option (TwoCursor × V7Challenger))
  | _, 0, cur, ch, _ => .pure (some (cur, ch))
  | r, rem + 1, cur, ch, r0Cols =>
    (qInterRound pAct r cur ch r0Cols).bind fun o =>
      match o with
      | none => .pure none
      | some (c', t') => qInterRoundsFor pAct (r + 1) rem c' t' r0Cols

/-- Exact query budget for `rem` intermediate rounds starting at round `r`. -/
def interRoundsBudget (ctx : WhirQromGenCtx) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | r, rem + 1 =>
    (12 + (ctx.rcAt r).numQueries * (2 * ctx.pAct.roundLeaves r + 2)) +
      interRoundsBudget ctx (r + 1) rem

private theorem queryBound_qInterRoundsFor {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    ∀ (rem r : ℕ) (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat),
      r + rem ≤ ctx.numRounds →
      (qInterRoundsFor ctx.pAct r rem cur ch r0Cols).QueryBound (interRoundsBudget ctx r rem)
  | 0, _, cur, ch, _, _ => queryBound_pure_whir (some (cur, ch)) 0
  | rem + 1, r, cur, ch, r0Cols, hle => by
    unfold qInterRoundsFor interRoundsBudget
    refine (queryBound_qInterRound ctx.pAct r cur ch r0Cols _ (hctx.qEq r (by omega))).bind ?_
    intro o
    cases o with
    | none => exact queryBound_pure_whir none _
    | some p => exact queryBound_qInterRoundsFor hctx rem (r + 1) p.1 p.2 r0Cols (by omega)

private theorem interRoundsBudget_eq (ctx : WhirQromGenCtx) :
    ∀ (rem r : ℕ), interRoundsBudget ctx r rem =
      12 * rem + (Finset.range rem).sum (fun i =>
        (ctx.rcAt (r + i)).numQueries * (2 * ctx.pAct.roundLeaves (r + i) + 2))
  | 0, _ => by simp [interRoundsBudget]
  | rem + 1, r => by
    unfold interRoundsBudget
    rw [interRoundsBudget_eq ctx rem (r + 1)]
    have hshift :
        (Finset.range (rem + 1)).sum (fun i =>
          (ctx.rcAt (r + i)).numQueries * (2 * ctx.pAct.roundLeaves (r + i) + 2)) =
        (ctx.rcAt r).numQueries * (2 * ctx.pAct.roundLeaves r + 2) +
        (Finset.range rem).sum (fun i =>
          (ctx.rcAt (r + 1 + i)).numQueries * (2 * ctx.pAct.roundLeaves (r + 1 + i) + 2)) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
      have : r + (i + 1) = r + 1 + i := by omega
      rw [this]
    rw [hshift]; omega

/-- Generalized `R`-round + terminal sumcheck core verifier query pass (`R ∈ {4, 5, 6}`). -/
noncomputable def qWhirCoreGen (ctx : WhirQromGenCtx) (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    WhirComp Unit :=
  (qInterRoundsFor ctx.pAct 0 (ctx.numRounds - 1) cur ch r0Cols).bind fun oMid =>
    match oMid with
    | none => .pure ()
    | some (cMid, tMid) =>
      (qFinalRoundFor ctx.pAct (ctx.numRounds - 1) cMid tMid).bind fun oFin =>
        match oFin with
        | none => .pure ()
        | some (cFin, tFin) =>
          (qRunSumcheckRounds ctx.fln cFin tFin).bind fun _ => .pure ()

/-- Setup + core oracle computation for transparent mode (`WhirQromGenCtx`). -/
noncomputable def qSetupTransparentGen (ctx : WhirQromGenCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  (qFlush (ch0.observeDigest64 root0)).bind fun pFl1 =>
    match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
    | none => .pure ()
    | some (ch2, _) =>
      (qReadOod2 cur1 ch2 pFl1.2).bind fun oOod =>
        match oOod with
        | none => .pure ()
        | some (cur2, ch3) =>
          (qFlush ch3).bind fun pFl2 =>
            match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
            | none => .pure ()
            | some (ch4, _) => qWhirCoreGen ctx cur2 ch4 ctx.p.numCols

/-- Setup + core oracle computation for ZK mode (`WhirQromGenCtx`). -/
noncomputable def qSetupZkGen (ctx : WhirQromGenCtx) (cur1 : TwoCursor)
    (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  match cur1.readFrontExt5 with
  | none => .pure ()
  | some (cur2, maskTarget) =>
    (qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
      (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind fun ch2 =>
      (qFlush ch2).bind fun pFl1 =>
        match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
        | none => .pure ()
        | some (ch3, _) =>
          match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch3 with
          | none => .pure ()
          | some (ch4, _) =>
            (qReadOod2 cur2 ch4 pFl1.2).bind fun oOod =>
              match oOod with
              | none => .pure ()
              | some (cur3, ch5) =>
                (qFlush ch5).bind fun pFl2 =>
                  match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
                  | none => .pure ()
                  | some (ch6, _) => qWhirCoreGen ctx cur3 ch6 (ctx.p.numCols + 5)

/-- Generalized bounded-query classical WHIR verifier (`R ∈ {4, 5, 6}`). -/
noncomputable def whirVerCompGen (ctx : WhirQromGenCtx) (proof : ByteArray) : WhirComp Unit :=
  match TwoCursor.init proof with
  | none => .pure ()
  | some (mode, cur0) =>
    if mode != ctx.p.mode then .pure ()
    else
      match cur0.readFrontDigest64 with
      | none => .pure ()
      | some (cur1, root0) =>
        (qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind fun ch0 =>
          match ctx.p.mode with
          | .transparent => qSetupTransparentGen ctx cur1 ch0 root0
          | .zk => qSetupZkGen ctx cur1 ch0 root0

theorem queryBound_qWhirCoreGen {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (cur : TwoCursor) (ch : V7Challenger) (r0Cols : Nat) :
    (qWhirCoreGen ctx cur ch r0Cols).QueryBound 32000 := by
  have hRge2 := hctx.numRoundsGe2
  have hRle6 := hctx.numRoundsLe6
  have hfl := hctx.flnLe9
  have htot := hctx.qTotalBound
  set Binter := interRoundsBudget ctx 0 (ctx.numRounds - 1)
  set Bfin := 10 + (ctx.rcAt (ctx.numRounds - 1)).numQueries *
    (2 * ctx.pAct.roundLeaves (ctx.numRounds - 1) + 2)
  have hSumLe : Binter + (Bfin + 2 * ctx.fln) ≤ 32000 := by
    have hbEq : Binter = 12 * (ctx.numRounds - 1) +
        (Finset.range (ctx.numRounds - 1)).sum (fun k =>
          (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) := by
      simpa [Binter] using interRoundsBudget_eq ctx (ctx.numRounds - 1) 0
    have hsplit : (Finset.range ctx.numRounds).sum (fun k =>
        (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) =
        (Finset.range (ctx.numRounds - 1)).sum (fun k =>
          (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) +
        (ctx.rcAt (ctx.numRounds - 1)).numQueries *
          (2 * ctx.pAct.roundLeaves (ctx.numRounds - 1) + 2) := by
      have hR : ctx.numRounds = (ctx.numRounds - 1) + 1 := by omega
      conv_lhs => rw [hR, Finset.sum_range_succ]
    dsimp only [Bfin]
    omega
  delta qWhirCoreGen
  refine ((queryBound_qInterRoundsFor hctx (ctx.numRounds - 1) 0 cur ch r0Cols (by omega)).bind
    (m := Bfin + 2 * ctx.fln) ?_).mono hSumLe
  intro oMid
  cases oMid with
  | none => exact queryBound_pure_whir () _
  | some pMid =>
    rcases pMid with ⟨cMid, tMid⟩
    refine (queryBound_qFinalRoundFor ctx.pAct (ctx.numRounds - 1) cMid tMid _
      (hctx.qEq (ctx.numRounds - 1) (by omega))).bind (m := 2 * ctx.fln) ?_
    intro oFin
    cases oFin with
    | none => exact queryBound_pure_whir () _
    | some pFin =>
      rcases pFin with ⟨cFin, tFin⟩
      exact queryBound_bind_zero (queryBound_qRunSumcheckRounds ctx.fln cFin tFin)
        fun _ => queryBound_pure_whir () 0

theorem queryBound_whirVerCompGen {ctx : WhirQromGenCtx} (hctx : ctx.OK) (proof : ByteArray) :
    (whirVerCompGen ctx proof).QueryBound whirVerifierQueryBound := by
  delta whirVerCompGen whirVerifierQueryBound
  cases TwoCursor.init proof with
  | none => exact queryBound_pure_whir () 32768
  | some p0 =>
    rcases p0 with ⟨mode, cur0⟩; dsimp only
    by_cases hne : (mode != ctx.p.mode) = true
    · rw [ite_eq_left hne]; exact queryBound_pure_whir () 32768
    · rw [ite_eq_right hne]
      cases cur0.readFrontDigest64 with
      | none => exact queryBound_pure_whir () 32768
      | some p1 =>
        rcases p1 with ⟨cur1, root0⟩; dsimp only
        refine ((queryBound_qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind
          (m := 32010) ?_).mono (by omega)
        intro ch0
        cases ctx.p.mode with
        | transparent =>
          delta qSetupTransparentGen
          refine ((queryBound_qFlush (ch0.observeDigest64 root0)).bind (m := 32005) ?_).mono (by omega)
          rintro ⟨ch1Fl, xof1⟩
          cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
          | none => exact queryBound_pure_whir () 32005
          | some p2 =>
            rcases p2 with ⟨ch2, _⟩; dsimp only
            refine ((queryBound_qReadOod2 cur1 ch2 xof1).bind (m := 32002) ?_).mono (by omega)
            intro oOod
            cases oOod with
            | none => exact queryBound_pure_whir () 32002
            | some p3 =>
              rcases p3 with ⟨cur2, ch3⟩; dsimp only
              refine ((queryBound_qFlush ch3).bind (m := 32000) ?_).mono (by omega)
              rintro ⟨ch3Fl, xof2⟩
              cases sampleChallengeExt5With (xofOnlyOracle xof2) ch3Fl with
              | none => exact queryBound_pure_whir () 32000
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩
                exact queryBound_qWhirCoreGen hctx cur2 ch4 ctx.p.numCols
        | zk =>
          delta qSetupZkGen
          cases cur1.readFrontExt5 with
          | none => exact queryBound_pure_whir () 32010
          | some p2 =>
            rcases p2 with ⟨cur2, maskTarget⟩; dsimp only
            refine ((queryBound_qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind (m := 32006) ?_).mono (by omega)
            intro ch2
            refine ((queryBound_qFlush ch2).bind (m := 32005) ?_).mono (by omega)
            rintro ⟨ch1Fl, xof1⟩
            cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
            | none => exact queryBound_pure_whir () 32005
            | some p3 =>
              rcases p3 with ⟨ch3, _⟩; dsimp only
              cases sampleChallengeExt5With (xofOnlyOracle xof1) ch3 with
              | none => exact queryBound_pure_whir () 32005
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩; dsimp only
                refine ((queryBound_qReadOod2 cur2 ch4 xof1).bind (m := 32002) ?_).mono (by omega)
                intro oOod
                cases oOod with
                | none => exact queryBound_pure_whir () 32002
                | some p5 =>
                  rcases p5 with ⟨cur3, ch5⟩; dsimp only
                  refine ((queryBound_qFlush ch5).bind (m := 32000) ?_).mono (by omega)
                  rintro ⟨ch5Fl, xof2⟩
                  cases sampleChallengeExt5With (xofOnlyOracle xof2) ch5Fl with
                  | none => exact queryBound_pure_whir () 32000
                  | some p6 =>
                    rcases p6 with ⟨ch6, _⟩
                    exact queryBound_qWhirCoreGen hctx cur3 ch6 (ctx.p.numCols + 5)

/-! ### Generalized Key-Recording Structures & Extraction (`R ∈ {4, 5, 6}`) -/

structure InterRoundKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (r : Nat) (rBase : UInt64) (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5)
    (curRoot : Digest64) (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5)
    (qCount foldStartOut : Nat)
    (rd : WhirInterRoundData (whirOracleOfDbFor R D) pAct r curIn chIn claimIn curRoot batchGamma
      zookRhoOpt qCount foldStartOut) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claim1
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D rBase 3 c0s c2s chsSc
  yRoot : WhirQromY
  hRootDb : D (absorb1Key (rBase + 4) rd.t1.state rd.nextRoot) = some yRoot
  yOod0 : WhirQromY
  yOod1 : WhirQromY
  hOod0Db : D (ext5HashKey .whirOod (rd.nextOod[0]!).2) = some yOod0
  hOod1Db : D (ext5HashKey .whirOod (rd.nextOod[1]!).2) = some yOod1
  yFl : WhirQromY
  hFlDb : D (absorb2Key (rBase + 5) (yRoot 0) (yOod0 0) (yOod1 0)) = some yFl
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c3.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDbFor R D) rd.t3 nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (yFl 0)) = some yPow
  hPow0 : yPow 0 = dPow
  yAbsPow : WhirQromY
  hAbsPowDb : D (absorb1Key (rBase + 6) (yFl 0) (yPow 0)) = some yAbsPow
  hMetaOut : ChMeta rd.t6 (rBase + 6) (yAbsPow 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves r) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size =
        (if r == 0 then whirRound0Cols pAct.numCols zookRhoOpt *
          (2 ^ pAct.foldingFactor) * 8 else (2 ^ pAct.foldingFactor) * 40) ∧
      salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves r }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDbFor R D pAct.mode.leafDomain (pAct.roundLeaves r) rd.queries openedRows siblings

inductive InterChainKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (batchGamma : GoldilocksExt5) (zookRhoOpt : Option GoldilocksExt5) (qAt : ℕ → ℕ) :
    {r rem : ℕ} → {curIn : TwoCursor} → {chIn : V7Challenger} → {claimIn : GoldilocksExt5} →
    {rootIn : Digest64} → {foldsIn : Array GoldilocksExt5} → {gluedIn : Array GluedClaim} →
    {curEnd : TwoCursor} → {chEnd : V7Challenger} → {claimEnd : GoldilocksExt5} →
    {rootEnd : Digest64} → {foldsEnd : Array GoldilocksExt5} → {gluedEnd : Array GluedClaim} →
    WhirInterChain (whirOracleOfDbFor R D) pAct batchGamma zookRhoOpt qAt r rem
      curIn chIn claimIn rootIn foldsIn gluedIn curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd → Type where
  | nil {r : ℕ} {cur : TwoCursor} {ch : V7Challenger} {claim : GoldilocksExt5}
      {root : Digest64} {folds : Array GoldilocksExt5} {glued : Array GluedClaim} :
      InterChainKeysInDbGen R D pAct batchGamma zookRhoOpt qAt
        (WhirInterChain.nil (r := r) (cur := cur) (ch := ch) (claim := claim)
          (root := root) (allFolds := folds) (glued := glued))
  | cons {r rem : ℕ} {cur : TwoCursor} {ch : V7Challenger} {claim : GoldilocksExt5}
      {root : Digest64} {folds : Array GoldilocksExt5} {glued : Array GluedClaim}
      {curEnd : TwoCursor} {chEnd : V7Challenger} {claimEnd : GoldilocksExt5}
      {rootEnd : Digest64} {foldsEnd : Array GoldilocksExt5} {gluedEnd : Array GluedClaim}
      {rd : WhirInterRoundData (whirOracleOfDbFor R D) pAct r cur ch claim root batchGamma
        zookRhoOpt (qAt r) (folds.size + pAct.foldingFactor)}
      {rest : WhirInterChain (whirOracleOfDbFor R D) pAct batchGamma zookRhoOpt qAt (r + 1) rem
        rd.c5 rd.t6 rd.claimOut rd.nextRoot (folds ++ rd.roundAlphas) (glued ++ rd.gluedAdded)
        curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd}
      (k : InterRoundKeysInDbGen R D pAct r (6 * r + 2).toUInt64 cur ch claim root batchGamma
        zookRhoOpt (qAt r) (folds.size + pAct.foldingFactor) rd)
      (kRest : InterChainKeysInDbGen R D pAct batchGamma zookRhoOpt qAt rest) :
      InterChainKeysInDbGen R D pAct batchGamma zookRhoOpt qAt (.cons rd rest)

structure FinalRoundKeysInDbGen (R rFin : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (claimIn : GoldilocksExt5) (curRoot : Digest64)
    (qFin : Nat)
    (rd : WhirFinalRoundData (whirOracleOfDbFor R D) pAct rFin curIn chIn claimIn curRoot qFin) : Type where
  cursSc : Fin 4 → TwoCursor
  chsSc : Fin 4 → V7Challenger
  sigmasSc : Fin 4 → GoldilocksExt5
  c0s : Fin 3 → GoldilocksExt5
  c2s : Fin 3 → GoldilocksExt5
  hScLen : rd.roundAlphas.size = 3
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last 3) = rd.t1 ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last 3) = rd.claimOut
  hScStep : ∀ j : Fin 3, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]!
  hScDb : AllScStepsInDb D (6 * rFin + 2).toUInt64 3 c0s c2s chsSc
  hResLe : rd.residual.size ≤ 512
  yRes : WhirQromY
  hResDb : D (resHashKey rd.residual hResLe) = some yRes
  yResAbs : WhirQromY
  hResAbsDb : D (absorb1Key (6 * R).toUInt64 rd.t1.state (yRes 0)) = some yResAbs
  nonce : Goldilocks
  tPow : V7Challenger
  dPow : Digest64
  hPowExt : rd.c2.readFrontBase = some (rd.c4, nonce) ∧
    powDigestWith (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) rd.t1 .whirSumcheck rd.resBytes) nonce = (tPow, dPow) ∧
    checkPowDigest pAct.queryPowBits dPow = true ∧
    rd.t4 = tPow.observeDigest64 dPow
  yPow : WhirQromY
  hPowDb : D (powKey nonce.val (yResAbs 0)) = some yPow
  hPow0 : yPow 0 = dPow
  yPowAbs : WhirQromY
  hPowAbsDb : D (absorb1Key (6 * R + 1).toUInt64 (yResAbs 0) (yPow 0)) = some yPowAbs
  hMetaOut : ChMeta rd.t5 (6 * R + 1).toUInt64 (yPowAbs 0) ByteArray.empty
  openedRows : Array (Array (Array ByteArray))
  siblings : Array Digest64
  hOpenExt : openedRows.size = rd.queries.size ∧
    (∀ i (hi : i < rd.queries.size), rd.queries[i]'hi < 2 ^ pAct.roundLeaves rFin) ∧
    (∀ i (_hi : i < rd.queries.size), ∃ lf salt,
      openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
      rd.payloads[i]!.size = (2 ^ pAct.foldingFactor) * 40 ∧ salt.size = pAct.zkSaltBytes) ∧
    (prunedMmcs (whirMerkleHasherWith (whirOracleOfDbFor R D) pAct.mode.leafDomain)).verifyMultiBatch curRoot
      #[{ width := 1, logHeight := pAct.roundLeaves rFin }] rd.queries openedRows ⟨siblings⟩ = true
  hMkDb : merkleOpeningKeysInDbFor R D pAct.mode.leafDomain (pAct.roundLeaves rFin) rd.queries openedRows siblings

structure TermKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
    (residual : Array GoldilocksExt5)
    (td : WhirTermData (whirOracleOfDbFor R D) pAct curIn chIn evalPoint claimIn baseOods combRand
      allFolds glued residual) : Type where
  cursSc : Fin (pAct.logFinalPolyLen + 1) → TwoCursor
  chsSc : Fin (pAct.logFinalPolyLen + 1) → V7Challenger
  sigmasSc : Fin (pAct.logFinalPolyLen + 1) → GoldilocksExt5
  c0s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  c2s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  hTailSz : td.tail.size = pAct.logFinalPolyLen
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last pAct.logFinalPolyLen) = td.tFin ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last pAct.logFinalPolyLen) = td.claimFin
  hScStep : ∀ j : Fin pAct.logFinalPolyLen, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) td.tail[j.val]!
  hScDb : AllScStepsInDb D (6 * R + 1).toUInt64 pAct.logFinalPolyLen c0s c2s chsSc

structure WhirCoreKeysInDbGen (ctx : WhirQromGenCtx) (D : WhirQromX → Option WhirQromY)
    (curInit : TwoCursor) (chInit : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimInit : GoldilocksExt5) (root0 : Digest64) (batchGamma : GoldilocksExt5)
    (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
    (zookRhoOpt : Option GoldilocksExt5) where
  ext : WhirCoreExtractGen (whirOracleOfDbFor ctx.numRounds D) ctx.pAct curInit chInit evalPoint
    claimInit root0 batchGamma baseOods combRand zookRhoOpt (fun k => (ctx.rcAt k).numQueries)
  kInter : InterChainKeysInDbGen ctx.numRounds D ctx.pAct batchGamma zookRhoOpt
    (fun k => (ctx.rcAt k).numQueries) ext.inter
  kFin : FinalRoundKeysInDbGen ctx.numRounds (ctx.pAct.numRounds - 1) D ctx.pAct ext.curMid ext.chMid
    ext.claimMid ext.rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries ext.rdFin
  kTerm : TermKeysInDbGen ctx.numRounds D ctx.pAct ext.rdFin.c5 ext.rdFin.t5 evalPoint
    ext.rdFin.claimOut baseOods combRand (ext.foldsMid ++ ext.rdFin.roundAlphas) ext.gluedMid
    ext.rdFin.residual ext.td

private theorem shapeValid_zkSaltBytes_le_gen {ctx : WhirQromGenCtx} (hctx : ctx.OK) :
    ctx.pAct.zkSaltBytes ≤ 64 := by
  have hs := hctx.shapeOk
  unfold WhirParams.shapeValid at hs
  simp only [Bool.and_eq_true] at hs
  have htail := hs.2
  unfold WhirQromGenCtx.pAct
  cases hm : ctx.p.mode
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [beq_iff_eq] at htail; omega
  · rw [hm] at htail; dsimp only at htail ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at htail
    change ctx.p.zkSaltBytes ≤ 64; omega

private theorem isWhirAbsSqzRoundFor_inter_sc {R r : ℕ} (hR6 : R ≤ 6) (hr : r + 1 < R) (j : Fin 3) :
    isWhirAbsSqzRoundFor R ((6 * r + 2).toUInt64 + (j.val + 1).toUInt64) = true := by
  have hj : j.val < 3 := j.isLt
  have htn : ((6 * r + 2).toUInt64 + (j.val + 1).toUInt64).toNat = 6 * r + 3 + j.val := by
    simp [Nat.toUInt64, UInt64.toNat_add]; omega
  unfold isWhirAbsSqzRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  left; left; right
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h | h | h <;> (rw [h]; omega)

private theorem isWhirAbsSqzRoundFor_inter_root {R r : ℕ} (hR6 : R ≤ 6) (hr : r + 1 < R) :
    isWhirAbsSqzRoundFor R ((6 * r + 2).toUInt64 + 4) = true := by
  have htn : ((6 * r + 2).toUInt64 + 4).toNat = 6 * r + 6 := by
    simp [Nat.toUInt64, UInt64.toNat_add]; omega
  unfold isWhirAbsSqzRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  left; left; right
  refine ⟨⟨by omega, by omega⟩, ?_⟩; omega

private theorem isWhirPowRoundFor_inter {R r : ℕ} (hR6 : R ≤ 6) (hr : r + 1 < R) :
    isWhirPowRoundFor R ((6 * r + 2).toUInt64 + 6) = true := by
  have htn : ((6 * r + 2).toUInt64 + 6).toNat = 6 * r + 8 := by
    simp [Nat.toUInt64, UInt64.toNat_add]; omega
  unfold isWhirPowRoundFor
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
  right; refine ⟨⟨by omega, by omega⟩, by omega⟩

private theorem qInterRound_allInDb_for {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {r : ℕ} (hr : r + 1 < ctx.numRounds)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64} {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    {foldStartOut : Nat}
    (hmIn : ChMeta chIn (6 * r + 2).toUInt64 stIn ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct r curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt r).numQueries foldStartOut)
    (hAll : AllQueriesInDb H D (qInterRound ctx.pAct r curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    (qInterRound ctx.pAct r curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (rd.c5, rd.t6) ∧
    Nonempty (InterRoundKeysInDbGen ctx.numRounds D ctx.pAct r (6 * r + 2).toUInt64 curIn chIn claimIn
      curRoot batchGamma zookRhoOpt (ctx.rcAt r).numQueries foldStartOut rd) := by
  let R := ctx.numRounds
  let rBase : UInt64 := (6 * r + 2).toUInt64
  have hrLt : r < ctx.numRounds := by omega
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2 : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hcols20 : ctx.pAct.numCols = 20 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.numCols20
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor R D)
        (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  delta qInterRound at hAll ⊢
  rw [hctx.qEq r hrLt] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb_for (R := R) hNoCol 3 rBase stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL
    (fun j => isWhirAbsSqzRoundFor_inter_sc hctx.numRoundsLe6 hr j)
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  rw [rd.hroot] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hFlR, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hmNR : ChMeta (rd.t1.observeDigest64 rd.nextRoot) (rBase + 3) rd.t1.state
      (digest64Bytes rd.nextRoot) :=
    observeDigest64_meta_empty (by simpa using hmT1) rd.nextRoot
  have hneNR : (digest64Bytes rd.nextRoot).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hr4eq : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  obtain ⟨yRoot, hDRoot, hRunFlR, hmFlR⟩ :=
    qFlush_allInDb_ex_for (R := R) hmNR hr4eq hneNR (absorbMsg_digest64_size_le (rBase + 4) _ _) hFlR
  rw [hRunFlR] at hCont2; dsimp only at hCont2
  rw [run_bind_whir, hRunFlR]; dsimp only
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2]; exact rd.hoods
  have hoods2Fl : readOodSamplesWith (whirOracleOfDbFor R D) rd.c2
      (chFlushWith (whirOracleOfDbFor R D) (rd.t1.observeDigest64 rd.nextRoot)) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by
    rw [readOodSamplesWith_eq_flush]; exact hoods2
  have hXofR := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol
    (isWhirAbsSqzRoundFor_inter_root hctx.numRoundsLe6 hr) hDRoot
  obtain ⟨yOod0, yOod1, hDO0, hDO1, hRunOod, hmT3⟩ :=
    qReadOod2_allInDb_for (R := R) hmFlR hXofR hoods2Fl hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunOod]; dsimp only
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq r hrLt]; have := hctx.qpowPos r hrLt; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont3 ⊢; dsimp only at hCont3 ⊢
  obtain ⟨hPowAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hnePair : (digest64PairBytes (yOod0 0) (yOod1 0)).size ≠ 0 := by
    rw [digest64PairBytes_size]; decide
  have hr5eq : rBase + 4 + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr6eq : rBase + 4 + 2 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨yFl, yPow, yAbsPow, hDFl, hDPow, hDAbsPow, htPowEq, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex_for (R := R) hmT3 hr5eq hr6eq hnePair
      (absorbMsg_digest64Pair_size_le (rBase + 5) _ _ _) hpowDig ht4Eq hPowAll
  rw [hRunPow] at hCont4; dsimp only at hCont4
  rw [run_bind_whir, hRunPow]; dsimp only
  have hXofPow := xofOnlyOracle_eq_db_pow_for (R := R) hNoCol
    (isWhirPowRoundFor_inter hctx.numRoundsLe6 hr) hDAbsPow hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDbFor R D) rd.t4) (ctx.pAct.roundLeaves r) (ctx.rcAt r).numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (hctx.qPos r hrLt)]
    exact rd.hqs
  rw [hqsXof] at hCont4 ⊢; dsimp only at hCont4 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen
  rw [hk3, h23, hr0Cols] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  have hparseEq : openedRows.size = rd.queries.size ∧
      (∀ i (hi : i < rd.queries.size), ∃ lf salt,
        openedRows[i]? = some #[#[lf]] ∧ lf = rd.payloads[i]! ++ salt ∧
        rd.payloads[i]!.size =
          (if r == 0 then whirRound0Cols ctx.pAct.numCols zookRhoOpt *
            (2 ^ ctx.pAct.foldingFactor) * 8 else (2 ^ ctx.pAct.foldingFactor) * 40) ∧
        salt.size = ctx.pAct.zkSaltBytes) := by
    refine ⟨horSz, fun i hi => ?_⟩
    obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
    refine ⟨lf, salt, hor, hlf, ?_, hs⟩
    rw [hk3, h23, hr0Cols]; exact hp
  rw [hparse] at hCont4 ⊢; dsimp only at hCont4 ⊢
  have hqSz : rd.queries.size = (ctx.rcAt r).numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont4 ⊢
  obtain ⟨hMkAll, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hmrLe : whirRound0Cols ctx.pAct.numCols zookRhoOpt ≤ 25 :=
    whirRound0Cols_le_25 hcols20 zookRhoOpt
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hparseEq.2 i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz, hk3, h23]
    split_ifs <;> (unfold whirMaxHashBytes; omega)
  have hMkDb := prunedOpeningM_allInDb_for (R := R) hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos r hrLt) hmT4Fl rd.hqs
  rw [run_bind_whir, ← sampleChallengeExt5With_congr_flushed hmT5 hXofPow, rd.hshift]; dsimp only
  have hflT5 : chFlushWith (whirOracleOfDbFor R D) rd.t5 = rd.t5 := chFlushWith_eq_of_empty hmT5.2.2.2.2
  have hmT6 := sampleChallengeExt5With_meta (by rwa [hflT5]) rd.hshift
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, yRoot := yRoot, hRootDb := hDRoot, yOod0 := yOod0, yOod1 := yOod1,
    hOod0Db := hDO0, hOod1Db := hDO1, yFl := yFl, hFlDb := hDFl,
    nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    yAbsPow := yAbsPow, hAbsPowDb := hDAbsPow, hMetaOut := hmT6,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨hparseEq.1, hqsLt, hparseEq.2, hvm⟩, hMkDb := hMkDb }⟩⟩

private theorem qInterRoundsFor_allInDb_for {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    {r rem : ℕ} {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5}
    {rootIn : Digest64} {foldsIn : Array GoldilocksExt5} {gluedIn : Array GluedClaim}
    {curEnd : TwoCursor} {chEnd : V7Challenger} {claimEnd : GoldilocksExt5}
    {rootEnd : Digest64} {foldsEnd : Array GoldilocksExt5} {gluedEnd : Array GluedClaim}
    (chain : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct batchGamma zookRhoOpt
      (fun k => (ctx.rcAt k).numQueries) r rem curIn chIn claimIn rootIn foldsIn gluedIn
      curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd)
    (hsum : r + rem ≤ ctx.numRounds - 1)
    {stIn : Digest64}
    (hmIn : ChMeta chIn (6 * r + 2).toUInt64 stIn ByteArray.empty)
    (hAll : AllQueriesInDb H D (qInterRoundsFor ctx.pAct r rem curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    (qInterRoundsFor ctx.pAct r rem curIn chIn
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (curEnd, chEnd) ∧
    ChMeta chEnd (6 * (r + rem) + 2).toUInt64 chEnd.state ByteArray.empty ∧
    Nonempty (InterChainKeysInDbGen ctx.numRounds D ctx.pAct batchGamma zookRhoOpt
      (fun k => (ctx.rcAt k).numQueries) chain) := by
  induction chain generalizing stIn with
  | nil =>
    simp only [qInterRoundsFor, OracleComp.run_pure, Nat.add_zero]
    exact ⟨trivial, ⟨hmIn.1, hmIn.2.1, hmIn.2.2.1, rfl, hmIn.2.2.2.2⟩, ⟨.nil⟩⟩
  | @cons r rem cur ch claim root folds glued curEnd chEnd claimEnd rootEnd foldsEnd gluedEnd rd rest ih =>
    have hrLt : r + 1 < ctx.numRounds := by have := hctx.numRoundsGe2; omega
    unfold qInterRoundsFor at hAll ⊢
    obtain ⟨hA0, hRest⟩ := allQueriesInDb_bind.mp hAll
    obtain ⟨hRun0, ⟨k0⟩⟩ := qInterRound_allInDb_for hNoCol hctx hrLt hmIn hr0Cols hsaltLe rd hA0
    rw [hRun0] at hRest; dsimp only at hRest
    rw [run_bind_whir, hRun0]; dsimp only
    have hNextR : (6 * r + 2).toUInt64 + 6 = (6 * (r + 1) + 2).toUInt64 := by
      apply UInt64.toNat_inj.mp
      have := hctx.numRoundsLe6
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    have hmNext : ChMeta rd.t6 (6 * (r + 1) + 2).toUInt64 (k0.yAbsPow 0) ByteArray.empty := by
      rw [← hNextR]; exact k0.hMetaOut
    obtain ⟨hRunTail, hmEnd, ⟨kTail⟩⟩ := ih (by omega) hmNext hRest
    have hRadd : r + 1 + rem = r + (rem + 1) := by omega
    rw [hRadd] at hmEnd
    exact ⟨hRunTail, hmEnd, ⟨.cons k0 kTail⟩⟩

private theorem qFinalRoundFor_allInDb_for {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {rFin : ℕ} (hrFinEq : rFin = ctx.numRounds - 1)
    {curIn : TwoCursor} {chIn : V7Challenger} {stIn : Digest64} {claimIn : GoldilocksExt5}
    {curRoot : Digest64}
    (hmIn : ChMeta chIn (6 * rFin + 2).toUInt64 stIn ByteArray.empty)
    (hsaltLe : ctx.pAct.zkSaltBytes ≤ 64)
    (rd : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct rFin
      curIn chIn claimIn curRoot (ctx.rcAt rFin).numQueries)
    (hAll : AllQueriesInDb H D (qFinalRoundFor ctx.pAct rFin curIn chIn)) :
    (qFinalRoundFor ctx.pAct rFin curIn chIn).run H = some (rd.c5, rd.t5) ∧
    Nonempty (FinalRoundKeysInDbGen ctx.numRounds rFin D ctx.pAct curIn chIn claimIn curRoot
      (ctx.rcAt rFin).numQueries rd) := by
  let R := ctx.numRounds
  let rBase : UInt64 := (6 * rFin + 2).toUInt64
  have hRge2 := hctx.numRoundsGe2
  have hRle6 := hctx.numRoundsLe6
  have hrFinLt : rFin < ctx.numRounds := by omega
  have hk3 : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hsc := rd.hsc; rw [hk3] at hsc
  obtain ⟨hScLen, cursSc, chsSc, sigmasSc, c0s, c2s, hc0, hcL, hch0, hchL, hsig0, hsigL, hscStep⟩ :=
    runSumcheckRoundsWith_extract hsc
  have hscStep' : ∀ j : Fin 3, ∃ cMid,
      (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
      cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor R D)
        (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, rd.roundAlphas[j.val]!) ∧
      sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
        (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) rd.roundAlphas[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hscStep j
    have haE : rd.roundAlphas[j.val]'(by omega) = rd.roundAlphas[j.val]! :=
      (getElem!_pos rd.roundAlphas j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrScFin : ∀ j : Fin 3, isWhirAbsSqzRoundFor R (rBase + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 3 := j.isLt
    have htn : (rBase + (j.val + 1).toUInt64).toNat = 6 * (R - 1) + 3 + j.val := by
      dsimp only [rBase]; rw [hrFinEq]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    left; right; omega
  delta qFinalRoundFor at hAll ⊢
  rw [hctx.qEq rFin hrFinLt] at hAll ⊢; dsimp only at hAll ⊢
  obtain ⟨hScAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨hScRun, hmT1, hScDb⟩ := qRunSumcheckRounds_allInDb_for (R := R) hNoCol 3 rBase stIn curIn rd.c1
    chIn rd.t1 chsSc cursSc c0s c2s (fun j => rd.roundAlphas[j.val]!)
    hmIn hc0 hcL hch0 hchL hrScFin (fun j => by obtain ⟨c, a, b, d, _⟩ := hscStep' j; exact ⟨c, a, b, d⟩) hScAll
  rw [hScRun] at hCont1; dsimp only at hCont1
  rw [run_bind_whir, hScRun]; dsimp only
  obtain ⟨cursRes, hr0, hrL, hrSt⟩ := rd.hresRead
  have hReadRes := qReadResCoeffs_eq_of_extract (2 ^ ctx.pAct.logFinalPolyLen) rd.c1 rd.c2
    ByteArray.empty cursRes rd.hresSz hr0 hrL hrSt
  have hResBytesEq : rd.residual.toList.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty =
      encodeExt5Arr rd.residual := by unfold encodeExt5Arr; rw [← Array.foldl_toList]
  have hRdResBytes : rd.resBytes = encodeExt5Arr rd.residual := rd.hresBytes
  rw [hResBytesEq] at hReadRes
  rw [hReadRes] at hCont1 ⊢; dsimp only at hCont1 ⊢
  obtain ⟨hObsAll, hCont2⟩ := allQueriesInDb_bind.mp hCont1
  have hResLe : rd.residual.size ≤ 512 := by
    rw [rd.hresSz]
    have hfl : ctx.pAct.logFinalPolyLen ≤ 9 := hctx.flnLe9
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfl).trans (by decide)
  obtain ⟨yRes, hDRes, hRunObs, hHObs⟩ := qObserveTagged_allInDb_ex_for (R := R)
    (by decide : Blake2bDomain.whirSumcheck ≠ .whirSqueeze) (resArrBytes_size_le hResLe) hObsAll
  rw [hRunObs] at hCont2
  rw [run_bind_whir, hRunObs]
  have hqpowNe : ctx.pAct.queryPowBits ≠ 0 := by rw [hctx.qpowEq rFin hrFinLt]; have := hctx.qpowPos rFin hrFinLt; omega
  obtain ⟨nonce, tPow, dPow, hnonceRead, hpowDig, hpowChk, ht4Eq⟩ :=
    checkRoundPowWith_extract hqpowNe rd.hpow
  rw [hnonceRead] at hCont2 ⊢; dsimp only at hCont2 ⊢
  obtain ⟨hPowAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hmT2 : ChMeta (observeTaggedWith (whirOracleOfDbFor R D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual))
      (rBase + 3) rd.t1.state (digest64Bytes (yRes 0)) := by
    unfold observeTaggedWith; rw [hHObs]
    exact observeDigest64_meta_empty (by simpa using hmT1) _
  have hneResD : (digest64Bytes (yRes 0)).size ≠ 0 := by rw [digest64Bytes_size]; decide
  have hpowDig' : powDigestWith (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) rd.t1 .whirSumcheck (encodeExt5Arr rd.residual)) nonce =
      (tPow, dPow) := by rw [← hRdResBytes]; exact hpowDig
  have h6R : (rBase + 3) + 1 = (6 * R).toUInt64 := by
    apply UInt64.toNat_inj.mp
    dsimp only [rBase]; rw [hrFinEq]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have h6R1 : (rBase + 3) + 2 = (6 * R + 1).toUInt64 := by
    apply UInt64.toNat_inj.mp
    dsimp only [rBase]; rw [hrFinEq]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  obtain ⟨yResAbs, yPow, yPowAbs, hDResAbs, hDPow, hDPowAbs, _, hdPowEq, hRunPow, hmT4Fl⟩ :=
    qPowFlush_allInDb_ex_for (R := R) hmT2 h6R h6R1 hneResD
      (absorbMsg_digest64_size_le (6 * R).toUInt64 _ _) hpowDig' ht4Eq hPowAll
  rw [hRunPow] at hCont3; dsimp only at hCont3
  rw [run_bind_whir, hRunPow]; dsimp only
  have hrPowFin : isWhirPowRoundFor R (6 * R + 1).toUInt64 = true := by
    have htn : (6 * R + 1).toUInt64.toNat = 6 * R + 1 := by simp [Nat.toUInt64]; omega
    unfold isWhirPowRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    left; exact ⟨by omega, trivial⟩
  have hXofPow := xofOnlyOracle_eq_db_pow_for (R := R) hNoCol hrPowFin hDPowAbs hDPow rfl
  have hqsXof : sampleQueryIndicesWith (xofOnlyOracle fun i => yPow i.succ)
      (chFlushWith (whirOracleOfDbFor R D) rd.t4) (ctx.pAct.roundLeaves rFin) (ctx.rcAt rFin).numQueries =
      some (rd.t5, rd.queries) := by
    rw [← sampleQueryIndicesWith_congr_flushed hmT4Fl hXofPow,
      ← sampleQueryIndicesWith_eq_flush _ _ _ _ (hctx.qPos rFin hrFinLt)]
    exact rd.hqs
  rw [hqsXof] at hCont3 ⊢; dsimp only at hCont3 ⊢
  have h23 : (2 : Nat) ^ 3 = 8 := rfl
  have hopen := rd.hopen; rw [hk3, h23] at hopen
  obtain ⟨openedRows, siblings, hparse, hvm⟩ := readAndVerifyPrunedOpeningWith_eq_parse hopen
  obtain ⟨hqsLt, horSz, _, hrowProps⟩ := parsePrunedOpening_props hparse
  rw [hparse] at hCont3 ⊢; dsimp only at hCont3 ⊢
  have hqSz : rd.queries.size = (ctx.rcAt rFin).numQueries := (sampleQueryIndicesWith_extract rd.hqs).2.1
  rw [ite_eq_left hqSz.le] at hCont3 ⊢
  obtain ⟨hMkAll, _⟩ := allQueriesInDb_bind.mp hCont3
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hRowsLe : ∀ i (hi : i < rd.queries.size), ∃ lf : ByteArray,
      openedRows[i]? = some #[#[lf]] ∧ lf.size ≤ whirMaxHashBytes := by
    intro i hi
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := hrowProps i hi
    refine ⟨lf, hor, ?_⟩
    rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
  have hMkDb := prunedOpeningM_allInDb_for (R := R) hLeafDomNe hvm hRowsLe hMkAll
  have hmT5 := sampleQueryIndicesWith_meta (hctx.qPos rFin hrFinLt) hmT4Fl rd.hqs
  rw [run_bind_whir]
  refine ⟨rfl, ⟨{
    cursSc := cursSc, chsSc := chsSc, sigmasSc := sigmasSc, c0s := c0s, c2s := c2s,
    hScLen := hScLen, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩, hScStep := hscStep',
    hScDb := hScDb, hResLe := hResLe, yRes := yRes, hResDb := hDRes,
    yResAbs := yResAbs, hResAbsDb := hDResAbs, nonce := nonce, tPow := tPow, dPow := dPow,
    hPowExt := ⟨hnonceRead, hpowDig, hpowChk, ht4Eq⟩,
    yPow := yPow, hPowDb := hDPow, hPow0 := hdPowEq.symm,
    yPowAbs := yPowAbs, hPowAbsDb := hDPowAbs, hMetaOut := hmT5,
    openedRows := openedRows, siblings := siblings,
    hOpenExt := ⟨horSz, hqsLt, fun i hi => by
      obtain ⟨lf, salt, hor, hlf, hp, hs⟩ := hrowProps i hi
      exact ⟨lf, salt, hor, hlf, by rw [hk3, h23]; exact hp, hs⟩, hvm⟩,
    hMkDb := hMkDb }⟩⟩

private theorem qWhirCoreGen_allInDb {H : WhirQromX → WhirQromY} {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D) {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {curInit : TwoCursor} {chInit : V7Challenger} {stInit : Digest64}
    {evalPoint : Array GoldilocksExt5} {claimInit : GoldilocksExt5} {root0 : Digest64}
    {batchGamma : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {combRand : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5}
    (hmInit : ChMeta chInit 2 stInit ByteArray.empty)
    (hr0Cols : whirRound0Cols ctx.pAct.numCols zookRhoOpt =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))
    (hcore : verifyWhirCoreWith (whirOracleOfDbFor ctx.numRounds D) ctx.pAct curInit chInit
      evalPoint claimInit root0 batchGamma baseOods combRand zookRhoOpt = true)
    (hAll : AllQueriesInDb H D (qWhirCoreGen ctx curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5))) :
    Nonempty (WhirCoreKeysInDbGen ctx D curInit chInit evalPoint claimInit root0 batchGamma
      baseOods combRand zookRhoOpt) := by
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  have hsaltLe := shapeValid_zkSaltBytes_le_gen hctx
  obtain ⟨ext⟩ := verifyWhirCoreWith_fullR_extract
    (qAt := fun k => (ctx.rcAt k).numQueries)
    (by rw [hpR]; exact hctx.numRoundsGe2)
    (fun r hr => hctx.qEq r (by rwa [hpR] at hr)) hcore
  delta qWhirCoreGen at hAll
  obtain ⟨hInterAll, hC1⟩ := allQueriesInDb_bind.mp hAll
  have hm0 : ChMeta chInit (6 * 0 + 2).toUInt64 stInit ByteArray.empty := hmInit
  have hInterAll' : AllQueriesInDb H D (qInterRoundsFor ctx.pAct 0 (ctx.pAct.numRounds - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hpR]; exact hInterAll
  obtain ⟨hInterRun, hmMid, ⟨kInter⟩⟩ := qInterRoundsFor_allInDb_for hNoCol hctx hr0Cols hsaltLe
    ext.inter (by rw [hpR]; omega) hm0 hInterAll'
  have hInterRun' : (qInterRoundsFor ctx.pAct 0 (ctx.numRounds - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H =
      some (ext.curMid, ext.chMid) :=
    (congrArg (fun n => (qInterRoundsFor ctx.pAct 0 (n - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)).run H) hpR).symm.trans hInterRun
  rw [hInterRun'] at hC1; dsimp only at hC1
  obtain ⟨hFinAll, hC2⟩ := allQueriesInDb_bind.mp hC1
  have hrFinEq : ctx.pAct.numRounds - 1 = ctx.numRounds - 1 := by rw [hpR]
  have hmMid' : ChMeta ext.chMid (6 * (ctx.pAct.numRounds - 1) + 2).toUInt64 ext.chMid.state ByteArray.empty := by
    simpa using hmMid
  have hFinAll' : AllQueriesInDb H D (qFinalRoundFor ctx.pAct (ctx.pAct.numRounds - 1) ext.curMid ext.chMid) := by
    rw [hrFinEq]; exact hFinAll
  obtain ⟨hFinRun, ⟨kFin⟩⟩ := qFinalRoundFor_allInDb_for hNoCol hctx hrFinEq hmMid' hsaltLe ext.rdFin hFinAll'
  have hFinRun' : (qFinalRoundFor ctx.pAct (ctx.numRounds - 1) ext.curMid ext.chMid).run H =
      some (ext.rdFin.c5, ext.rdFin.t5) :=
    (congrArg (fun n => (qFinalRoundFor ctx.pAct n ext.curMid ext.chMid).run H) hrFinEq).symm.trans hFinRun
  rw [hFinRun'] at hC2; dsimp only at hC2
  obtain ⟨hTermAll, _⟩ := allQueriesInDb_bind.mp hC2
  obtain ⟨hTailSz, cursT, chsT, sigsT, c0T, c2T, hc0, hcL, hch0, hchL, hsig0, hsigL, hstT⟩ :=
    runSumcheckRoundsWith_extract ext.td.hsc
  have hstT' : ∀ j : Fin ctx.pAct.logFinalPolyLen, ∃ cMid,
      (cursT j.castSucc).readFrontExt5 = some (cMid, c0T j) ∧
      cMid.readFrontExt5 = some (cursT j.succ, c2T j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D)
        (observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (chsT j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0T j) (c2T j))) = some (chsT j.succ, ext.td.tail[j.val]!) ∧
      sigsT j.succ = sumcheckEvalDeg2 (c0T j)
        (sumcheckRecoverC1 (sigsT j.castSucc) (c0T j) (c2T j)) (c2T j) ext.td.tail[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hstT j
    have haE : ext.td.tail[j.val]'(by omega) = ext.td.tail[j.val]! :=
      (getElem!_pos ext.td.tail j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrTerm : ∀ j : Fin ctx.fln,
      isWhirAbsSqzRoundFor ctx.numRounds ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 9 := lt_of_lt_of_le j.isLt hctx.flnLe9
    have hR6 := hctx.numRoundsLe6
    have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64).toNat =
        6 * ctx.numRounds + 2 + j.val := by
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    right; omega
  obtain ⟨_, _, hScDbT⟩ := qRunSumcheckRounds_allInDb_for (R := ctx.numRounds) hNoCol ctx.fln
    (6 * ctx.numRounds + 1).toUInt64 (kFin.yPowAbs 0) ext.rdFin.c5 ext.td.cFin
    ext.rdFin.t5 ext.td.tFin chsT cursT c0T c2T (fun j => ext.td.tail[j.val]!)
    kFin.hMetaOut hc0 hcL hch0 hchL hrTerm
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hstT' j; exact ⟨c, a, b, d⟩) hTermAll
  exact ⟨{
    ext := ext, kInter := kInter, kFin := kFin,
    kTerm := {
      cursSc := cursT, chsSc := chsT, sigmasSc := sigsT, c0s := c0T, c2s := c2T,
      hTailSz := hTailSz, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩,
      hScStep := hstT', hScDb := hScDbT } }⟩

private theorem isWhirAbsSqzRoundFor_one (R : ℕ) : isWhirAbsSqzRoundFor R 1 = true := by
  unfold isWhirAbsSqzRoundFor; simp

private theorem isWhirAbsSqzRoundFor_two (R : ℕ) : isWhirAbsSqzRoundFor R 2 = true := by
  unfold isWhirAbsSqzRoundFor; simp

private theorem qSetupTransparentGen_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {cur1 cur2 : TwoCursor} {ch0 ch2 ch3 ch4 : V7Challenger} {root0 : Digest64}
    {batchGamma combRand : GoldilocksExt5} {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hgamma : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0) =
      some (ch2, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur1 ch2 ctx.p.oodSamples =
      some (cur2, ch3, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, combRand))
    (hAll : AllQueriesInDb H D (qSetupTransparentGen ctx cur1 ch0 root0)) :
    ∃ (y1 yO0 yO1 y2 : WhirQromY),
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCoreGen ctx cur2 ch4 ctx.p.numCols) := by
  set R := ctx.numRounds
  delta qSetupTransparentGen at hAll
  have hmObs : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hFl1, hCont2⟩ := allQueriesInDb_bind.mp hAll
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex_for (R := R) hmObs h01
    (by rw [digest64Bytes_size]; decide) (absorbMsg_digest64_size_le 1 _ _) hFl1
  rw [hRunFl1] at hCont2; dsimp only at hCont2
  have hXof1 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_one R) hD1
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) (ch0.observeDigest64 root0)) = some (ch2, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hgamma
  rw [hgammaXof] at hCont2; dsimp only at hCont2
  have hmCh2 := sampleChallengeExt5With_meta hmFl1 hgamma
  obtain ⟨hOodAll, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) cur1 ch2 2 = some (cur2, ch3, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh3⟩ := qReadOod2_allInDb_for (R := R) hmCh2 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont3; dsimp only at hCont3
  obtain ⟨hFl2, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex_for (R := R) hmCh3 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont4; dsimp only at hCont4
  have hXof2 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_two R) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch3) = some (ch4, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont4; dsimp only at hCont4
  exact ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, sampleChallengeExt5With_meta hmFl2 hcomb, hCont4⟩

private theorem qSetupZkGen_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    {cur1 cur2 cur3 : TwoCursor} {ch0 ch3 ch4 ch5 ch6 : V7Challenger} {root0 : Digest64}
    {maskTarget zookRho batchGamma combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hmask : cur1.readFrontExt5 = some (cur2, maskTarget))
    (hrho : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D)
      (observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)) = some (ch3, zookRho))
    (hgamma : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma))
    (hoods : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch4 ctx.p.oodSamples =
      some (cur3, ch5, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch5 = some (ch6, combRand))
    (hAll : AllQueriesInDb H D (qSetupZkGen ctx cur1 ch0 root0)) :
    ∃ (yMask y1 yO0 yO1 y2 : WhirQromY),
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCoreGen ctx cur3 ch6 (ctx.p.numCols + 5)) := by
  set R := ctx.numRounds
  delta qSetupZkGen at hAll
  rw [hmask] at hAll; dsimp only at hAll
  have hmObsR : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hMaskAll, hCont2⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨yMask, hDMask, hRunMask, hHMask⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMaskAll
  rw [hRunMask] at hCont2
  set ch2 := observeTaggedWith (whirOracleOfDbFor R D) (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  have hmCh2 : ChMeta ch2 0 ch0.state (digest64PairBytes root0 (yMask 0)) := by
    dsimp only [ch2]; unfold observeTaggedWith; rw [hHMask]
    exact observeDigest64_meta_one hmObsR _
  obtain ⟨hFl1, hCont3⟩ := allQueriesInDb_bind.mp hCont2
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex_for (R := R) hmCh2 h01
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 1 _ _ _) hFl1
  rw [hRunFl1] at hCont3; dsimp only at hCont3
  have hXof1 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_one R) hD1
  have hrhoXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch2) = some (ch3, zookRho) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hrho
  rw [hrhoXof] at hCont3; dsimp only at hCont3
  have hmCh3 := sampleChallengeExt5With_meta hmFl1 hrho
  have hflCh3 : chFlushWith (whirOracleOfDbFor R D) ch3 = ch3 := chFlushWith_eq_of_empty hmCh3.2.2.2.2
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch3 =
      some (ch4, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh3 hXof1]; exact hgamma
  rw [hgammaXof] at hCont3; dsimp only at hCont3
  have hmCh4 := sampleChallengeExt5With_meta (by rwa [hflCh3]) hgamma
  obtain ⟨hOodAll, hCont4⟩ := allQueriesInDb_bind.mp hCont3
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) cur2 ch4 2 = some (cur3, ch5, baseOods) := by
    rw [← hctx.ood2]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh5⟩ := qReadOod2_allInDb_for (R := R) hmCh4 hXof1 hoods2 hOodAll
  rw [hRunOod] at hCont4; dsimp only at hCont4
  obtain ⟨hFl2, hCont5⟩ := allQueriesInDb_bind.mp hCont4
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex_for (R := R) hmCh5 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hCont5; dsimp only at hCont5
  have hXof2 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_two R) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch5) = some (ch6, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hCont5; dsimp only at hCont5
  exact ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2,
    sampleChallengeExt5With_meta hmFl2 hcomb, hCont5⟩

theorem whirVerCompGen_records_all_keys_transparent {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .transparent)
    {proof : ByteArray}
    (hacc : verifyTransparentMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerCompGen ctx proof)) :
    ∃ (cur0 cur1 cur2 : TwoCursor) (ch2 ch3 ch4 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      D (absorb1Key 1 ch0.state root0) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch4 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0) =
        some (ch2, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur1 ch2 ctx.p.oodSamples =
        some (cur2, ch3, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        (∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      Nonempty (WhirCoreKeysInDbGen ctx D cur2 ch4 ctx.evalPointArr claim0 root0 batchGamma
        baseOods combRand none) := by
  obtain ⟨_, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0,
    batchGamma, baseOods, combRand, hcur0, hroot0, hgamma, hoods, hcomb, hcl0, hcore⟩ :=
    verifyTransparentMultiWith_guards_full hacc
  have hinitT : TwoCursor.init proof = some (.transparent, cur0) :=
    (twoCursor_init_transparent_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerCompGen at hAll
  rw [hinitT, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb_for (R := ctx.numRounds) hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr).state ByteArray.empty := chInitWith_meta _ _
  obtain ⟨y1, yO0, yO1, y2, hD1, hDO0, hDO1, hD2, hmCh4, hCont4⟩ :=
    qSetupTransparentGen_allInDb hNoCol hctx hm0 hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDbFor ctx.numRounds D) ctx.pAct cur2 ch4
      ctx.evalPointArr claim0 root0 batchGamma baseOods combRand none = true := by
    rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols none =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]
  have hContCore : AllQueriesInDb H D (qWhirCoreGen ctx cur2 ch4
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont4
  have hCoreKeys := qWhirCoreGen_allInDb hNoCol hctx hmCh4 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, ch2, ch3, ch4, claim0, root0, batchGamma, baseOods, combRand,
    y1, yO0, yO1, y2, hcur0, hroot0, hD1, hDO0, hDO1, hD2, hmCh4, hgamma, hoods, hcomb, hcl0,
    hCoreKeys⟩

theorem whirVerCompGen_records_all_keys_zk {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {proof : ByteArray}
    (hacc : verifyZkMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr proof = true)
    (hAll : AllQueriesInDb H D (whirVerCompGen ctx proof)) :
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (maskTarget zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (yMask y1 yO0 yO1 y2 : WhirQromY),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr
      let ch2 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (ch0.observeDigest64 root0)
        .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      cur0 = ⟨proof, 4, proof.size⟩ ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (absorb2Key 1 ch0.state root0 (yMask 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch6 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma) ∧
      readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch4 ctx.p.oodSamples =
        some (cur3, ch5, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch5 = some (ch6, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin ctx.targetsArr.size,
          GoldilocksExt5.toModel ctx.targetsArr[c.val] * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
          GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho) +
        (∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2) ∧
      Nonempty (WhirCoreKeysInDbGen ctx D cur3 ch6 (ctx.evalPointArr.push GoldilocksExt5.zero)
        claim0 root0 batchGamma baseOods combRand (some zookRho)) := by
  obtain ⟨_, _, _, _, _, hsz4, hb0, hb1, hb2, hb3, cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6,
    claim0, root0, maskTarget, zookRho, batchGamma, baseOods, combRand, hcur0, hroot0, hmask,
    hrho, hgamma, hoods, hcomb, hcl0, hcore⟩ := verifyZkMultiWith_guards_full hacc
  have hinitZ : TwoCursor.init proof = some (.zk, cur0) :=
    (twoCursor_init_zk_iff proof cur0).mpr ⟨hsz4, hb0, hb1, hb2, hb3, hcur0⟩
  delta whirVerCompGen at hAll
  rw [hinitZ, hmode] at hAll; simp only at hAll
  rw [show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb_for (R := ctx.numRounds) hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr).state ByteArray.empty := chInitWith_meta _ _
  obtain ⟨yMask, y1, yO0, yO1, y2, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hCont5⟩ :=
    qSetupZkGen_allInDb hNoCol hctx hm0 hmask hrho hgamma hoods hcomb hCont1
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hcoreAct : verifyWhirCoreWith (whirOracleOfDbFor ctx.numRounds D) ctx.pAct cur3 ch6
      (ctx.evalPointArr.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
      (some zookRho) = true := by rw [hpActEq]; exact hcore
  have hr0Eq : whirRound0Cols ctx.pAct.numCols (some zookRho) =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]; rfl
  have hContCore : AllQueriesInDb H D (qWhirCoreGen ctx cur3 ch6
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hmode]; exact hCont5
  have hCoreKeys := qWhirCoreGen_allInDb hNoCol hctx hmCh6 hr0Eq hcoreAct hContCore
  exact ⟨cur0, cur1, cur2, cur3, ch3, ch4, ch5, ch6, claim0, root0, maskTarget, zookRho,
    batchGamma, baseOods, combRand, yMask, y1, yO0, yO1, y2,
    hcur0, hroot0, hmask, hDMask, hD1, hDO0, hDO1, hD2, hmCh6, hrho, hgamma, hoods, hcomb, hcl0,
    hCoreKeys⟩

/-- Generalized QROM experiment with `Nv`-query reversible classical WHIR verifier (`R ∈ {4, 5, 6}`). -/
noncomputable def runVerifierInQromGen {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QState (COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg (fun a => whirVerCompGen ctx (proofOf a)) whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv)
      (Q + Nv))

private theorem stdRun_ver_support_spec_gen {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx) (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (WhirQromX × (WhirQromY × W_aux)))
    (Q Nv : ℕ) (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY)
    (hne : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp (fun a => whirVerCompGen ctx (proofOf a)) whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val (whirVerCompGen ctx (proofOf (verSavedAdv s)))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0)) := by
  let comp := fun a => whirVerCompGen ctx (proofOf a)
  have hAdvExt : ∀ j, IsUnitary (liftAdvStep (Nv := Nv) (advU j)) := fun j =>
    isUnitary_liftAdvStep (hAdvU j)
  have hVerU : ∀ j, IsUnitary (verUOfComp comp whirX0 whirY0 Nv j) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  set M : ℝ := (Fintype.card (WhirQromX → WhirQromY) : ℝ)
  have hpt : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) =
      verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
        (permOracleV whirOpY)
        (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s /
        ((Real.sqrt M : ℝ) : ℂ) := by
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' =>
        stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
            (verUOfComp comp whirX0 whirY0 Nv))
          (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) =
        c • runWithOracle H (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
            (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvExt hVerU) (isUnitary_permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Nv, div_eq_inv_mul]
      rfl
    change verFinalOfComp whirX0 Nv (fun a' =>
      stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) s = _
    rw [hfn, hVerFin.map_smul, div_eq_inv_mul]; rfl
  have hne' : verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
      (permOracleV whirOpY)
      (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s ≠ 0 := by
    intro hz; apply hne; rw [hpt, hz, zero_div]
  rw [verFinal_runWithOracle_verUOfComp_eq_perm] at hne'
  let π := verFullPerm comp whirOpY whirX0 whirY0 Nv H
  let pre := π.symm s
  have hpre_reg : pre.2.2.2 = verRegInit whirX0 whirY0 Nv := by
    by_contra hnot; apply hne'
    change runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
      (liftAdvInit whirX0 whirY0 Nv ψ0) Q pre = 0
    rw [runWithOracle_liftAdvStep whirOpY whirX0 whirY0 Nv H hAdvU ψ0 Q pre]; simp [hnot]
  have hs_eq : s = π (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
    have hpre_eq : pre = (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
      rcases pre with ⟨xP, yP, wP, rP⟩; dsimp only at hpre_reg; rw [hpre_reg]
    rw [← hpre_eq]; exact (π.apply_symm_apply s).symm
  have hspec := verFullPerm_spec comp whirOpY whirX0 whirY0 whirOpY_zero Nv H (pre.1, (pre.2.1, pre.2.2.1))
  rw [← hs_eq] at hspec
  rw [hspec.1]
  exact hspec.2

/-- **Generalized Unconditional QROM Reduction Theorem (`runVerifierInQromGen_measProb_le`):**
For ANY `R ∈ {4, 5, 6}` ladder certified at `(7/8)/2^259`, ANY `Q`-query quantum adversary,
and ANY `Nv ≥ whirVerifierQueryBound` with `Q + Nv ≤ 2^128`:
`measProb Forge (runVerifierInQromGen ...) ≤ (62 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`! -/
theorem runVerifierInQromGen_measProb_le {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop)
    [DecidablePred Forge]
    (hRed : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (D : WhirQromX → Option WhirQromY),
      (∃ H : WhirQromX → WhirQromY,
        AllQueriesInDb H D (whirVerCompGen ctx (proofOf (verSavedAdv s)))) →
      Forge (s, D) → WhirDbBadGen ctx D) :
    measProb Forge (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  let comp := fun a => whirVerCompGen ctx (proofOf a)
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp whirX0 whirY0 Nv k) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit whirX0 whirY0 Nv ψ0) :=
    isUnitState_liftAdvInit whirX0 whirY0 Nv hψ0
  set coAlg := verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv
  set ψ_co := runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv
  set φ_std : QState (StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
    liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv))
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, runVerifierInQromGen, φ_std, coAlg, verCOAlg]
    rw [decompAll_liftAdv hVerFin,
      decompAll_runAlg_eq_embedStd (isUnitary_permOracleV whirOpY) _ (fun _ => rfl)
        (liftAdvInit whirX0 whirY0 Nv ψ0) rfl (Q + Nv),
      liftAdv_embedStd hVerFin]
    rfl
  have hφ_unit : IsUnitState φ_std :=
    (isUnitary_liftAdvStd hVerFin).preserve_unit
      (isUnitState_stdRun (isUnitary_combinedSteps Q hAdvExt hVerU)
        (isUnitary_permOracleV whirOpY) hψ0Ext (Q + Nv))
  let ErrRec : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop :=
    fun st => True ∧ ∃ (k : Fin Nv) (p : WhirQromX × WhirQromY),
      verTranscript st.1 k = some p ∧ st.2 p.1 ≠ some p.2
  have hCons : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY),
      φ_std (s, H) ≠ 0 → ∀ (k : Fin Nv) (p : WhirQromX × WhirQromY),
        verTranscript s k = some p → H p.1 = p.2 := by
    intro s H hne k p hp
    have hsp := (stdRun_ver_support_spec_gen ctx proofOf hAdvU ψ0 Q Nv s H hne).2 k
    unfold verTranscript at hp
    cases htk : verTrX s k with
    | none => simp [htk] at hp
    | some x =>
      simp only [htk, Option.map_some, Option.some.injEq] at hp
      subst hp; rw [htk, Option.getD_some] at hsp; exact hsp.symm
  have hSupp : ∀ s D, ψ_co (s, D) ≠ 0 → ∃ H : WhirQromX → WhirQromY, φ_std (s, H) ≠ 0 := by
    intro s D hne
    by_contra hall; push Not at hall
    have hzeroEmb : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) (embedStd φ_std) = 0 := by
      rw [measProb_embedStd _ (fun st => st.1 = s) (fun st => st.1 = s) (fun _ _ => Iff.rfl)]
      rw [measProb, sqNorm]
      refine Finset.sum_eq_zero fun ⟨a, H⟩ _ => ?_
      by_cases ha : a = s
      · subst ha; simp [proj, hall H]
      · simp [proj, ha]
    have hzeroCo : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co = 0 := by
      rw [← measProb_adv_decompAll (P := fun a => a = s) ψ_co, hdecomp, hzeroEmb]
    have hle : ‖ψ_co (s, D)‖ ^ 2 ≤ measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co := by
      rw [measProb, sqNorm]
      have hterm : ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co (s, D)‖ ^ 2 =
          ‖ψ_co (s, D)‖ ^ 2 := by simp [proj]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun st _ => sq_nonneg ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co st‖)
        (Finset.mem_univ (s, D))
    rw [hzeroCo] at hle
    have hnorm0 : ‖ψ_co (s, D)‖ = 0 := by nlinarith [norm_nonneg (ψ_co (s, D))]
    exact hne (norm_eq_zero.mp hnorm0)
  have hUnion : measProb Forge ψ_co ≤
      measProb (fun st => WhirDbBadGen ctx st.2) ψ_co + measProb ErrRec ψ_co := by
    simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨s, D⟩ _ => ?_
    by_cases hF : Forge (s, D)
    · by_cases hz : ψ_co (s, D) = 0
      · simp [proj, hz]
      · by_cases hE : ErrRec (s, D)
        · simp only [proj, hF, hE, ↓reduceIte]
          linarith [sq_nonneg ‖if WhirDbBadGen ctx D then ψ_co (s, D) else 0‖]
        · obtain ⟨H, hHne⟩ := hSupp s D hz
          obtain ⟨hTrX, hTrY⟩ := stdRun_ver_support_spec_gen ctx proofOf hAdvU ψ0 Q Nv s H hHne
          have hAllIn : AllQueriesInDb H D (whirVerCompGen ctx (proofOf (verSavedAdv s))) := by
            refine allQueriesInDb_of_verTrace ((queryBound_whirVerCompGen hctx _).mono hNv)
              (H := H) (D := D) (ans := trYFun whirY0 (verTrY s)) fun k hk x hq => ?_
            let kf : Fin Nv := ⟨k, hk⟩
            have htx : verTrX s kf = some x := (hTrX kf).trans hq
            have hty : verTrY s kf = H x := by
              have h1 := hTrY kf; rw [htx, Option.getD_some] at h1; exact h1
            have hDx : D x = some (H x) := by
              by_contra hneD
              exact hE ⟨trivial, kf, (x, verTrY s kf), by simp [verTranscript, htx], by rwa [hty]⟩
            exact ⟨by simp [trYFun, hk, kf, hty], hDx⟩
          have hBad : WhirDbBadGen ctx D := hRed s D ⟨H, hAllIn⟩ hF
          simp only [proj, hF, hBad, ↓reduceIte]
          linarith [sq_nonneg ‖if ErrRec (s, D) then ψ_co (s, D) else 0‖]
    · simp only [proj, hF, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDbBound : measProb (fun st => WhirDbBadGen ctx st.2) ψ_co ≤
      (61 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    dsimp only [ψ_co, runVerifierInQromGen]
    rw [measProb_db_liftAdv hVerFin (WhirDbBadGen ctx)]
    exact whir_qrom_gen_db_bound_128_arith hctx (isUnitary_permOracleV whirOpY) coAlg (fun _ => rfl) hN
  have hRecBound : measProb ErrRec ψ_co ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    have h1 := zhandry_recording_error_bound hdecomp verTranscript hCons (fun _ => True)
    have hTrue : measProb (fun _ : StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY => True)
        φ_std = 1 := by
      rw [measProb, sqNorm]
      have : ∀ st, ‖proj (fun _ => True) φ_std st‖ ^ 2 = ‖φ_std st‖ ^ 2 := fun _ => by simp [proj]
      simp_rw [this]; exact hφ_unit
    rw [hTrue, mul_one] at h1
    have hNv1 : 1 ≤ Nv := le_trans (by unfold whirVerifierQueryBound; decide) hNv
    exact h1.trans (whir_recording_error_le hNv1)
  have hSum := add_le_add hDbBound hRecBound
  linarith [hUnion, hSum]


/-! ## 6. Reversible `Nv`-Query Classical Verifier for `verifyWhirZkWithWeightWith` (`F9 05`) -/

/-- Setup + core oracle computation for ZK mode with `ExtraMaskOpening` (`F9 05`). -/
noncomputable def qSetupZkWithWeightGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (cur1 : TwoCursor) (ch0 : V7Challenger) (root0 : Digest64) : WhirComp Unit :=
  match cur1.readFrontExt5 with
  | none => .pure ()
  | some (cur2, maskTarget) =>
    if em.rDots.size != ctx.p.numCols || decide (em.msbWeights.size > 2 ^ ctx.p.logNumRows) then
      .pure ()
    else
      (qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind fun ch2a =>
        (qObserveTagged ch2a .whirSumcheck
          (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)).bind fun ch2b =>
          (qObserveTagged ch2b .whirSumcheck (encodeExt5Arr em.rDots)).bind fun ch2c =>
            (qObserveTagged ch2c .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)).bind fun ch2 =>
              (qFlush ch2).bind fun pFl1 =>
                match sampleChallengeExt5With (xofOnlyOracle pFl1.2) pFl1.1 with
                | none => .pure ()
                | some (ch3, _) =>
                  match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch3 with
                  | none => .pure ()
                  | some (ch4, _) =>
                    match sampleChallengeExt5With (xofOnlyOracle pFl1.2) ch4 with
                    | none => .pure ()
                    | some (ch5, _) =>
                      (qReadOod2 cur2 ch5 pFl1.2).bind fun oOod =>
                        match oOod with
                        | none => .pure ()
                        | some (cur3, ch6) =>
                          (qFlush ch6).bind fun pFl2 =>
                            match sampleChallengeExt5With (xofOnlyOracle pFl2.2) pFl2.1 with
                            | none => .pure ()
                            | some (ch7, _) => qWhirCoreGen ctx cur3 ch7 (ctx.p.numCols + 5)

/-- Generalized bounded-query classical WHIR-ZK verifier with `ExtraMaskOpening` (`F9 05`). -/
noncomputable def whirVerCompGenWithWeight (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proof : ByteArray) : WhirComp Unit :=
  match TwoCursor.init proof with
  | none => .pure ()
  | some (mode, cur0) =>
    if mode != .zk then .pure ()
    else
      match cur0.readFrontDigest64 with
      | none => .pure ()
      | some (cur1, root0) =>
        (qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind fun ch0 =>
          qSetupZkWithWeightGen ctx em cur1 ch0 root0

theorem queryBound_whirVerCompGenWithWeight {ctx : WhirQromGenCtx} (hctx : ctx.OK)
    (em : ExtraMaskOpening) (proof : ByteArray) :
    (whirVerCompGenWithWeight ctx em proof).QueryBound whirVerifierQueryBound := by
  delta whirVerCompGenWithWeight whirVerifierQueryBound
  cases TwoCursor.init proof with
  | none => exact queryBound_pure_whir () 32768
  | some p0 =>
    rcases p0 with ⟨mode, cur0⟩; dsimp only
    by_cases hne : (mode != .zk) = true
    · rw [ite_eq_left hne]; exact queryBound_pure_whir () 32768
    · rw [ite_eq_right hne]
      cases cur0.readFrontDigest64 with
      | none => exact queryBound_pure_whir () 32768
      | some p1 =>
        rcases p1 with ⟨cur1, root0⟩; dsimp only
        refine ((queryBound_qInitChallenger ctx.p ctx.evalPointArr ctx.targetsArr).bind
          (m := 32010) ?_).mono (by omega)
        intro ch0
        delta qSetupZkWithWeightGen
        cases cur1.readFrontExt5 with
        | none => exact queryBound_pure_whir () 32010
        | some p2 =>
          rcases p2 with ⟨cur2, maskTarget⟩; dsimp only
          by_cases hem : (em.rDots.size != ctx.p.numCols ||
              decide (em.msbWeights.size > 2 ^ ctx.p.logNumRows)) = true
          · rw [ite_eq_left hem]; exact queryBound_pure_whir () 32010
          · rw [ite_eq_right hem]
            refine ((queryBound_qObserveTagged (ch0.observeDigest64 root0) .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)).bind (m := 32009) ?_).mono (by omega)
            intro ch2a
            refine ((queryBound_qObserveTagged ch2a .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)).bind (m := 32008) ?_).mono (by omega)
            intro ch2b
            refine ((queryBound_qObserveTagged ch2b .whirSumcheck
              (encodeExt5Arr em.rDots)).bind (m := 32007) ?_).mono (by omega)
            intro ch2c
            refine ((queryBound_qObserveTagged ch2c .whirSumcheck
              (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)).bind (m := 32006) ?_).mono (by omega)
            intro ch2
            refine ((queryBound_qFlush ch2).bind (m := 32005) ?_).mono (by omega)
            rintro ⟨ch1Fl, xof1⟩
            cases sampleChallengeExt5With (xofOnlyOracle xof1) ch1Fl with
            | none => exact queryBound_pure_whir () 32005
            | some p3 =>
              rcases p3 with ⟨ch3, _⟩; dsimp only
              cases sampleChallengeExt5With (xofOnlyOracle xof1) ch3 with
              | none => exact queryBound_pure_whir () 32005
              | some p4 =>
                rcases p4 with ⟨ch4, _⟩; dsimp only
                cases sampleChallengeExt5With (xofOnlyOracle xof1) ch4 with
                | none => exact queryBound_pure_whir () 32005
                | some p5 =>
                  rcases p5 with ⟨ch5, _⟩; dsimp only
                  refine ((queryBound_qReadOod2 cur2 ch5 xof1).bind (m := 32002) ?_).mono (by omega)
                  intro oOod
                  cases oOod with
                  | none => exact queryBound_pure_whir () 32002
                  | some p6 =>
                    rcases p6 with ⟨cur3, ch6⟩; dsimp only
                    refine ((queryBound_qFlush ch6).bind (m := 32000) ?_).mono (by omega)
                    rintro ⟨ch6Fl, xof2⟩
                    cases sampleChallengeExt5With (xofOnlyOracle xof2) ch6Fl with
                    | none => exact queryBound_pure_whir () 32000
                    | some p7 =>
                      rcases p7 with ⟨ch7, _⟩
                      exact queryBound_qWhirCoreGen hctx cur3 ch7 (ctx.p.numCols + 5)

structure TermWeightKeysInDbGen (R : ℕ) (D : WhirQromX → Option WhirQromY) (pAct : WhirParams)
    (em : ExtraMaskOpening) (betaMask : GoldilocksExt5)
    (curIn : TwoCursor) (chIn : V7Challenger) (evalPoint : Array GoldilocksExt5)
    (claimIn : GoldilocksExt5) (baseOods : Array (GoldilocksExt5 × GoldilocksExt5))
    (combRand : GoldilocksExt5) (allFolds : Array GoldilocksExt5) (glued : Array GluedClaim)
    (residual : Array GoldilocksExt5)
    (td : WhirTermWeightData (whirOracleOfDbFor R D) pAct em betaMask curIn chIn evalPoint claimIn
      baseOods combRand allFolds glued residual) : Type where
  cursSc : Fin (pAct.logFinalPolyLen + 1) → TwoCursor
  chsSc : Fin (pAct.logFinalPolyLen + 1) → V7Challenger
  sigmasSc : Fin (pAct.logFinalPolyLen + 1) → GoldilocksExt5
  c0s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  c2s : Fin pAct.logFinalPolyLen → GoldilocksExt5
  hTailSz : td.tail.size = pAct.logFinalPolyLen
  hSc0 : cursSc 0 = curIn ∧ chsSc 0 = chIn ∧ chsSc (Fin.last pAct.logFinalPolyLen) = td.tFin ∧
    sigmasSc 0 = claimIn ∧ sigmasSc (Fin.last pAct.logFinalPolyLen) = td.claimFin
  hScStep : ∀ j : Fin pAct.logFinalPolyLen, ∃ cMid,
    (cursSc j.castSucc).readFrontExt5 = some (cMid, c0s j) ∧
    cMid.readFrontExt5 = some (cursSc j.succ, c2s j) ∧
    sampleChallengeExt5With (whirOracleOfDbFor R D)
      (observeTaggedWith (whirOracleOfDbFor R D) (chsSc j.castSucc) .whirSumcheck
        (encodeSumcheckRound (c0s j) (c2s j))) = some (chsSc j.succ, td.tail[j.val]!) ∧
    sigmasSc j.succ = sumcheckEvalDeg2 (c0s j)
      (sumcheckRecoverC1 (sigmasSc j.castSucc) (c0s j) (c2s j)) (c2s j) td.tail[j.val]!
  hScDb : AllScStepsInDb D (6 * R + 1).toUInt64 pAct.logFinalPolyLen c0s c2s chsSc

structure WhirCoreWeightKeysInDbGen (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (D : WhirQromX → Option WhirQromY) (curInit : TwoCursor) (chInit : V7Challenger)
    (evalPoint : Array GoldilocksExt5) (claimInit : GoldilocksExt5) (root0 : Digest64)
    (batchGamma : GoldilocksExt5) (betaMask : GoldilocksExt5)
    (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
    (zookRho : GoldilocksExt5) where
  curMid : TwoCursor
  chMid : V7Challenger
  claimMid : GoldilocksExt5
  rootMid : Digest64
  foldsMid : Array GoldilocksExt5
  gluedMid : Array GluedClaim
  inter : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct batchGamma (some zookRho)
    (fun k => (ctx.rcAt k).numQueries) 0 (ctx.pAct.numRounds - 1)
    curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid
  rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct (ctx.pAct.numRounds - 1)
    curMid chMid claimMid rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries
  td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask rdFin.c5 rdFin.t5
    evalPoint rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual
  kInter : InterChainKeysInDbGen ctx.numRounds D ctx.pAct batchGamma (some zookRho)
    (fun k => (ctx.rcAt k).numQueries) inter
  kFin : FinalRoundKeysInDbGen ctx.numRounds (ctx.pAct.numRounds - 1) D ctx.pAct curMid chMid
    claimMid rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries rdFin
  kTerm : TermWeightKeysInDbGen ctx.numRounds D ctx.pAct em betaMask rdFin.c5 rdFin.t5 evalPoint
    rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual td

private theorem transport_weight_core_fields {H : WhirHashOracle} {p₁ p₂ : WhirParams}
    (hp : p₁ = p₂) {em : ExtraMaskOpening} {betaMask : GoldilocksExt5}
    {curInit curMid : TwoCursor} {chInit chMid : V7Challenger}
    {evalPoint : Array GoldilocksExt5} {claimInit claimMid : GoldilocksExt5}
    {root0 rootMid : Digest64} {batchGamma zookRho combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {foldsMid : Array GoldilocksExt5} {gluedMid : Array GluedClaim} {qAt : ℕ → ℕ}
    (inter : WhirInterChain H p₁ batchGamma (some zookRho) qAt 0 (p₁.numRounds - 1)
      curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid)
    (rdFin : WhirFinalRoundData H p₁ (p₁.numRounds - 1) curMid chMid claimMid rootMid
      (qAt (p₁.numRounds - 1)))
    (td : WhirTermWeightData H p₁ em betaMask rdFin.c5 rdFin.t5 evalPoint rdFin.claimOut
      baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual) :
    Nonempty (WhirInterChain H p₂ batchGamma (some zookRho) qAt 0 (p₂.numRounds - 1)
        curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid ×'
      Σ' (rdFin' : WhirFinalRoundData H p₂ (p₂.numRounds - 1) curMid chMid claimMid rootMid
        (qAt (p₂.numRounds - 1))),
        WhirTermWeightData H p₂ em betaMask rdFin'.c5 rdFin'.t5 evalPoint rdFin'.claimOut
          baseOods combRand (foldsMid ++ rdFin'.roundAlphas) gluedMid rdFin'.residual) := by
  subst hp; exact ⟨⟨inter, rdFin, td⟩⟩

private theorem qWhirCoreGen_allInDb_weight {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {em : ExtraMaskOpening} {curInit curMid : TwoCursor} {chInit chMid : V7Challenger}
    {stInit : Digest64} {evalPoint : Array GoldilocksExt5} {claimInit claimMid : GoldilocksExt5}
    {root0 rootMid : Digest64} {batchGamma betaMask combRand zookRho : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    {foldsMid : Array GoldilocksExt5} {gluedMid : Array GluedClaim}
    (hmInit : ChMeta chInit 2 stInit ByteArray.empty)
    (inter : WhirInterChain (whirOracleOfDbFor ctx.numRounds D) ctx.pAct batchGamma (some zookRho)
      (fun k => (ctx.rcAt k).numQueries) 0 (ctx.pAct.numRounds - 1)
      curInit chInit claimInit root0 #[] #[] curMid chMid claimMid rootMid foldsMid gluedMid)
    (rdFin : WhirFinalRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct (ctx.pAct.numRounds - 1)
      curMid chMid claimMid rootMid (ctx.rcAt (ctx.pAct.numRounds - 1)).numQueries)
    (td : WhirTermWeightData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct em betaMask rdFin.c5 rdFin.t5
      evalPoint rdFin.claimOut baseOods combRand (foldsMid ++ rdFin.roundAlphas) gluedMid rdFin.residual)
    (hAll : AllQueriesInDb H D (qWhirCoreGen ctx curInit chInit (ctx.p.numCols + 5))) :
    Nonempty (WhirCoreWeightKeysInDbGen ctx em D curInit chInit evalPoint claimInit root0
      batchGamma betaMask baseOods combRand zookRho) := by
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.pAct.numRounds = ctx.numRounds := WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  have hsaltLe := shapeValid_zkSaltBytes_le_gen hctx
  have hr0Eq : whirRound0Cols ctx.pAct.numCols (some zookRho) =
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5) := by
    unfold whirRound0Cols; rw [hpActEq, hmode]; rfl
  delta qWhirCoreGen at hAll
  obtain ⟨hInterAll, hC1⟩ := allQueriesInDb_bind.mp hAll
  have hm0 : ChMeta chInit (6 * 0 + 2).toUInt64 stInit ByteArray.empty := hmInit
  have hInterAll' : AllQueriesInDb H D (qInterRoundsFor ctx.pAct 0 (ctx.pAct.numRounds - 1) curInit chInit
      (match ctx.p.mode with | .transparent => ctx.p.numCols | .zk => ctx.p.numCols + 5)) := by
    rw [hpR, hmode]; exact hInterAll
  obtain ⟨hInterRun, hmMid, ⟨kInter⟩⟩ := qInterRoundsFor_allInDb_for hNoCol hctx hr0Eq hsaltLe
    inter (by rw [hpR]; omega) hm0 hInterAll'
  have hInterRun' : (qInterRoundsFor ctx.pAct 0 (ctx.numRounds - 1) curInit chInit
      (ctx.p.numCols + 5)).run H = some (curMid, chMid) := by
    have h1 : (qInterRoundsFor ctx.pAct 0 (ctx.pAct.numRounds - 1) curInit chInit
        (ctx.p.numCols + 5)).run H = some (curMid, chMid) := by rw [hmode] at hInterRun; exact hInterRun
    exact (congrArg (fun n => (qInterRoundsFor ctx.pAct 0 (n - 1) curInit chInit
      (ctx.p.numCols + 5)).run H) hpR).symm.trans h1
  rw [hInterRun'] at hC1; dsimp only at hC1
  obtain ⟨hFinAll, hC2⟩ := allQueriesInDb_bind.mp hC1
  have hrFinEq : ctx.pAct.numRounds - 1 = ctx.numRounds - 1 := by rw [hpR]
  have hmMid' : ChMeta chMid (6 * (ctx.pAct.numRounds - 1) + 2).toUInt64 chMid.state ByteArray.empty := by
    simpa using hmMid
  have hFinAll' : AllQueriesInDb H D (qFinalRoundFor ctx.pAct (ctx.pAct.numRounds - 1) curMid chMid) := by
    rw [hrFinEq]; exact hFinAll
  obtain ⟨hFinRun, ⟨kFin⟩⟩ := qFinalRoundFor_allInDb_for hNoCol hctx hrFinEq hmMid' hsaltLe rdFin hFinAll'
  have hFinRun' : (qFinalRoundFor ctx.pAct (ctx.numRounds - 1) curMid chMid).run H =
      some (rdFin.c5, rdFin.t5) :=
    (congrArg (fun n => (qFinalRoundFor ctx.pAct n curMid chMid).run H) hrFinEq).symm.trans hFinRun
  rw [hFinRun'] at hC2; dsimp only at hC2
  obtain ⟨hTermAll, _⟩ := allQueriesInDb_bind.mp hC2
  obtain ⟨hTailSz, cursT, chsT, sigsT, c0T, c2T, hc0, hcL, hch0, hchL, hsig0, hsigL, hstT⟩ :=
    runSumcheckRoundsWith_extract td.hsc
  have hstT' : ∀ j : Fin ctx.pAct.logFinalPolyLen, ∃ cMid,
      (cursT j.castSucc).readFrontExt5 = some (cMid, c0T j) ∧
      cMid.readFrontExt5 = some (cursT j.succ, c2T j) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D)
        (observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) (chsT j.castSucc) .whirSumcheck
          (encodeSumcheckRound (c0T j) (c2T j))) = some (chsT j.succ, td.tail[j.val]!) ∧
      sigsT j.succ = sumcheckEvalDeg2 (c0T j)
        (sumcheckRecoverC1 (sigsT j.castSucc) (c0T j) (c2T j)) (c2T j) td.tail[j.val]! := by
    intro j
    obtain ⟨cMid, a, b, c, d⟩ := hstT j
    have haE : td.tail[j.val]'(by omega) = td.tail[j.val]! :=
      (getElem!_pos td.tail j.val (by omega)).symm
    rw [haE] at c d; exact ⟨cMid, a, b, c, d⟩
  have hrTerm : ∀ j : Fin ctx.fln,
      isWhirAbsSqzRoundFor ctx.numRounds ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64) = true := by
    intro j
    have hj : j.val < 9 := lt_of_lt_of_le j.isLt hctx.flnLe9
    have hR6 := hctx.numRoundsLe6
    have htn : ((6 * ctx.numRounds + 1).toUInt64 + (j.val + 1).toUInt64).toNat =
        6 * ctx.numRounds + 2 + j.val := by
      simp [Nat.toUInt64, UInt64.toNat_add]; omega
    unfold isWhirAbsSqzRoundFor
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, htn]
    right; omega
  obtain ⟨_, _, hScDbT⟩ := qRunSumcheckRounds_allInDb_for (R := ctx.numRounds) hNoCol ctx.fln
    (6 * ctx.numRounds + 1).toUInt64 (kFin.yPowAbs 0) rdFin.c5 td.cFin
    rdFin.t5 td.tFin chsT cursT c0T c2T (fun j => td.tail[j.val]!)
    kFin.hMetaOut hc0 hcL hch0 hchL hrTerm
    (fun j => by obtain ⟨c, a, b, d, _⟩ := hstT' j; exact ⟨c, a, b, d⟩) hTermAll
  exact ⟨{
    curMid := curMid, chMid := chMid, claimMid := claimMid, rootMid := rootMid,
    foldsMid := foldsMid, gluedMid := gluedMid,
    inter := inter, rdFin := rdFin, td := td,
    kInter := kInter, kFin := kFin,
    kTerm := {
      cursSc := cursT, chsSc := chsT, sigmasSc := sigsT, c0s := c0T, c2s := c2T,
      hTailSz := hTailSz, hSc0 := ⟨hc0, hch0, hchL, hsig0, hsigL⟩,
      hScStep := hstT', hScDb := hScDbT } }⟩

private theorem qSetupZkWithWeightGen_allInDb {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {cur1 cur2 cur3 : TwoCursor} {ch0 ch3 ch4 ch5 ch6 ch7 : V7Challenger} {root0 : Digest64}
    {maskTarget zookRho batchGamma betaMask combRand : GoldilocksExt5}
    {baseOods : Array (GoldilocksExt5 × GoldilocksExt5)}
    (hm0 : ChMeta ch0 0 ch0.state ByteArray.empty)
    (hrdots : em.rDots.size = ctx.p.numCols)
    (hmsbSz : em.msbWeights.size ≤ 2 ^ ctx.p.logNumRows)
    (hmask : cur1.readFrontExt5 = some (cur2, maskTarget))
    (hrho :
      let ch1 := ch0.observeDigest64 root0
      let chMt := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let chEm0 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chMt .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
      let chEm1 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm0 .whirSumcheck
        (encodeExt5Arr em.rDots)
      let chEm2 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) chEm2 = some (ch3, zookRho))
    (hgamma : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma))
    (hbeta : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch4 = some (ch5, betaMask))
    (hoods : readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch5 ctx.p.zkExtParams.oodSamples =
      some (cur3, ch6, baseOods))
    (hcomb : sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch6 = some (ch7, combRand))
    (hAll : AllQueriesInDb H D (qSetupZkWithWeightGen ctx em cur1 ch0 root0)) :
    ∃ (yMask yMsb yRDots yMaskEval y1 yO0 yO1 y2 : WhirQromY),
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (ext5HashKey .whirSumcheck em.msbCoord) = some yMsb ∧
      D (resHashKey em.rDots (by have := hctx.numCols20; omega)) = some yRDots ∧
      D (ext5HashKey .whirSumcheck em.maskEval) = some yMaskEval ∧
      D (absorb5Key 1 ch0.state root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch7 2 (y2 0) ByteArray.empty ∧
      AllQueriesInDb H D (qWhirCoreGen ctx cur3 ch7 (ctx.p.numCols + 5)) := by
  set R := ctx.numRounds
  delta qSetupZkWithWeightGen at hAll
  rw [hmask] at hAll; dsimp only at hAll
  have hemF : (em.rDots.size != ctx.p.numCols ||
      decide (em.msbWeights.size > 2 ^ ctx.p.logNumRows)) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨hrdots, hmsbSz⟩
  rw [hemF, ite_eq_right Bool.false_ne_true] at hAll
  have hmObsR : ChMeta (ch0.observeDigest64 root0) 0 ch0.state (digest64Bytes root0) :=
    observeDigest64_meta_empty hm0 root0
  obtain ⟨hMaskAll, hC1⟩ := allQueriesInDb_bind.mp hAll
  obtain ⟨yMask, hDMask, hRunMask, hHMask⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMaskAll
  rw [hRunMask] at hC1
  set chMt := observeTaggedWith (whirOracleOfDbFor R D) (ch0.observeDigest64 root0) .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
  have hmMt : ChMeta chMt 0 ch0.state (digest64Bytes root0 ++ digest64Bytes (yMask 0)) := by
    dsimp only [chMt]; unfold observeTaggedWith; rw [hHMask]
    exact observeDigest64_meta_append hmObsR (yMask 0)
  obtain ⟨hMsbAll, hC2⟩ := allQueriesInDb_bind.mp hC1
  obtain ⟨yMsb, hDMsb, hRunMsb, hHMsb⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMsbAll
  rw [hRunMsb] at hC2
  set chEm0 := observeTaggedWith (whirOracleOfDbFor R D) chMt .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
  have hmEm0 : ChMeta chEm0 0 ch0.state
      ((digest64Bytes root0 ++ digest64Bytes (yMask 0)) ++ digest64Bytes (yMsb 0)) := by
    dsimp only [chEm0]; unfold observeTaggedWith; rw [hHMsb]
    exact observeDigest64_meta_append hmMt (yMsb 0)
  obtain ⟨hRDAll, hC3⟩ := allQueriesInDb_bind.mp hC2
  have hrdLe : em.rDots.size ≤ 512 := by have := hctx.numCols20; omega
  obtain ⟨yRDots, hDRDots, hRunRDots, hHRDots⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (resArrBytes_size_le hrdLe) hRDAll
  rw [hRunRDots] at hC3
  set chEm1 := observeTaggedWith (whirOracleOfDbFor R D) chEm0 .whirSumcheck (encodeExt5Arr em.rDots)
  have hmEm1 : ChMeta chEm1 0 ch0.state
      (((digest64Bytes root0 ++ digest64Bytes (yMask 0)) ++ digest64Bytes (yMsb 0)) ++
        digest64Bytes (yRDots 0)) := by
    dsimp only [chEm1]; unfold observeTaggedWith; rw [hHRDots]
    exact observeDigest64_meta_append hmEm0 (yRDots 0)
  obtain ⟨hMEAll, hC4⟩ := allQueriesInDb_bind.mp hC3
  obtain ⟨yMaskEval, hDMaskEval, hRunME, hHME⟩ :=
    qObserveTagged_allInDb_ex_for (R := R) (by decide) (ext5Bytes_size_le _) hMEAll
  rw [hRunME] at hC4
  set chEm2 := observeTaggedWith (whirOracleOfDbFor R D) chEm1 .whirSumcheck
    (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
  have hmEm2 : ChMeta chEm2 0 ch0.state
      (digest64FiveBytes root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) := by
    dsimp only [chEm2]; unfold observeTaggedWith; rw [hHME]
    exact observeDigest64_meta_append hmEm1 (yMaskEval 0)
  obtain ⟨hFl1, hC5⟩ := allQueriesInDb_bind.mp hC4
  have h01 : (0 : UInt64) + 1 = 1 := rfl
  obtain ⟨y1, hD1, hRunFl1, hmFl1⟩ := qFlush_allInDb_ex_for (R := R) hmEm2 h01
    (by rw [digest64FiveBytes_size]; decide) (absorbMsg_digest64Five_size_le 1 _ _ _ _ _ _) hFl1
  rw [hRunFl1] at hC5; dsimp only at hC5
  have hXof1 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_one R) hD1
  have hrhoXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) chEm2) = some (ch3, zookRho) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl1 hXof1, ← sampleChallengeExt5With_eq_flush]
    exact hrho
  rw [hrhoXof] at hC5; dsimp only at hC5
  have hmCh3 := sampleChallengeExt5With_meta hmFl1 hrho
  have hflCh3 : chFlushWith (whirOracleOfDbFor R D) ch3 = ch3 := chFlushWith_eq_of_empty hmCh3.2.2.2.2
  have hgammaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch3 =
      some (ch4, batchGamma) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh3 hXof1]; exact hgamma
  rw [hgammaXof] at hC5; dsimp only at hC5
  have hmCh4 := sampleChallengeExt5With_meta (by rwa [hflCh3]) hgamma
  have hflCh4 : chFlushWith (whirOracleOfDbFor R D) ch4 = ch4 := chFlushWith_eq_of_empty hmCh4.2.2.2.2
  have hbetaXof : sampleChallengeExt5With (xofOnlyOracle fun i => y1 i.succ) ch4 =
      some (ch5, betaMask) := by
    rw [← sampleChallengeExt5With_congr_flushed hmCh4 hXof1]; exact hbeta
  rw [hbetaXof] at hC5; dsimp only at hC5
  have hmCh5 := sampleChallengeExt5With_meta (by rwa [hflCh4]) hbeta
  obtain ⟨hOodAll, hC6⟩ := allQueriesInDb_bind.mp hC5
  have hoods2 : readOodSamplesWith (whirOracleOfDbFor R D) cur2 ch5 2 = some (cur3, ch6, baseOods) := by
    have hoodZk : ctx.p.zkExtParams.oodSamples = 2 := hctx.ood2
    rw [← hoodZk]; exact hoods
  obtain ⟨yO0, yO1, hDO0, hDO1, hRunOod, hmCh6⟩ := qReadOod2_allInDb_for (R := R) hmCh5 hXof1 hoods2 hOodAll
  rw [hRunOod] at hC6; dsimp only at hC6
  obtain ⟨hFl2, hC7⟩ := allQueriesInDb_bind.mp hC6
  have h11 : (1 : UInt64) + 1 = 2 := rfl
  obtain ⟨y2, hD2, hRunFl2, hmFl2⟩ := qFlush_allInDb_ex_for (R := R) hmCh6 h11
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le 2 _ _ _) hFl2
  rw [hRunFl2] at hC7; dsimp only at hC7
  have hXof2 := xofOnlyOracle_eq_db_abs_for (R := R) hNoCol (isWhirAbsSqzRoundFor_two R) hD2
  have hcombXof : sampleChallengeExt5With (xofOnlyOracle fun i => y2 i.succ)
      (chFlushWith (whirOracleOfDbFor R D) ch6) = some (ch7, combRand) := by
    rw [← sampleChallengeExt5With_congr_flushed hmFl2 hXof2, ← sampleChallengeExt5With_eq_flush]
    exact hcomb
  rw [hcombXof] at hC7; dsimp only at hC7
  exact ⟨yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2,
    hDMask, hDMsb, hDRDots, hDMaskEval, hD1, hDO0, hDO1, hD2,
    sampleChallengeExt5With_meta hmFl2 hcomb, hC7⟩

theorem whirVerCompGenWithWeight_records_all_keys {H : WhirQromX → WhirQromY}
    {D : WhirQromX → Option WhirQromY} (hNoCol : ¬ DbHasCollision whirObs D)
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hmode : ctx.p.mode = .zk)
    {em : ExtraMaskOpening} {proof : ByteArray} {root0 : Digest64} {maskTarget : GoldilocksExt5}
    (hacc : verifyWhirZkWithWeightWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr (some em) proof = some (root0, maskTarget))
    (hAll : AllQueriesInDb H D (whirVerCompGenWithWeight ctx em proof)) :
    ∃ (cur0 cur1 cur2 cur3 : TwoCursor) (ch3 ch4 ch5 ch6 ch7 : V7Challenger) (claim0 : GoldilocksExt5)
      (zookRho batchGamma betaMask : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5)
      (yMask yMsb yRDots yMaskEval y1 yO0 yO1 y2 : WhirQromY)
      (hrdotsLe : em.rDots.size ≤ 512),
      let ch0 := initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr
      let ch1 := ch0.observeDigest64 root0
      let chMt := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) ch1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty maskTarget)
      let chEm0 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chMt .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord)
      let chEm1 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm0 .whirSumcheck
        (encodeExt5Arr em.rDots)
      let chEm2 := observeTaggedWith (whirOracleOfDbFor ctx.numRounds D) chEm1 .whirSumcheck
        (GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
      ctx.p.zkSaltBytes = 64 ∧
      ctx.evalPointArr.size = ctx.p.logNumRows ∧
      ctx.targetsArr.size = ctx.p.numCols ∧
      em.rDots.size = ctx.p.numCols ∧
      em.msbWeights.size ≤ 2 ^ ctx.p.logNumRows ∧
      TwoCursor.init proof = some (.zk, cur0) ∧
      cur0.readFrontDigest64 = some (cur1, root0) ∧
      cur1.readFrontExt5 = some (cur2, maskTarget) ∧
      D (ext5HashKey .whirSumcheck maskTarget) = some yMask ∧
      D (ext5HashKey .whirSumcheck em.msbCoord) = some yMsb ∧
      D (resHashKey em.rDots hrdotsLe) = some yRDots ∧
      D (ext5HashKey .whirSumcheck em.maskEval) = some yMaskEval ∧
      D (absorb5Key 1 ch0.state root0 (yMask 0) (yMsb 0) (yRDots 0) (yMaskEval 0)) = some y1 ∧
      D (ext5HashKey .whirOod (baseOods[0]!).2) = some yO0 ∧
      D (ext5HashKey .whirOod (baseOods[1]!).2) = some yO1 ∧
      D (absorb2Key 2 (y1 0) (yO0 0) (yO1 0)) = some y2 ∧
      ChMeta ch7 2 (y2 0) ByteArray.empty ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) chEm2 = some (ch3, zookRho) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch3 = some (ch4, batchGamma) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch4 = some (ch5, betaMask) ∧
      readOodSamplesWith (whirOracleOfDbFor ctx.numRounds D) cur2 ch5 ctx.p.zkExtParams.oodSamples =
        some (cur3, ch6, baseOods) ∧
      sampleChallengeExt5With (whirOracleOfDbFor ctx.numRounds D) ch6 = some (ch7, combRand) ∧
      GoldilocksExt5.toModel claim0 =
        ((∑ c : Fin ctx.targetsArr.size,
            (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel ctx.targetsArr[c.val]) +
          GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel maskTarget) +
        GoldilocksExt5.toModel betaMask *
          ((∑ c : Fin em.rDots.size,
              (GoldilocksExt5.toModel batchGamma) ^ c.val * GoldilocksExt5.toModel em.rDots[c.val]) +
            GoldilocksExt5.toModel zookRho * GoldilocksExt5.toModel em.maskEval) +
        ∑ i : Fin baseOods.size,
          (GoldilocksExt5.toModel combRand) ^ (1 + i.val) *
            GoldilocksExt5.toModel baseOods[i.val].2 ∧
      Nonempty (WhirCoreWeightKeysInDbGen ctx em D cur3 ch7 (ctx.evalPointArr.push em.msbCoord)
        claim0 root0 batchGamma betaMask baseOods combRand zookRho) := by
  have hpActEq : ctx.pAct = ctx.p.zkExtParams := by unfold WhirQromGenCtx.pAct; rw [hmode]
  have hpR : ctx.p.zkExtParams.numRounds = ctx.numRounds := by
    rw [← hpActEq]; exact WhirQromGenCtx.OK.pAct_numRounds (ctx := ctx)
  obtain ⟨ext⟩ := verifyWhirZkWithWeightWith_fullR_extract
    (qAt := fun k => (ctx.rcAt k).numQueries)
    (by rw [hpR]; exact hctx.numRoundsGe2)
    (fun r hr => by rw [← hpActEq]; exact hctx.qEq r (by rwa [hpR] at hr)) hacc
  delta whirVerCompGenWithWeight at hAll
  rw [ext.hinit] at hAll; simp only at hAll
  rw [show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, ext.hroot0] at hAll; simp only at hAll
  obtain ⟨hInitAll, hCont1⟩ := allQueriesInDb_bind.mp hAll
  rw [qInitChallenger_allInDb_for (R := ctx.numRounds) hInitAll] at hCont1
  have hm0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
      ctx.evalPointArr ctx.targetsArr) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor ctx.numRounds D) ctx.p
        ctx.evalPointArr ctx.targetsArr).state ByteArray.empty := chInitWith_meta _ _
  obtain ⟨yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2,
    hDMask, hDMsb, hDRDots, hDMaskEval, hD1, hDO0, hDO1, hD2, hmCh7, hContCore⟩ :=
    qSetupZkWithWeightGen_allInDb hNoCol hctx hm0 ext.hrdots ext.hmsbSz ext.hmask ext.hrho
      ext.hgamma ext.hbeta ext.hoods ext.hcomb hCont1
  obtain ⟨⟨inter', rdFin', td'⟩⟩ := transport_weight_core_fields hpActEq.symm ext.inter ext.rdFin ext.td
  have hCoreKeys := qWhirCoreGen_allInDb_weight hNoCol hctx hmode hmCh7 inter' rdFin' td' hContCore
  exact ⟨ext.cur0, ext.cur1, ext.cur2, ext.cur3, ext.ch3, ext.ch4, ext.ch5, ext.ch6, ext.ch7,
    ext.claim0, ext.zookRho, ext.batchGamma, ext.betaMask, ext.baseOods, ext.combRand,
    yMask, yMsb, yRDots, yMaskEval, y1, yO0, yO1, y2,
    (by have := ext.hrdots; have := hctx.numCols20; omega),
    ext.hsalt, ext.heval, ext.htarg, ext.hrdots, ext.hmsbSz,
    ext.hinit, ext.hroot0, ext.hmask,
    hDMask, hDMsb, hDRDots, hDMaskEval, hD1, hDO0, hDO1, hD2, hmCh7,
    ext.hrho, ext.hgamma, ext.hbeta, ext.hoods, ext.hcomb, ext.hclaim0, hCoreKeys⟩

/-- Generalized QROM experiment with `Nv`-query reversible classical WHIR-ZK `WithWeight` verifier (`F9 05`). -/
noncomputable def runVerifierInQromGenWithWeight {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ) :
    QState (COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg (fun a => whirVerCompGenWithWeight ctx em (proofOf a))
      whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv) (Q + Nv))

private theorem stdRun_ver_support_spec_gen_weight {W_aux : Type*} [Fintype W_aux]
    (ctx : WhirQromGenCtx) (em : ExtraMaskOpening)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k)) (ψ0 : QState (WhirQromX × (WhirQromY × W_aux)))
    (Q Nv : ℕ) (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY)
    (hne : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp (fun a => whirVerCompGenWithWeight ctx em (proofOf a)) whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) ≠ 0) :
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val
        (whirVerCompGenWithWeight ctx em (proofOf (verSavedAdv s)))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0)) := by
  let comp := fun a => whirVerCompGenWithWeight ctx em (proofOf a)
  have hAdvExt : ∀ j, IsUnitary (liftAdvStep (Nv := Nv) (advU j)) := fun j =>
    isUnitary_liftAdvStep (hAdvU j)
  have hVerU : ∀ j, IsUnitary (verUOfComp comp whirX0 whirY0 Nv j) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  set M : ℝ := (Fintype.card (WhirQromX → WhirQromY) : ℝ)
  have hpt : liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv)) (s, H) =
      verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
        (permOracleV whirOpY)
        (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s /
        ((Real.sqrt M : ℝ) : ℂ) := by
    set c : ℂ := ((Real.sqrt M : ℝ) : ℂ)⁻¹
    have hfn : (fun a' =>
        stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
            (verUOfComp comp whirX0 whirY0 Nv))
          (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) =
        c • runWithOracle H (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
            (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv := by
      funext a'
      rw [stdRun_apply (isUnitary_combinedSteps Q hAdvExt hVerU) (isUnitary_permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) a' H,
        runWithOracle_combinedSteps H Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv) (permOracleV whirOpY)
          (liftAdvInit whirX0 whirY0 Nv ψ0) Nv, div_eq_inv_mul]
      rfl
    change verFinalOfComp whirX0 Nv (fun a' =>
      stdRun (combinedSteps Q (fun j => liftAdvStep (Nv := Nv) (advU j))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv) (a', H)) s = _
    rw [hfn, hVerFin.map_smul, div_eq_inv_mul]; rfl
  have hne' : verFinalOfComp whirX0 Nv (runWithOracle H (verUOfComp comp whirX0 whirY0 Nv)
      (permOracleV whirOpY)
      (runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
        (liftAdvInit whirX0 whirY0 Nv ψ0) Q) Nv) s ≠ 0 := by
    intro hz; apply hne; rw [hpt, hz, zero_div]
  rw [verFinal_runWithOracle_verUOfComp_eq_perm] at hne'
  let π := verFullPerm comp whirOpY whirX0 whirY0 Nv H
  let pre := π.symm s
  have hpre_reg : pre.2.2.2 = verRegInit whirX0 whirY0 Nv := by
    by_contra hnot; apply hne'
    change runWithOracle H (fun j => liftAdvStep (Nv := Nv) (advU j)) (permOracleV whirOpY)
      (liftAdvInit whirX0 whirY0 Nv ψ0) Q pre = 0
    rw [runWithOracle_liftAdvStep whirOpY whirX0 whirY0 Nv H hAdvU ψ0 Q pre]; simp [hnot]
  have hs_eq : s = π (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
    have hpre_eq : pre = (pre.1, (pre.2.1, (pre.2.2.1, verRegInit whirX0 whirY0 Nv))) := by
      rcases pre with ⟨xP, yP, wP, rP⟩; dsimp only at hpre_reg; rw [hpre_reg]
    rw [← hpre_eq]; exact (π.apply_symm_apply s).symm
  have hspec := verFullPerm_spec comp whirOpY whirX0 whirY0 whirOpY_zero Nv H (pre.1, (pre.2.1, pre.2.2.1))
  rw [← hs_eq] at hspec
  rw [hspec.1]
  exact hspec.2

/-- **Generalized Unconditional QROM Reduction Theorem for `verifyWhirZkWithWeightWith` (`F9 05`):**
For ANY `2 ≤ R ≤ 6` ladder certified at `(7/8)/2^259` with `(ctx.rcAt 0).step0WeightOK259`,
ANY `Q`-query quantum adversary, and ANY `Nv ≥ whirVerifierQueryBound` with `Q + Nv ≤ 2^128`:
`measProb Forge (runVerifierInQromGenWithWeight ...) ≤ (62 / 64) * ((Q + Nv) / 2 ^ 128) ^ 2`! -/
theorem runVerifierInQromGenWithWeight_measProb_le {W_aux : Type*} [Fintype W_aux]
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) (hStep0W : (ctx.rcAt 0).step0WeightOK259)
    (em : ExtraMaskOpening)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop)
    [DecidablePred Forge]
    (hRed : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (D : WhirQromX → Option WhirQromY),
      (∃ H : WhirQromX → WhirQromY,
        AllQueriesInDb H D (whirVerCompGenWithWeight ctx em (proofOf (verSavedAdv s)))) →
      Forge (s, D) → WhirDbBadGenWithWeight ctx em D) :
    measProb Forge (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      (62 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
  classical
  let comp := fun a => whirVerCompGenWithWeight ctx em (proofOf a)
  have hAdvExt : ∀ k, IsUnitary (liftAdvStep (Nv := Nv) (advU k)) :=
    fun k => isUnitary_liftAdvStep (hAdvU k)
  have hVerU : ∀ k, IsUnitary (verUOfComp comp whirX0 whirY0 Nv k) :=
    isUnitary_verUOfComp comp whirX0 whirY0 Nv
  have hVerFin : IsUnitary (verFinalOfComp (Y := WhirQromY) (W_aux := W_aux) whirX0 Nv) :=
    isUnitary_verFinalOfComp whirX0 Nv
  have hψ0Ext : IsUnitState (liftAdvInit whirX0 whirY0 Nv ψ0) :=
    isUnitState_liftAdvInit whirX0 whirY0 Nv hψ0
  set coAlg := verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ0 Q Nv
  set ψ_co := runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv
  set φ_std : QState (StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY) :=
    liftAdvStd (verFinalOfComp whirX0 Nv)
      (stdRun (combinedSteps Q (fun k => liftAdvStep (Nv := Nv) (advU k))
          (verUOfComp comp whirX0 whirY0 Nv))
        (permOracleV whirOpY) (liftAdvInit whirX0 whirY0 Nv ψ0) (Q + Nv))
  have hdecomp : decompAll ψ_co = embedStd φ_std := by
    dsimp only [ψ_co, runVerifierInQromGenWithWeight, φ_std, coAlg, verCOAlg]
    rw [decompAll_liftAdv hVerFin,
      decompAll_runAlg_eq_embedStd (isUnitary_permOracleV whirOpY) _ (fun _ => rfl)
        (liftAdvInit whirX0 whirY0 Nv ψ0) rfl (Q + Nv),
      liftAdv_embedStd hVerFin]
    rfl
  have hφ_unit : IsUnitState φ_std :=
    (isUnitary_liftAdvStd hVerFin).preserve_unit
      (isUnitState_stdRun (isUnitary_combinedSteps Q hAdvExt hVerU)
        (isUnitary_permOracleV whirOpY) hψ0Ext (Q + Nv))
  let ErrRec : COState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY → Prop :=
    fun st => True ∧ ∃ (k : Fin Nv) (p : WhirQromX × WhirQromY),
      verTranscript st.1 k = some p ∧ st.2 p.1 ≠ some p.2
  have hCons : ∀ (s : VerState WhirQromX WhirQromY W_aux Nv) (H : WhirQromX → WhirQromY),
      φ_std (s, H) ≠ 0 → ∀ (k : Fin Nv) (p : WhirQromX × WhirQromY),
        verTranscript s k = some p → H p.1 = p.2 := by
    intro s H hne k p hp
    have hsp := (stdRun_ver_support_spec_gen_weight ctx em proofOf hAdvU ψ0 Q Nv s H hne).2 k
    unfold verTranscript at hp
    cases htk : verTrX s k with
    | none => simp [htk] at hp
    | some x =>
      simp only [htk, Option.map_some, Option.some.injEq] at hp
      subst hp; rw [htk, Option.getD_some] at hsp; exact hsp.symm
  have hSupp : ∀ s D, ψ_co (s, D) ≠ 0 → ∃ H : WhirQromX → WhirQromY, φ_std (s, H) ≠ 0 := by
    intro s D hne
    by_contra hall; push Not at hall
    have hzeroEmb : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) (embedStd φ_std) = 0 := by
      rw [measProb_embedStd _ (fun st => st.1 = s) (fun st => st.1 = s) (fun _ _ => Iff.rfl)]
      rw [measProb, sqNorm]
      refine Finset.sum_eq_zero fun ⟨a, H⟩ _ => ?_
      by_cases ha : a = s
      · subst ha; simp [proj, hall H]
      · simp [proj, ha]
    have hzeroCo : measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co = 0 := by
      rw [← measProb_adv_decompAll (P := fun a => a = s) ψ_co, hdecomp, hzeroEmb]
    have hle : ‖ψ_co (s, D)‖ ^ 2 ≤ measProb (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co := by
      rw [measProb, sqNorm]
      have hterm : ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co (s, D)‖ ^ 2 =
          ‖ψ_co (s, D)‖ ^ 2 := by simp [proj]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun st _ => sq_nonneg ‖proj (fun st : COState _ WhirQromX WhirQromY => st.1 = s) ψ_co st‖)
        (Finset.mem_univ (s, D))
    rw [hzeroCo] at hle
    have hnorm0 : ‖ψ_co (s, D)‖ = 0 := by nlinarith [norm_nonneg (ψ_co (s, D))]
    exact hne (norm_eq_zero.mp hnorm0)
  have hUnion : measProb Forge ψ_co ≤
      measProb (fun st => WhirDbBadGenWithWeight ctx em st.2) ψ_co + measProb ErrRec ψ_co := by
    simp only [measProb, sqNorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨s, D⟩ _ => ?_
    by_cases hF : Forge (s, D)
    · by_cases hz : ψ_co (s, D) = 0
      · simp [proj, hz]
      · by_cases hE : ErrRec (s, D)
        · simp only [proj, hF, hE, ↓reduceIte]
          linarith [sq_nonneg ‖if WhirDbBadGenWithWeight ctx em D then ψ_co (s, D) else 0‖]
        · obtain ⟨H, hHne⟩ := hSupp s D hz
          obtain ⟨hTrX, hTrY⟩ := stdRun_ver_support_spec_gen_weight ctx em proofOf hAdvU ψ0 Q Nv s H hHne
          have hAllIn : AllQueriesInDb H D (whirVerCompGenWithWeight ctx em (proofOf (verSavedAdv s))) := by
            refine allQueriesInDb_of_verTrace ((queryBound_whirVerCompGenWithWeight hctx em _).mono hNv)
              (H := H) (D := D) (ans := trYFun whirY0 (verTrY s)) fun k hk x hq => ?_
            let kf : Fin Nv := ⟨k, hk⟩
            have htx : verTrX s kf = some x := (hTrX kf).trans hq
            have hty : verTrY s kf = H x := by
              have h1 := hTrY kf; rw [htx, Option.getD_some] at h1; exact h1
            have hDx : D x = some (H x) := by
              by_contra hneD
              exact hE ⟨trivial, kf, (x, verTrY s kf), by simp [verTranscript, htx], by rwa [hty]⟩
            exact ⟨by simp [trYFun, hk, kf, hty], hDx⟩
          have hBad : WhirDbBadGenWithWeight ctx em D := hRed s D ⟨H, hAllIn⟩ hF
          simp only [proj, hF, hBad, ↓reduceIte]
          linarith [sq_nonneg ‖if ErrRec (s, D) then ψ_co (s, D) else 0‖]
    · simp only [proj, hF, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDbBound : measProb (fun st => WhirDbBadGenWithWeight ctx em st.2) ψ_co ≤
      (61 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    dsimp only [ψ_co, runVerifierInQromGenWithWeight]
    rw [measProb_db_liftAdv hVerFin (WhirDbBadGenWithWeight ctx em)]
    exact whir_qrom_gen_weight_db_bound_128_arith hctx hStep0W (isUnitary_permOracleV whirOpY)
      coAlg (fun _ => rfl) hN
  have hRecBound : measProb ErrRec ψ_co ≤
      (1 / 64 : ℝ) * (((Q + Nv : ℕ) : ℝ) / (2 : ℝ) ^ 128) ^ 2 := by
    have h1 := zhandry_recording_error_bound hdecomp verTranscript hCons (fun _ => True)
    have hTrue : measProb (fun _ : StdState (VerState WhirQromX WhirQromY W_aux Nv) WhirQromX WhirQromY => True)
        φ_std = 1 := by
      rw [measProb, sqNorm]
      have : ∀ st, ‖proj (fun _ => True) φ_std st‖ ^ 2 = ‖φ_std st‖ ^ 2 := fun _ => by simp [proj]
      simp_rw [this]; exact hφ_unit
    rw [hTrue, mul_one] at h1
    have hNv1 : 1 ≤ Nv := le_trans (by unfold whirVerifierQueryBound; decide) hNv
    exact h1.trans (whir_recording_error_le hNv1)
  have hSum := add_le_add hDbBound hRecBound
  linarith [hUnion, hSum]


section GenStageSteps
open Polynomial Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA

/-- Polymorphic intermediate round step parameterized by `entryAt`, shared cleanly between
`whirInterRoundGen_step` (standard) and `whirInterRoundGenWithWeight_step` (`F9 05`). -/
private theorem whirInterRoundGen_step_poly
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoCol : ¬ DbHasCollision whirObs D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkNext : k + 1 < ctx.numRounds)
    (entryAt : (WhirQromX → Option WhirQromY) → Digest64 → Option (RoundEntryState (ctx.mAt (k + 1) + 3)))
    (hNoSc1 : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 1) stP d) = some y →
      ¬ whirInterSc1BadAtGen ctx k entryAt D stP (digest64Bytes d) y)
    (hNoSc2 : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 2) stP d) = some y →
      ¬ whirInterSc2BadAtGen ctx k entryAt (6 * k + 2).toUInt64 D stP (digest64Bytes d) y)
    (hNoSc3 : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 3) stP d) = some y →
      ¬ whirInterSc3BadAtGen ctx k entryAt (6 * k + 2).toUInt64 D stP (digest64Bytes d) y)
    (hNoOod : ∀ stP d y, D (absorb1Key ((6 * k + 2).toUInt64 + 4) stP d) = some y →
      ¬ whirInterOodBadAtGen ctx (k + 1) D (digest64Bytes d) y)
    (hNoPow : ∀ nonce stP y, D (powKey nonce stP) = some y →
      (∃ info, dbAbsorbInfo D stP = some info ∧ info.1 = (6 * k + 2).toUInt64 + 5) →
      ¬ whirInterPowBadAtGen ctx k (k + 1) entryAt (6 * k + 2).toUInt64 D stP y)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt k)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInCDb : entryAt D stIn =
      some (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn))
    (hmIn : ChMeta chIn (6 * k + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct k curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct k (6 * k + 2).toUInt64 curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState (ctx.mAt (k + 1))) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbInterNextEntryGen ctx k entryAt (6 * k + 2).toUInt64 D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn).wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable (ctx.mAt (k + 1)) PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt k) PIn)) := by
  subst heInRoot
  have hkLt : k < ctx.numRounds := by omega
  have hR6 := hctx.numRoundsLe6
  let H := whirOracleOfDbFor ctx.numRounds D
  let rBase : UInt64 := (6 * k + 2).toUInt64
  let mOut := ctx.mAt (k + 1)
  let eInC : RoundEntryState (mOut + 3) := castRoundEntry (WhirQromGenCtx.OK.mAt_step hkLt) eIn
  have hk3Act : ctx.pAct.foldingFactor = 3 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.foldK3
  have hood2Act : ctx.pAct.oodSamples = 2 := by
    unfold WhirQromGenCtx.pAct; cases ctx.p.mode <;> exact hctx.ood2
  have hsaltLe := shapeValid_zkSaltBytes_le_qrom_gen hctx
  have h23 : (2 : ℕ) ^ 3 = 8 := rfl
  -- Round-number arithmetic helpers
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrOod : (rBase + 4).toNat = 6 * k + 6 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrFl5 : (rBase + 5).toNat = 6 * k + 7 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrPow : (rBase + 6).toNat = 6 * k + 8 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrAbs1 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 1) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc1]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrAbs2 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 2) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc2]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrAbs3 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 3) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrSc3]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrAbs4 : isWhirAbsSqzRoundFor ctx.numRounds (rBase + 4) = true := by
    unfold isWhirAbsSqzRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrOod]
    left; left; right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hrPow6 : isWhirPowRoundFor ctx.numRounds (rBase + 6) = true := by
    unfold isWhirPowRoundFor; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrPow]
    right; exact ⟨⟨by omega, by omega⟩, by omega⟩
  -- === 3 sumcheck steps ===
  obtain ⟨_, hchSc0, hchScL, hsig0, hsigL⟩ := kd.hSc0
  obtain ⟨_, _, _, hsc0_s, hsc0_e⟩ := kd.hScStep 0
  obtain ⟨_, _, _, hsc1_s, hsc1_e⟩ := kd.hScStep 1
  obtain ⟨_, _, _, hsc2_s, hsc2_e⟩ := kd.hScStep 2
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 0) .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0))) =
    some (kd.chsSc 1, rd.roundAlphas[0]!) at hsc0_s
  change kd.sigmasSc 1 = sumcheckEvalDeg2 (kd.c0s 0)
    (sumcheckRecoverC1 (kd.sigmasSc 0) (kd.c0s 0) (kd.c2s 0)) (kd.c2s 0) rd.roundAlphas[0]! at hsc0_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 1) .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1))) =
    some (kd.chsSc 2, rd.roundAlphas[1]!) at hsc1_s
  change kd.sigmasSc 2 = sumcheckEvalDeg2 (kd.c0s 1)
    (sumcheckRecoverC1 (kd.sigmasSc 1) (kd.c0s 1) (kd.c2s 1)) (kd.c2s 1) rd.roundAlphas[1]! at hsc1_e
  change sampleChallengeExt5With H
    (observeTaggedWith H (kd.chsSc 2) .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2))) =
    some (kd.chsSc (Fin.last 3), rd.roundAlphas[2]!) at hsc2_s
  change kd.sigmasSc (Fin.last 3) = sumcheckEvalDeg2 (kd.c0s 2)
    (sumcheckRecoverC1 (kd.sigmasSc 2) (kd.c0s 2) (kd.c2s 2)) (kd.c2s 2) rd.roundAlphas[2]! at hsc2_e
  rw [hchSc0] at hsc0_s; rw [hsig0] at hsc0_e
  have heInCRoot : eInC.root = eIn.root := castRoundEntry_root _ eIn
  have heInCCl : eInC.claim = GoldilocksExt5.toModel claimIn := (castRoundEntry_claim _ eIn).trans hclIn
  let w₀ := dbExtractRoundWord D ctx.pAct k eInC.root
  let L₀ := dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eInC.root
  -- Step 1 (`rBase + 1`)
  obtain ⟨yS0, yA1, hDS0, hDA1, hm1⟩ := kd.hScDb 0
  have hr1E : rBase + (0 + 1 : ℕ).toUInt64 = rBase + 1 := rfl
  change D (absorb1Key (rBase + (0 + 1 : ℕ).toUInt64) (kd.chsSc 0).state (yS0 0)) = some yA1 at hDA1
  change ChMeta (kd.chsSc 1) (rBase + (0 + 1 : ℕ).toUInt64) (yA1 0) ByteArray.empty at hm1
  rw [hr1E, hchSc0, hmIn.2.2.2.1] at hDA1; rw [hr1E] at hm1
  have hdS0 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0)) = yS0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS0
  have hPreS0 := dbPreimageSc_of_noCol hNoCol hDS0
  have hm_sc0 : ChMeta (observeTaggedWith H chIn .whirSumcheck (encodeSumcheckRound (kd.c0s 0) (kd.c2s 0)))
      rBase stIn (digest64Bytes (yS0 0)) := by
    unfold observeTaggedWith; rw [hdS0]; exact observeDigest64_meta_empty hmIn (yS0 0)
  obtain ⟨_, hal1⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc0
    (by rw [digest64Bytes_size]; decide) hrAbs1 (absorbMsg_digest64_size_le (rBase + 1) _ _) hDA1
  have hNoHit1 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA1 i.succ) fun α0M =>
      lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))) α0M ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eInC.wt
        eInC.claim (GoldilocksExt5.toModel (kd.c0s 0)) (GoldilocksExt5.toModel (kd.c2s 0)) α0M :=
    fun hh => hNoSc1 stIn (yS0 0) yA1 hDA1
      ⟨yS0 0, eInC, kd.c0s 0, kd.c2s 0, decodeDigest64_digest64Bytes _, heInCDb, hPreS0, hh⟩
  obtain ⟨p1, x1, hsc1, hNoBad1'⟩ := xofHit1_not_elim hNoHit1
  have hα0Eq := (sampleChallengeExt5With_eq_of_aligned_some hal1 hsc1 hsc0_s).1
  have hNoBad1 : ¬ (lineFoldMcaBad (cosetDom1 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 2) (((ctx.rcAt k).cert.thrLo + 1) / 2)
        (evenWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[0]!) ∨
      scStepBad (m := mOut + 2) L₀ (fun P => polyTable (mOut + 3) P) eInC.wt
        eInC.claim (GoldilocksExt5.toModel (kd.c0s 0)) (GoldilocksExt5.toModel (kd.c2s 0))
        (GoldilocksExt5.toModel rd.roundAlphas[0]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 1 - 1) / 2 ^ 1 = ((ctx.rcAt k).cert.thrLo + 1) / 2 := by omega
    rw [← this, hα0Eq]; exact hNoBad1'
  let s1 : InterSc1State mOut := ⟨eInC, kd.c0s 0, kd.c2s 0, rd.roundAlphas[0]!⟩
  have hs1Db : dbInterSc1 entryAt rBase D (yA1 0) = some s1 :=
    dbInterSc1_eq (dbAbsorbInfo_of_noCol hNoCol hDA1) heInCDb hPreS0 (hα0Eq ▸ hsc1)
  have hs1Cl : s1.claim1 = GoldilocksExt5.toModel (kd.sigmasSc 1) := by
    unfold InterSc1State.claim1; dsimp only [s1]; rw [heInCCl, hsc0_e, sumcheckEvalDeg2_refines]
  -- Step 2 (`rBase + 2`)
  obtain ⟨yS1, yA2, hDS1, hDA2, hm2⟩ := kd.hScDb 1
  have hr2E : rBase + (1 + 1 : ℕ).toUInt64 = rBase + 2 := rfl
  have hr12 : (rBase + 1) + 1 = rBase + 2 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (1 + 1 : ℕ).toUInt64) (kd.chsSc 1).state (yS1 0)) = some yA2 at hDA2
  change ChMeta (kd.chsSc 2) (rBase + (1 + 1 : ℕ).toUInt64) (yA2 0) ByteArray.empty at hm2
  rw [hr2E, hm1.2.2.2.1] at hDA2; rw [hr2E] at hm2
  have hdS1 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1)) = yS1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS1
  have hPreS1 := dbPreimageSc_of_noCol hNoCol hDS1
  have hm_sc1 : ChMeta (observeTaggedWith H (kd.chsSc 1) .whirSumcheck (encodeSumcheckRound (kd.c0s 1) (kd.c2s 1)))
      (rBase + 1) (yA1 0) (digest64Bytes (yS1 0)) := by
    unfold observeTaggedWith; rw [hdS1]; exact observeDigest64_meta_empty hm1 (yS1 0)
  obtain ⟨_, hal2⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc1
    (by rw [digest64Bytes_size]; decide) (hr12.symm ▸ hrAbs2)
    (absorbMsg_digest64_size_le ((rBase + 1) + 1) _ _) (by rw [hr12]; exact hDA2)
  let α0M := GoldilocksExt5.toModel rd.roundAlphas[0]!
  let w₁ := foldWordStep α0M w₀ (cosetRep1 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit2 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA2 i.succ) fun α1M =>
      lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))) α1M ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kd.c0s 1)) (GoldilocksExt5.toModel (kd.c2s 1)) α1M :=
    fun hh => hNoSc2 (yA1 0) (yS1 0) yA2 hDA2
      ⟨yS1 0, s1, kd.c0s 1, kd.c2s 1, decodeDigest64_digest64Bytes _, hs1Db, hPreS1, hh⟩
  obtain ⟨p2, x2, hsc2, hNoBad2'⟩ := xofHit1_not_elim hNoHit2
  have hα1Eq := (sampleChallengeExt5With_eq_of_aligned_some hal2 hsc2 hsc1_s).1
  have hNoBad2 : ¬ (lineFoldMcaBad (cosetDom2 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 4) (((ctx.rcAt k).cert.thrLo + 3) / 4)
        (evenWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[1]!) ∨
      scStepBad (m := mOut + 1) L₀ (fun P => foldFirst α0M (polyTable (mOut + 3) P)) s1.wt1
        s1.claim1 (GoldilocksExt5.toModel (kd.c0s 1)) (GoldilocksExt5.toModel (kd.c2s 1))
        (GoldilocksExt5.toModel rd.roundAlphas[1]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 2 - 1) / 2 ^ 2 = ((ctx.rcAt k).cert.thrLo + 3) / 4 := by omega
    rw [← this, hα1Eq]; exact hNoBad2'
  let s2 : InterSc2State mOut := ⟨s1, kd.c0s 1, kd.c2s 1, rd.roundAlphas[1]!⟩
  have hs2Db : dbInterSc2 entryAt rBase D (yA2 0) = some s2 :=
    dbInterSc2_eq (dbAbsorbInfo_of_noCol hNoCol hDA2) hs1Db hPreS1 (hα1Eq ▸ hsc2)
  have hs2Cl : s2.claim2 = GoldilocksExt5.toModel (kd.sigmasSc 2) := by
    unfold InterSc2State.claim2; dsimp only [s2]; rw [hs1Cl, hsc1_e, sumcheckEvalDeg2_refines]
  -- Step 3 (`rBase + 3`)
  obtain ⟨yS2, yA3, hDS2, hDA3, hm3'⟩ := kd.hScDb 2
  have hr3E : rBase + (2 + 1 : ℕ).toUInt64 = rBase + 3 := rfl
  have hr23 : (rBase + 2) + 1 = rBase + 3 := by rw [add_assoc]; rfl
  change D (absorb1Key (rBase + (2 + 1 : ℕ).toUInt64) (kd.chsSc 2).state (yS2 0)) = some yA3 at hDA3
  change ChMeta (kd.chsSc (Fin.last 3)) (rBase + (2 + 1 : ℕ).toUInt64) (yA3 0) ByteArray.empty at hm3'
  rw [hr3E, hm2.2.2.2.1] at hDA3; rw [hr3E] at hm3'
  have hm3 : ChMeta rd.t1 (rBase + 3) (yA3 0) ByteArray.empty := by rwa [← hchScL]
  have hdS2 : H.hashBytes .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2)) = yS2 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hDS2
  have hPreS2 := dbPreimageSc_of_noCol hNoCol hDS2
  have hm_sc2 : ChMeta (observeTaggedWith H (kd.chsSc 2) .whirSumcheck (encodeSumcheckRound (kd.c0s 2) (kd.c2s 2)))
      (rBase + 2) (yA2 0) (digest64Bytes (yS2 0)) := by
    unfold observeTaggedWith; rw [hdS2]; exact observeDigest64_meta_empty hm2 (yS2 0)
  obtain ⟨_, hal3⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_sc2
    (by rw [digest64Bytes_size]; decide) (hr23.symm ▸ hrAbs3)
    (absorbMsg_digest64_size_le ((rBase + 2) + 1) _ _) (by rw [hr23]; exact hDA3)
  let α1M := GoldilocksExt5.toModel rd.roundAlphas[1]!
  let w₂ := foldWordStep α1M w₁ (cosetRep2 (ctx.logDomAt k) (ctx.logLeavesAt k))
  have hNoHit3 : ¬ xofHit1 (xofWords fun i : Fin 24 => yA3 i.succ) fun α2M =>
      lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))) α2M ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kd.c0s 2)) (GoldilocksExt5.toModel (kd.c2s 2)) α2M :=
    fun hh => hNoSc3 (yA2 0) (yS2 0) yA3 hDA3
      ⟨yS2 0, s2, kd.c0s 2, kd.c2s 2, decodeDigest64_digest64Bytes _, hs2Db, hPreS2, hh⟩
  obtain ⟨p3, x3, hsc3, hNoBad3'⟩ := xofHit1_not_elim hNoHit3
  have hα2Eq := (sampleChallengeExt5With_eq_of_aligned_some hal3 hsc3 hsc2_s).1
  have hNoBad3 : ¬ (lineFoldMcaBad (cosetDom3 (ctx.logDomAt k) (ctx.logLeavesAt k))
        ((ctx.rcAt k).cert.d / 8) (((ctx.rcAt k).cert.thrLo + 7) / 8)
        (evenWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (oddWord w₂ (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)))
        (GoldilocksExt5.toModel rd.roundAlphas[2]!) ∨
      scStepBad (m := mOut) L₀ (fun P => foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) P))) s2.wt2
        s2.claim2 (GoldilocksExt5.toModel (kd.c0s 2)) (GoldilocksExt5.toModel (kd.c2s 2))
        (GoldilocksExt5.toModel rd.roundAlphas[2]!)) := by
    have : ((ctx.rcAt k).cert.thrLo + 2 ^ 3 - 1) / 2 ^ 3 = ((ctx.rcAt k).cert.thrLo + 7) / 8 := by omega
    rw [← this, hα2Eq]; exact hNoBad3'
  let s3 : InterSc3State mOut := ⟨s2, kd.c0s 2, kd.c2s 2, rd.roundAlphas[2]!⟩
  have hs3Db : dbInterSc3 entryAt rBase D (yA3 0) = some s3 :=
    dbInterSc3_eq (dbAbsorbInfo_of_noCol hNoCol hDA3) hs2Db hPreS2 (hα2Eq ▸ hsc3)
  have hs3Cl : s3.claim3 = GoldilocksExt5.toModel rd.claim1 := by
    unfold InterSc3State.claim3; dsimp only [s3]
    rw [hs2Cl, ← hsigL, hsc2_e, sumcheckEvalDeg2_refines]
  -- === Step 4 (`rBase + 4`): nextRoot + nextOod pts ===
  have hoodsN : readOodSamplesWith H rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3, rd.t3, rd.nextOod) := by rw [← hood2Act]; exact rd.hoods
  obtain ⟨hoSz, chs1, _, chs2, h10, h20, h2L, _, _, h1st, h2st⟩ := readOodSamplesWith_extract hoodsN
  have ho0E : rd.nextOod[0]! = rd.nextOod[0]'(by omega) := getElem!_pos rd.nextOod 0 (by omega)
  have ho1E : rd.nextOod[1]! = rd.nextOod[1]'(by omega) := getElem!_pos rd.nextOod 1 (by omega)
  have hr34 : (rBase + 3) + 1 = rBase + 4 := by rw [add_assoc]; rfl
  have hDRoot : D (absorb1Key (rBase + 4) (yA3 0) rd.nextRoot) = some kd.yRoot := by
    have h := kd.hRootDb; rw [hm3.2.2.2.1] at h; exact h
  have hm_nr : ChMeta (chs1 0) (rBase + 3) (yA3 0) (digest64Bytes rd.nextRoot) := by
    rw [h10]; exact observeDigest64_meta_empty hm3 rd.nextRoot
  obtain ⟨hmFl4, hal4⟩ := chFlushWith_aligned_abs_for (R := ctx.numRounds) hNoCol hm_nr
    (by rw [digest64Bytes_size]; decide) (hr34.symm ▸ hrAbs4)
    (absorbMsg_digest64_size_le ((rBase + 3) + 1) _ _) (by rw [hr34]; exact hDRoot)
  have hNoHit4 : ¬ xofHit2 (xofWords fun i : Fin 24 => kd.yRoot i.succ)
      (fun z0 => ∃ P₁ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
        ∃ P₂ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
          P₁ ≠ P₂ ∧ P₁.eval z0 = P₂.eval z0)
      (fun _ _ => False) := fun hh =>
    hNoOod (yA3 0) rd.nextRoot kd.yRoot hDRoot ⟨rd.nextRoot, decodeDigest64_digest64Bytes _, hh⟩
  obtain ⟨p4a, z0', p4b, z1', hsc4a, hsc4c, hsc4, hNoOodCol, _⟩ := xofHit2_not_elim hNoHit4
  have hs0 := h1st 0
  change sampleChallengeExt5With H (chs1 0) = some (chs1 1, (rd.nextOod[0]'(by omega)).1) at hs0
  rw [← ho0E] at hs0
  obtain ⟨hz0Eq, hal4b⟩ := sampleChallengeExt5With_eq_of_aligned_some hal4 hsc4a hs0
  have hfl4_1 : chFlushWith H (chs1 1) = chs1 1 := by
    have hm4a := sampleChallengeExt5With_meta hmFl4 hs0
    unfold chFlushWith; simp [hm4a.2.2.2.2]
  have hs1 := h1st 1
  change sampleChallengeExt5With H (chs1 1) = some (chs1 (Fin.last 2), (rd.nextOod[1]'(by omega)).1) at hs1
  rw [← ho1E] at hs1
  have hz1Eq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hfl4_1]) hsc4c hs1).1
  have hOodUniq : ∀ P₁ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
      ∀ P₂ ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot,
        P₁.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) =
          P₂.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hev; by_contra hne
    exact hNoOodCol ⟨P₁, hP₁, P₂, hP₂, hne, by rw [← hz0Eq]; exact hev⟩
  let s4 : InterOodPtState mOut := ⟨s3, rd.nextRoot, (rd.nextOod[0]!).1, (rd.nextOod[1]!).1⟩
  have hs4Db : dbInterOodPt entryAt rBase D (kd.yRoot 0) = some s4 :=
    dbInterOodPt_eq (dbAbsorbInfo_of_noCol hNoCol hDRoot) hs3Db (hz0Eq ▸ hz1Eq ▸ hsc4)
  have hm4_1 : ChMeta (chs1 1) (rBase + 4) (kd.yRoot 0) ByteArray.empty := by
    rw [← hr34]; exact sampleChallengeExt5With_meta hmFl4 hs0
  have hm4_2 : ChMeta (chs2 0) (rBase + 4) (kd.yRoot 0) ByteArray.empty := by
    rw [h20]; exact sampleChallengeExt5With_meta (by rw [hfl4_1]; exact hm4_1) hs1
  -- === Step 5 & 6 (`rBase + 5, +6`) ===
  have hdO0 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[0]!).2) = kd.yOod0 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) kd.hOod0Db
  have hdO1 : H.hashBytes .whirOod (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[1]!).2) = kd.yOod1 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) kd.hOod1Db
  have hPreO0 := dbPreimageExt5_of_noCol hNoCol kd.hOod0Db
  have hPreO1 := dbPreimageExt5_of_noCol hNoCol kd.hOod1Db
  have hm_ood1 : ChMeta (chs2 1) (rBase + 4) (kd.yRoot 0) (digest64Bytes (kd.yOod0 0)) := by
    have hst0 := (h2st 0).2
    change chs2 1 = observeTaggedWith H (chs2 0) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[0]'(by omega)).2) at hst0
    rw [← ho0E] at hst0; rw [hst0]; unfold observeTaggedWith; rw [hdO0]
    exact observeDigest64_meta_empty hm4_2 (kd.yOod0 0)
  have hm_ood2 : ChMeta rd.t3 (rBase + 4) (kd.yRoot 0) (digest64PairBytes (kd.yOod0 0) (kd.yOod1 0)) := by
    have hst1 := (h2st 1).2
    change chs2 (Fin.last 2) = observeTaggedWith H (chs2 1) .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty (rd.nextOod[1]'(by omega)).2) at hst1
    rw [← ho1E] at hst1; rw [← h2L, hst1]; unfold observeTaggedWith; rw [hdO1]
    exact observeDigest64_meta_one hm_ood1 (kd.yOod1 0)
  have hr45 : (rBase + 4) + 1 = rBase + 5 := by rw [add_assoc]; rfl
  have hr56 : (rBase + 5) + 1 = rBase + 6 := by rw [add_assoc]; rfl
  obtain ⟨hmFl5, _, _, _⟩ := chFlushWith_meta_for (R := ctx.numRounds) hm_ood2
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le ((rBase + 4) + 1) _ _ _) (by rw [hr45]; exact kd.hFlDb)
  have hdPowEq : H.hashBytes .whirPow (powMsg kd.nonce.val (kd.yFl 0)) = kd.yPow 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) kd.hPowDb
  have hpowUnp : kd.tPow = chFlushWith H rd.t3 ∧ kd.dPow = kd.yPow 0 :=
    powDigestWith_unp kd.hPowExt.2.1 hmFl5.2.2.2.1 hdPowEq
  have hm_t4 : ChMeta rd.t4 (rBase + 5) (kd.yFl 0) (digest64Bytes (kd.yPow 0)) := by
    rw [kd.hPowExt.2.2.2, hpowUnp.1, hpowUnp.2, ← hr45]
    exact observeDigest64_meta_empty hmFl5 (kd.yPow 0)
  obtain ⟨_, hal6⟩ := chFlushWith_aligned_pow_for (R := ctx.numRounds) hNoCol hm_t4
    (hr56.symm ▸ hrPow6) (by rw [hr56]; exact kd.hAbsPowDb) kd.hPowDb rfl
  have hqBound := hctx.qBound k hkLt
  have hqLe192 : (ctx.rcAt k).numQueries ≤ 192 := by omega
  obtain ⟨halAfterQ, hqSz, hqVal⟩ :=
    sampleQueryIndicesWith_eq_of_aligned_flush hal6 (hctx.qPos k hkLt) hqLe192 rd.hqs
  let s5 : InterOodValState mOut := ⟨s4, (rd.nextOod[0]!).2, (rd.nextOod[1]!).2⟩
  have hAbs5 := dbAbsorbInfo_of_noCol hNoCol kd.hFlDb
  have hs5Db : dbInterOodVal entryAt rBase D (kd.yFl 0) = some s5 :=
    dbInterOodVal_eq hAbs5 hs4Db hPreO0 hPreO1
  have hNoPowK : ¬ whirInterPowBadAtGen ctx k (k + 1) entryAt rBase D (kd.yFl 0) kd.yPow :=
    hNoPow kd.nonce.val (kd.yFl 0) kd.yPow kd.hPowDb ⟨_, hAbs5, rfl⟩
  have hlogLt : ctx.logLeavesAt k < 64 := by
    have := hctx.domEq k hkLt; have := hctx.domLe32 k hkLt; omega
  let wsPow := xofWords fun i : Fin 24 => kd.yPow i.succ
  let qIdx : Fin (ctx.rcAt k).numQueries → Fin (2 ^ ctx.logLeavesAt k) := fun j =>
    ⟨maskQueryWord (ctx.logLeavesAt k) (wsPow ⟨j.val, by omega⟩), maskQueryWord_lt hlogLt _⟩
  let qPts : Fin (ctx.rcAt k).numQueries → Fp5Model := fun j =>
    cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) (qIdx j)
  have hqIdxEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      (⟨rd.queries[j.val]'(by omega), kd.hOpenExt.2.1 j.val (by omega)⟩ : Fin (2 ^ ctx.logLeavesAt k)) =
        qIdx j := fun j => Fin.ext (hqVal j)
  have hNoPowBody : ¬ ((checkPowDigest (ctx.rcAt k).qpow (kd.yPow 0) = true ∧
      ∀ j : Fin (ctx.rcAt k).numQueries, qIdx j ∈ interBadQuerySetGen ctx k (k + 1) D s5) ∨
    xofHitAt wsPow (ctx.rcAt k).numQueries fun srM =>
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      shiftBatchBad (dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot)
        s3.wt3 s3.claim3
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[0]!).2)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).2)
        qPts (fun j => w₃ (qPts j)) srM) := fun hb =>
    hNoPowK ⟨hlogLt, hqBound, s5, hs5Db, hb⟩
  have hpowChk : checkPowDigest (ctx.rcAt k).qpow (kd.yPow 0) = true := by
    have h1 := kd.hPowExt.2.2.1; rw [hctx.qpowEq k hkLt, hpowUnp.2] at h1; exact h1
  have hNotAllInB : ¬ ∀ j : Fin (ctx.rcAt k).numQueries, qIdx j ∈ interBadQuerySetGen ctx k (k + 1) D s5 :=
    fun hall => hNoPowBody (Or.inl ⟨hpowChk, hall⟩)
  have hflT5 : chFlushWith H rd.t5 = rd.t5 := by unfold chFlushWith; simp [halAfterQ.1]
  obtain ⟨p6, x6, hsc6, hNoShift'⟩ := xofHitAt_not_elim (fun hh => hNoPowBody (Or.inr hh))
  have hsrEq := (sampleChallengeExt5With_eq_of_aligned_some (by rwa [hflT5]) hsc6 rd.hshift).1
  have hNoShift : ¬ shiftBatchBad (dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) rd.nextRoot)
      s3.wt3 s3.claim3
      (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[0]!).2)
      (GoldilocksExt5.toModel (rd.nextOod[1]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).2)
      qPts
      (fun j => foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j))
      (GoldilocksExt5.toModel rd.shiftRand) := by rw [hsrEq]; exact hNoShift'
  -- Align opened Round-`k` folded queries with `w₃`
  have hLeafDomNe : ctx.pAct.mode.leafDomain ≠ .whirSqueeze := by
    unfold WhirQromGenCtx.pAct; cases hm : ctx.p.mode <;>
      simp [hm, WhirParams.zkExtParams, WhirMode.leafDomain]
  have hfqAlign : ∀ i : Fin rd.queries.size,
      let idx : Fin (2 ^ ctx.logLeavesAt k) := ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩
      let w₃ := foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
        (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      GoldilocksExt5.toModel (rd.foldedQueries[i.val]'(by have := rd.hfqSz; omega)).2 =
        w₃ (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) ∧
      GoldilocksExt5.toModel (rd.foldedQueries[i.val]'(by have := rd.hfqSz; omega)).1 =
        cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx := by
    intro i
    obtain ⟨vals, xLeaf, foldedPtBase, foldedVal, hdec0, hxLeaf, hfold, hfqEq⟩ :=
      rd.hfqProps i.val i.isLt
    have hkBeq : (k == 0) = false := beq_false_of_ne (by omega)
    rw [hkBeq, ite_eq_right Bool.false_ne_true, hk3Act, h23] at hdec0
    obtain ⟨lf, salt, hor, hlfEq, hpSz, hsSz⟩ := kd.hOpenExt.2.2.1 i.val i.isLt
    rw [hkBeq, ite_eq_right Bool.false_ne_true, hk3Act, h23] at hpSz
    have hlfSz : lf.size ≤ whirMaxHashBytes := by
      rw [hlfEq, ByteArray.size_append, hpSz, hsSz]; unfold whirMaxHashBytes; omega
    have hqiSome : rd.queries[i.val]? = some rd.queries[i.val] := Array.getElem?_eq_getElem i.isLt
    obtain ⟨hRecLf, hRecNd⟩ := kd.hMkDb i.val rd.queries[i.val] lf hlfSz hqiSome hor
    have hleafDb : dbExtractMerkleLeaf D ctx.pAct.mode.leafDomain eIn.root
        (ctx.pAct.roundLeaves k) rd.queries[i.val] = some (rd.payloads[i.val]! ++ salt) := by
      rw [← hlfEq]
      exact dbExtractMerkleLeaf_of_prunedOpening_for (R := ctx.numRounds) hNoCol hLeafDomNe
        kd.hOpenExt.2.2.2 hqiSome hor hlfSz hRecLf hRecNd
    have hvalsAg : ∀ u : Fin 8,
        GoldilocksExt5.toModel vals[u.val]! =
          w₀ (cosetDom0Pt (ctx.logDomAt k) (ctx.logLeavesAt k)
            ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ u) := fun u =>
      (dbExtractRoundWord_at_leaf (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
        ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ u
        (by rw [heInCRoot]; exact hleafDb) hpSz hsSz hdec0).symm
    have hxBase : xLeaf = cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rd.queries[i.val] := by
      have h1 := cosetLeafPoint_eq_some (by have := hctx.domEq k hkLt; omega) (hctx.domLe32 k hkLt)
        (show rd.queries[i.val] < 2 ^ ctx.logLeavesAt k from kd.hOpenExt.2.1 i.val i.isLt)
      rw [getElem!_pos rd.queries i.val i.isLt] at hxLeaf
      exact Option.some.inj (hxLeaf.symm.trans h1)
    have halArr : rd.roundAlphas = #[rd.roundAlphas[0]!, rd.roundAlphas[1]!, rd.roundAlphas[2]!] := by
      apply Array.ext
      · simp [kd.hScLen]
      · intro j hj1 hj2
        have hlt3 : j < 3 := by simp at hj2; exact hj2
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · simp [getElem!_pos rd.roundAlphas 0 (by omega)]
        · simp [getElem!_pos rd.roundAlphas 1 (by omega)]
        · simp [getElem!_pos rd.roundAlphas 2 (by omega)]
    have hfold3 : foldCosetLeaf vals
        (cosetLeafBasePt (ctx.logDomAt k) (ctx.logLeavesAt k) rd.queries[i.val])
        #[rd.roundAlphas[0]!, rd.roundAlphas[1]!, rd.roundAlphas[2]!] = some (foldedVal, foldedPtBase) := by
      rw [← hxBase, ← halArr]; exact hfold
    have hfAlign := foldCosetLeaf_eq_foldWord3 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt)
      ⟨rd.queries[i.val], kd.hOpenExt.2.1 i.val i.isLt⟩ w₀ hvalsAg hfold3
    rw [hfqEq]
    exact ⟨hfAlign.1, by rw [goldilocksExt5_toModel_embed]; exact hfAlign.2⟩
  -- Build `dbRoundEntryGen ctx (k + 1) D (kd.yAbsPow 0) = some eOut`
  have hclOutEq : GoldilocksExt5.toModel rd.claimOut =
      s3.claim3 +
      GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
      (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 +
      ∑ j : Fin (ctx.rcAt k).numQueries,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
          foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
            (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) := by
    rw [rd.hclOut, ← hs3Cl]
    have hoSum : ∑ i : Fin rd.nextOod.size,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + i.val) * GoldilocksExt5.toModel rd.nextOod[i.val].2 =
        GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
        (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 := by
      rw [← Equiv.sum_comp (finCongr hoSz.symm), Fin.sum_univ_two]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero, pow_one, ho0E, ho1E]
    have hfqSum : ∑ j : Fin rd.foldedQueries.size,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (1 + rd.nextOod.size + j.val) *
          GoldilocksExt5.toModel rd.foldedQueries[j.val].2 =
        ∑ j : Fin (ctx.rcAt k).numQueries,
          (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
            foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
              (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) := by
      rw [← Equiv.sum_comp (finCongr (rd.hfqSz.trans hqSz).symm)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have halj := (hfqAlign ⟨j.val, by omega⟩).1
      rw [hqIdxEq j] at halj
      simp only [finCongr_apply, Fin.val_cast, hoSz]; rw [halj]
    rw [hoSum, hfqSum]; ring
  have hqPtsEq : ∀ j : Fin (ctx.rcAt k).numQueries,
      qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1 := fun j => by
    have hptj := (hfqAlign ⟨j.val, by omega⟩).2
    rw [hqIdxEq j] at hptj
    rw [getElem!_pos rd.foldedQueries j.val (by have := rd.hfqSz; omega), hptj]
  let eOut : RoundEntryState mOut :=
    ⟨rd.nextRoot,
     whirWeightShift s3.wt3 (GoldilocksExt5.toModel rd.shiftRand)
       (GoldilocksExt5.toModel (rd.nextOod[0]!).1) (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts,
     s3.claim3 +
       GoldilocksExt5.toModel rd.shiftRand * GoldilocksExt5.toModel (rd.nextOod[0]!).2 +
       (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * GoldilocksExt5.toModel (rd.nextOod[1]!).2 +
       ∑ j : Fin (ctx.rcAt k).numQueries,
         (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
           foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
             (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j)⟩
  have hNextEq : dbInterNextEntryGen ctx k entryAt rBase D (kd.yAbsPow 0) = some eOut :=
    dbInterNextEntryGen_eq (ctx := ctx) (k := k) (entryOf := entryAt)
      (rBase := rBase) hlogLt hqBound (dbAbsorbInfo_of_noCol hNoCol kd.hAbsPowDb) hs5Db
      (dbPowInfo_of_noCol hNoCol kd.hPowDb) (hsrEq ▸ hsc6)
  refine ⟨eOut, qPts, hNextEq,
    rfl, hclOutEq.symm, rfl, hqPtsEq, hoSz, rd.hfqSz.trans hqSz, ?_⟩
  -- Backward peel: Round `k + 1` → Round `k`
  rintro ⟨PNext, hPL, hNextCl⟩
  have hPNDeg2 : PNext.degree < (2 ^ mOut : ℕ) := by
    rw [← hctx.dEq (k + 1) hkNext]; exact (mem_singleJohnsonList.mp hPL).1
  have hExp : eOut.claim =
      whirClaimSum s3.wt3 (polyTable mOut PNext) +
      GoldilocksExt5.toModel rd.shiftRand * PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) +
      (GoldilocksExt5.toModel rd.shiftRand) ^ 2 * PNext.eval (GoldilocksExt5.toModel (rd.nextOod[1]!).1) +
      ∑ j : Fin (ctx.rcAt k).numQueries,
        (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) * PNext.eval (qPts j) := by
    rw [hNextCl]; exact whirClaimSum_whirWeightShift _ _ _ _ _ hPNDeg2
  have hShiftZero :
      (s3.claim3 - whirClaimSum s3.wt3 (polyTable mOut PNext)) +
        GoldilocksExt5.toModel rd.shiftRand *
          (GoldilocksExt5.toModel (rd.nextOod[0]!).2 - PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1)) +
        (GoldilocksExt5.toModel rd.shiftRand) ^ 2 *
          (GoldilocksExt5.toModel (rd.nextOod[1]!).2 - PNext.eval (GoldilocksExt5.toModel (rd.nextOod[1]!).1)) +
        ∑ j : Fin (ctx.rcAt k).numQueries,
          (GoldilocksExt5.toModel rd.shiftRand) ^ (3 + j.val) *
            (foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
                (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) - PNext.eval (qPts j)) = 0 := by
    have hsub := sub_eq_zero.mpr hExp
    dsimp only [eOut] at hsub
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linear_combination hsub
  have hPMatch :
      s3.claim3 = whirClaimSum s3.wt3 (polyTable mOut PNext) ∧
      GoldilocksExt5.toModel (rd.nextOod[0]!).2 = PNext.eval (GoldilocksExt5.toModel (rd.nextOod[0]!).1) ∧
      ∀ j : Fin (ctx.rcAt k).numQueries,
        foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
          (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k)) (qPts j) = PNext.eval (qPts j) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inl hne, hShiftZero⟩
    · by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inr (Or.inl hne), hShiftZero⟩
    · intro j; by_contra hne; exact hNoShift ⟨PNext, hPL, Or.inr (Or.inr (Or.inr ⟨j, hne⟩)), hShiftZero⟩
  let G : Finset (Fin (2 ^ ctx.logLeavesAt k)) := Finset.univ.filter fun idx =>
    foldWordStep (GoldilocksExt5.toModel rd.roundAlphas[2]!) w₂
      (cosetRep3 (ctx.logDomAt k) (ctx.logLeavesAt k))
      (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx) =
    PNext.eval (cosetDom3Pt (ctx.logDomAt k) (ctx.logLeavesAt k) idx)
  have hGcard : (ctx.rcAt k).cert.thrLo ≤ 8 * G.card := by
    by_contra hlt; push Not at hlt
    have hBeqG : interBadQuerySetGen ctx k (k + 1) D s5 = G :=
      interBadQuerySetGen_eq_of_unique hPL hPMatch.2.1.symm
        (fun P hP hev => hOodUniq P hP PNext hPL (hev.trans hPMatch.2.1)) hlt
    apply hNotAllInB; intro j; rw [hBeqG]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPMatch.2.2 j⟩
  have hPNDeg8 : PNext.degree < ((ctx.rcAt k).cert.d / 8 : ℕ) := by
    have hd1 := (mem_singleJohnsonList.mp hPL).1
    have hdEq : (ctx.rcAt k).cert.d / 8 = (ctx.rcAt (k + 1)).cert.d := by have := hctx.dDiv8 hkNext; omega
    rwa [hdEq]
  rcases whir_three_fold_reconstruct_259 (hctx.domEq k hkLt) (hctx.domLe32 k hkLt) (hctx.κGe3 k hkLt)
      (hctx.sub1Ok259 k hkLt) (hctx.sub2Ok259 k hkLt) (hctx.sub3Ok259 k hkLt) w₀ α0M α1M
      (GoldilocksExt5.toModel rd.roundAlphas[2]!) hPNDeg8 hGcard
      (fun idx hidx => (Finset.mem_filter.mp hidx).2) with
    hL1 | hL2 | hL3 | ⟨PIn, BIn, hPDeg, hBSub, hBCard, hBAg, hFold3⟩
  · exact False.elim (hNoBad1 (Or.inl hL1))
  · exact False.elim (hNoBad2 (Or.inl hL2))
  · exact False.elim (hNoBad3 (Or.inl hL3))
  · have hPInL : PIn ∈ L₀ := by
      dsimp only [L₀, dbRoundJohnsonList]; rw [mem_singleJohnsonList]
      refine ⟨hPDeg, hBCard.trans (Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hBSub hx, hBAg x hx⟩)⟩
    have hpt3 : polyTable mOut PNext =
        foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PIn))) := by
      rw [← hFold3, polyTable_foldPoly, polyTable_foldPoly, polyTable_foldPoly]
    have hCl2 : s2.claim2 = whirClaimSum s2.wt2
        (foldFirst α1M (foldFirst α0M (polyTable (mOut + 3) PIn))) := by
      by_contra hne; refine hNoBad3 (Or.inr ⟨PIn, hPInL, hne, ?_⟩); rw [← hpt3]; exact hPMatch.1
    have hCl1 : s1.claim1 = whirClaimSum s1.wt1 (foldFirst α0M (polyTable (mOut + 3) PIn)) := by
      by_contra hne; exact hNoBad2 (Or.inr ⟨PIn, hPInL, hne, hCl2⟩)
    have hCl0 : eInC.claim = whirClaimSum eInC.wt (polyTable (mOut + 3) PIn) := by
      by_contra hne; exact hNoBad1 (Or.inr ⟨PIn, hPInL, hne, hCl1⟩)
    rw [castRoundEntry_claim, whirClaimSum_castRoundEntry] at hCl0
    exact ⟨PIn, by dsimp only [L₀] at hPInL; rwa [heInCRoot] at hPInL, hCl0⟩

/-- **Generalized Intermediate Round Step (`whirInterRoundGen_step`):**
Works uniformly for ANY intermediate round `1 ≤ k` with `k + 1 < ctx.numRounds` (`R ∈ {4, 5, 6}`)! -/
theorem whirInterRoundGen_step
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGen ctx D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkNext : k + 1 < ctx.numRounds)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt k)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInDb : dbRoundEntryGen ctx k D stIn = some eIn)
    (hmIn : ChMeta chIn (6 * k + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct k curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct k (6 * k + 2).toUInt64 curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState (ctx.mAt (k + 1))) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbRoundEntryGen ctx (k + 1) D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn).wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable (ctx.mAt (k + 1)) PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt k) PIn)) := by
  have hkLt : k < ctx.numRounds := by omega
  have hR6 := hctx.numRoundsLe6
  let rBase : UInt64 := (6 * k + 2).toUInt64
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGen ctx D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrOod : (rBase + 4).toNat = 6 * k + 6 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrFl5 : (rBase + 5).toNat = 6 * k + 7 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  obtain ⟨eOut, qPts, hNext, hrest⟩ :=
    whirInterRoundGen_step_poly hctx hNoCol hk1 hkNext (dbEntryAtGen ctx k)
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 1, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))⟩)
        have hkEq : ((rBase + 1).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 2, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))⟩)
        have hkEq : ((rBase + 2).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 3, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))))⟩)
        have hkEq : ((rBase + 3).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 4, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))))⟩)
        have hkEq : ((rBase + 4).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun nonce stP y hD ⟨info, hi, hir⟩ hb => by
        have hirN : info.1.toNat = 6 * k + 7 := by rw [hir]; exact hrFl5
        refine hNoKey _ y hD (Or.inr ⟨_, nonce, stP, rfl,
          by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
          ⟨info, hi, Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)⟩⟩)
        have hkEq : (info.1.toNat - 7) / 6 = k := by omega
        rwa [hkEq])
      (dbEntryAtGen_eq hkLt heInDb) hmIn heInRoot hclIn rd kd
  exact ⟨eOut, qPts, by rw [dbRoundEntryGen_succ_eq hk1 hkLt]; exact hNext, hrest⟩

/-- **Generalized Intermediate Round Step (`WithWeight`, `F9 05`):**
Works uniformly for ANY intermediate round `1 ≤ k` with `k + 1 < ctx.numRounds` (`R ∈ {4, 5, 6}`)! -/
theorem whirInterRoundGenWithWeight_step
    {ctx : WhirQromGenCtx} (hctx : ctx.OK) {em : ExtraMaskOpening}
    {D : WhirQromX → Option WhirQromY}
    (hNoBad : ¬ WhirDbBadGenWithWeight ctx em D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkNext : k + 1 < ctx.numRounds)
    {stIn : Digest64} {eIn : RoundEntryState (ctx.mAt k)}
    {curIn : TwoCursor} {chIn : V7Challenger} {claimIn : GoldilocksExt5} {curRoot : Digest64}
    {batchGamma : GoldilocksExt5} {zookRhoOpt : Option GoldilocksExt5} {foldStartOut : ℕ}
    (heInDb : dbRoundEntryGenWithWeight ctx em k D stIn = some eIn)
    (hmIn : ChMeta chIn (6 * k + 2).toUInt64 stIn ByteArray.empty)
    (heInRoot : eIn.root = curRoot)
    (hclIn : eIn.claim = GoldilocksExt5.toModel claimIn)
    (rd : WhirInterRoundData (whirOracleOfDbFor ctx.numRounds D) ctx.pAct k curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut)
    (kd : InterRoundKeysInDbGen ctx.numRounds D ctx.pAct k (6 * k + 2).toUInt64 curIn chIn claimIn curRoot
      batchGamma zookRhoOpt (ctx.rcAt k).numQueries foldStartOut rd) :
    ∃ (eOut : RoundEntryState (ctx.mAt (k + 1))) (qPts : Fin (ctx.rcAt k).numQueries → Fp5Model),
      dbRoundEntryGenWithWeight ctx em (k + 1) D (kd.yAbsPow 0) = some eOut ∧
      eOut.root = rd.nextRoot ∧
      eOut.claim = GoldilocksExt5.toModel rd.claimOut ∧
      eOut.wt = whirWeightShift
        (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[2]!)
          (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[1]!)
            (foldFirst (GoldilocksExt5.toModel rd.roundAlphas[0]!)
              (castRoundEntry (WhirQromGenCtx.OK.mAt_step (by omega : k < ctx.numRounds)) eIn).wt)))
        (GoldilocksExt5.toModel rd.shiftRand)
        (GoldilocksExt5.toModel (rd.nextOod[0]!).1)
        (GoldilocksExt5.toModel (rd.nextOod[1]!).1) qPts ∧
      (∀ j : Fin (ctx.rcAt k).numQueries, qPts j = GoldilocksExt5.toModel (rd.foldedQueries[j.val]!).1) ∧
      rd.nextOod.size = 2 ∧
      rd.foldedQueries.size = (ctx.rcAt k).numQueries ∧
      ((∃ PNext ∈ dbRoundJohnsonList D ctx.pAct (k + 1) (ctx.rcAt (k + 1)) eOut.root,
          eOut.claim = whirClaimSum eOut.wt (polyTable (ctx.mAt (k + 1)) PNext)) →
        ∃ PIn ∈ dbRoundJohnsonList D ctx.pAct k (ctx.rcAt k) eIn.root,
          eIn.claim = whirClaimSum eIn.wt (polyTable (ctx.mAt k) PIn)) := by
  have hkLt : k < ctx.numRounds := by omega
  have hR6 := hctx.numRoundsLe6
  let rBase : UInt64 := (6 * k + 2).toUInt64
  have hNoCol : ¬ DbHasCollision whirObs D := fun h => hNoBad (Or.inl h)
  have hNoKey : ∀ x y, D x = some y → ¬ whirKeyBadAtGenWithWeight ctx em D x y :=
    fun x y hx hb => hNoBad (Or.inr ⟨x, y, hx, hb⟩)
  have hrSc1 : (rBase + 1).toNat = 6 * k + 3 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc2 : (rBase + 2).toNat = 6 * k + 4 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrSc3 : (rBase + 3).toNat = 6 * k + 5 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrOod : (rBase + 4).toNat = 6 * k + 6 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  have hrFl5 : (rBase + 5).toNat = 6 * k + 7 := by dsimp only [rBase]; simp [Nat.toUInt64, UInt64.toNat_add]; omega
  obtain ⟨eOut, qPts, hNext, hrest⟩ :=
    whirInterRoundGen_step_poly hctx hNoCol hk1 hkNext (dbEntryAtGenWithWeight ctx em k)
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 1, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))⟩)
        have hkEq : ((rBase + 1).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 2, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))⟩)
        have hkEq : ((rBase + 2).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 3, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))))))))⟩)
        have hkEq : ((rBase + 3).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun stP d y hD hb => by
        refine hNoKey _ y hD (Or.inl ⟨_, rBase + 4, stP, digest64Bytes d, rfl,
          by simp only [BoundedBytes.toByteArray_ofByteArray, decodeAbsorbMsg_absorbMsg]; rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)))))))))⟩)
        have hkEq : ((rBase + 4).toNat - 3) / 6 = k := by omega
        rwa [hkEq])
      (fun nonce stP y hD ⟨info, hi, hir⟩ hb => by
        have hirN : info.1.toNat = 6 * k + 7 := by rw [hir]; exact hrFl5
        refine hNoKey _ y hD (Or.inr ⟨_, nonce, stP, rfl,
          by simp [BoundedBytes.toByteArray_ofByteArray, decodePowMsg_powMsg],
          ⟨info, hi, Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)⟩⟩)
        have hkEq : (info.1.toNat - 7) / 6 = k := by omega
        rwa [hkEq])
      (dbEntryAtGenWithWeight_eq hkLt heInDb) hmIn heInRoot hclIn rd kd
  exact ⟨eOut, qPts, by rw [dbRoundEntryGenWithWeight_eq_succ ctx em hk1 hkLt]; exact hNext, hrest⟩


end GenStageSteps

end Cryptix.CertiWHIR.Qrom
