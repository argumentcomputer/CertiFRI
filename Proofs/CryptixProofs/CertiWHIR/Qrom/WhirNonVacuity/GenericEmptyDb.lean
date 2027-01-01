import CryptixProofs.CertiWHIR.Qrom.WhirNonVacuity.Common

/-!
# Generic `emptyDB` Non-Vacuity Engine & Constructive Option D2 / ZK / CDHZ25 Witnesses (`P1-2`)

Proves constructive collision-free non-vacuity (`¬ DbHasCollision whirObs emptyDB`) across:
1. **`whirForgeZk_nonvacuous`** (`v7JZkCtx`, `R = 4`, `F9 05`, MSB blinding, `64 B` salt),
2. **`whirForgeZkGen_hop4V7J_nonvacuous`** (`hop4V7JZkCtx`, `R = 5`, `F9 05`, `qpow = 32`,
   exercising `maskTarget → ρ → γ`, MSB blinding, `64 B` salt),
3. **`whirForgeZkGen_hop4Cdhz25_nonvacuous`** (`hop4Cdhz25ZkCtx`, `R = 5`, `F9 05`, `qpow = 34`,
   MSB blinding, `64 B` salt),
4. **`whirForgeTransparentGen_hop4V7J_nonvacuous`** (`hop4V7JTransCtx`, `R = 5`, `F9 04`, `qpow = 28`),
5. **`whirForgeTransparentGen_hop3V7J8Sh_nonvacuous`** (`hop3V7J8ShCtx`, `R = 6`, `F9 04`, `qpow = 28`),
6. **`whirForgeTransparentGen_hop4V7JM24_nonvacuous`** (`hop4V7JM24TransCtx`, `R = 5`, `F9 04`, `qpow = 28`).

Strict axiom fences `⊆ [propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Generic `emptyDB` Engine & `zeroBodyProof` Acceptance -/

private theorem whirOracleOfDbFor_emptyDB_eq_emptyH (R : ℕ) :
    whirOracleOfDbFor R emptyDB = emptyH := by
  have hcp : (whirOracleOfDbFor R emptyDB).compressPair = emptyH.compressPair := by
    funext dom l r
    unfold whirOracleOfDbFor whirOracleOfPreds
    rw [emptyH_compressPair]; rfl
  have hhb : (whirOracleOfDbFor R emptyDB).hashBytes = emptyH.hashBytes := by
    funext dom bs
    rw [emptyH_hashBytes]
    unfold whirOracleOfDbFor whirOracleOfPreds; dsimp only
    by_cases hdom : (dom == .whirSqueeze) = true
    · rw [hdom, ite_eq_left rfl]
      cases hdec : decodeSqueezeMsg bs with
      | none => rfl
      | some t =>
        rcases t with ⟨r, st, ctr⟩; dsimp only
        by_cases hctr : ctr.toNat < 24
        · rw [dite_eq_left hctr]
          split_ifs
          · rw [emptyDB_powParent_none r st]; rfl
          · rw [emptyDB_absorbParent_none r st]; rfl
          · rfl
        · rw [dite_eq_right hctr]; rfl
    · rw [ite_eq_right hdom]
      by_cases hsz : bs.size ≤ whirMaxHashBytes
      · rw [dite_eq_left hsz]; rfl
      · rw [dite_eq_right hsz]; rfl
  cases h1 : whirOracleOfDbFor R emptyDB with
  | mk hb1 cp1 =>
    cases h2 : emptyH with
    | mk hb2 cp2 =>
      rw [h1, h2] at hcp hhb
      dsimp only at hcp hhb
      subst hcp; subst hhb; rfl

private theorem list_range_forIn_option_inv {β : Type} {f : Nat → β → Option (ForInStep β)}
    (P : Nat → β → Prop) (n : Nat) (init : β) (hinit : P 0 init)
    (hstep : ∀ i < n, ∀ b, P i b → ∃ b', f i b = some (ForInStep.yield b') ∧ P (i + 1) b') :
    ∃ res, forIn (m := Option) (List.range n) init f = some res ∧ P n res := by
  have hshift : ∀ (m : Nat) (start : Nat) (_hk : start + m ≤ n) (cur : β), P start cur →
      ∃ res, forIn (m := Option) ((List.range m).map (· + start)) cur f = some res ∧
        P (start + m) res := by
    intro m; induction m with
    | zero => intro start _ cur hc; exact ⟨cur, rfl, hc⟩
    | succ m ihm =>
      intro start hk cur hc
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.forIn_cons]
      obtain ⟨nxt, hnxt, hPnxt⟩ := hstep start (by omega) cur hc
      rw [show 0 + start = start by omega, hnxt]
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hmap : ((List.range m).map ((· + start) ∘ Nat.succ)) =
          (List.range m).map (· + (start + 1)) := by
        refine List.map_congr_left fun j _ => ?_; dsimp; omega
      rw [hmap]
      obtain ⟨res, hres, hPres⟩ := ihm (start + 1) (by omega) nxt hPnxt
      exact ⟨res, hres, by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hPres⟩
  obtain ⟨res, hres, hPres⟩ := hshift n 0 (by omega) init hinit
  have hmap0 : (List.range n).map (· + 0) = List.range n := by simp
  rw [hmap0] at hres
  exact ⟨res, hres, by simpa using hPres⟩

private theorem option_bind_forIn_range_inv {β γ : Type} {f : Nat → β → Option (ForInStep β)}
    {cont : β → Option γ} {resOut : γ} (P : Nat → β → Prop) (n : Nat) (init : β)
    (hinit : P 0 init)
    (hstep : ∀ i < n, ∀ b, P i b → ∃ b', f i b = some (ForInStep.yield b') ∧ P (i + 1) b')
    (hcont : ∀ b, P n b → cont b = some resOut) :
    (forIn (m := Option) (List.range n) init f).bind cont = some resOut := by
  obtain ⟨res, hloop, hP⟩ := list_range_forIn_option_inv P n init hinit hstep
  rw [hloop, Option.bind_some]
  exact hcont res hP

private theorem checkPowDigest_zero_any (qpow : Nat) (hq : qpow < 64) :
    checkPowDigest qpow V7Challenger.zeroDigest = true := by
  unfold checkPowDigest
  split_ifs with h0 h64
  · rfl
  · omega
  · dsimp only [V7Challenger.zeroDigest]
    rw [UInt64.zero_and]; rfl

private theorem evalUnivariateHorner_replicate_zero (n : Nat) (x : GoldilocksExt5) :
    evalUnivariateHorner (Array.replicate n GoldilocksExt5.zero) x = GoldilocksExt5.zero := by
  unfold evalUnivariateHorner
  have hgo : ∀ i ≤ n,
      evalUnivariateHorner.go (Array.replicate n GoldilocksExt5.zero) x i GoldilocksExt5.zero =
        GoldilocksExt5.zero := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      unfold evalUnivariateHorner.go
      rw [nv_zero_mul, getElem!_pos _ i (by simp; omega), Array.getElem_replicate, nv_zero_add]
      exact ih (by omega)
  rw [Array.size_replicate]
  exact hgo n le_rfl

private theorem nv_mleEval_zero (m : Nat) :
    mleEval (Array.replicate (2 ^ m) GoldilocksExt5.zero)
      (Array.replicate m GoldilocksExt5.zero) = some GoldilocksExt5.zero := by
  have hfp : foldPair GoldilocksExt5.zero GoldilocksExt5.zero GoldilocksExt5.zero =
      GoldilocksExt5.zero := by decide
  have hstep : ∀ n : Nat,
      foldEvalStep (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero) GoldilocksExt5.zero =
        some (Array.replicate (n + 1) GoldilocksExt5.zero) := fun n => by
    unfold foldEvalStep
    have hc : ((Array.replicate (2 * (n + 1)) GoldilocksExt5.zero).size == 0 ||
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero).size % 2 != 0) = false := by
      simp [Array.size_replicate]
    rw [hc, ite_eq_right Bool.false_ne_true]
    simp only [Array.size_replicate, Nat.mul_div_right _ (by decide : 0 < 2)]
    congr 1
    have hfor : ∀ k (acc : Array GoldilocksExt5), k ≤ n + 1 →
        (List.range k).foldl (fun (out : Array GoldilocksExt5) i =>
          out.push (foldPair GoldilocksExt5.zero
            (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i]!
            (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i + 1]!)) acc =
        acc ++ Array.replicate k GoldilocksExt5.zero := by
      intro k; induction k with
      | zero => intro acc _; simp
      | succ k ih =>
        intro acc hk
        rw [List.range_succ, List.foldl_append, ih acc (by omega), List.foldl_cons, List.foldl_nil]
        rw [getElem!_pos _ (2 * k) (by simp; omega), getElem!_pos _ (2 * k + 1) (by simp; omega),
          Array.getElem_replicate, Array.getElem_replicate, hfp]
        exact array_append_replicate_push acc k GoldilocksExt5.zero
    change (forIn (m := Id) [0:n + 1] (Array.mkEmpty (n + 1)) (fun i out =>
      pure (ForInStep.yield (out.push (foldPair GoldilocksExt5.zero
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i]!
        (Array.replicate (2 * (n + 1)) GoldilocksExt5.zero)[2 * i + 1]!))))).run = _
    rw [range_zero_forIn_eq_list, list_forIn_id_yield_eq_foldl, hfor (n + 1) _ le_rfl]
    simp [Array.mkEmpty_eq]
  unfold mleEval foldEvals
  simp only [Array.size_replicate, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.forIn_toList, Array.toList_replicate,
    list_forIn_option_fin (fun i : Fin ((List.replicate m GoldilocksExt5.zero).length + 1) =>
      Array.replicate (2 ^ (m - i.val)) GoldilocksExt5.zero)]
  · simp only [Fin.last, List.length_replicate, Nat.sub_self, Nat.pow_zero, Option.bind_eq_bind,
      Option.bind_some]; rfl
  · rfl
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < m := by simpa using i.isLt
    have hget : (List.replicate m GoldilocksExt5.zero)[i.val]'i.isLt = GoldilocksExt5.zero :=
      List.getElem_replicate _
    rw [hget]
    have hpow : 2 ^ (m - i.val) = 2 * ((2 ^ (m - (i.val + 1)) - 1) + 1) := by
      have h1 : m - i.val = (m - (i.val + 1)) + 1 := by omega
      have h2 := Nat.two_pow_pos (m - (i.val + 1))
      rw [h1, Nat.pow_succ]; omega
    have hpow1 : (2 ^ (m - (i.val + 1)) - 1) + 1 = 2 ^ (m - (i.val + 1)) := by
      have h2 := Nat.two_pow_pos (m - (i.val + 1)); omega
    rw [hpow, hstep (2 ^ (m - (i.val + 1)) - 1), hpow1]
    rfl

/-- All-zero-body proof with exact `Ix 0.6.0` 4-byte mode header (`F9 04 00 06` or `F9 05 00 06`). -/
def zeroBodyProof (mode : WhirMode) (bodyLen : Nat) : ByteArray :=
  mode.headerPrefix ++ nvZeroBytes bodyLen

private theorem mode_headerPrefix_size (mode : WhirMode) : mode.headerPrefix.size = 4 := by
  cases mode <;> rfl

theorem zeroBodyProof_size (mode : WhirMode) (bodyLen : Nat) :
    (zeroBodyProof mode bodyLen).size = 4 + bodyLen := by
  unfold zeroBodyProof
  rw [byteArray_size_append_eq, mode_headerPrefix_size, nvZeroBytes_size]

private theorem zeroBodyProof_byte_zero (mode : WhirMode) (bodyLen : Nat) {i : Nat}
    (hlo : 4 ≤ i) (hhi : i < 4 + bodyLen) :
    (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) = 0 := by
  have hdata : (zeroBodyProof mode bodyLen).data =
      mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data := ByteArray.data_append ..
  have hidx : (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) =
      (mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data)[i]'(by
        rw [← hdata, ← ByteArray.size, zeroBodyProof_size]; omega) := by congr 1
  rw [hidx, Array.getElem_append_right (by change mode.headerPrefix.size ≤ i; rw [mode_headerPrefix_size]; omega)]
  simp [nvZeroBytes]

theorem zeroBodyProof_init (mode : WhirMode) (bodyLen : Nat) :
    TwoCursor.init (zeroBodyProof mode bodyLen) =
      some (mode, ⟨zeroBodyProof mode bodyLen, 4, 4 + bodyLen⟩) := by
  have hb : ∀ i (hi : i < 4), (zeroBodyProof mode bodyLen)[i]! = mode.headerPrefix[i]! := fun i hi => by
    rw [getElem!_pos (zeroBodyProof mode bodyLen) i (by rw [zeroBodyProof_size]; omega),
      getElem!_pos mode.headerPrefix i (by rw [mode_headerPrefix_size]; exact hi)]
    change (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) =
      mode.headerPrefix.data[i]'(by change i < mode.headerPrefix.size; rw [mode_headerPrefix_size]; exact hi)
    have hdata : (zeroBodyProof mode bodyLen).data =
        mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data := ByteArray.data_append ..
    have hidx : (zeroBodyProof mode bodyLen).data[i]'(by rw [← ByteArray.size, zeroBodyProof_size]; omega) =
        (mode.headerPrefix.data ++ (nvZeroBytes bodyLen).data)[i]'(by
          rw [← hdata, ← ByteArray.size, zeroBodyProof_size]; omega) := by congr 1
    rw [hidx, Array.getElem_append_left (by change i < mode.headerPrefix.size; rw [mode_headerPrefix_size]; exact hi)]
  unfold TwoCursor.init
  rw [zeroBodyProof_size, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  cases mode
  · have hlt : ¬ (4 + bodyLen < 4) := by omega
    rw [ite_eq_right hlt]; rfl
  · have hlt : ¬ (4 + bodyLen < 4) := by omega
    rw [ite_eq_right hlt]; rfl

private theorem zeroBodyProof_extract_zero (mode : WhirMode) (bodyLen : Nat) {lo hi : Nat}
    (hlo : 4 ≤ lo) (hhi : hi ≤ 4 + bodyLen) :
    (zeroBodyProof mode bodyLen).extract lo hi = nvZeroBytes (hi - lo) := by
  refine byteArray_extract_eq_of_getElem (by rw [zeroBodyProof_size]; exact hhi) (by rw [nvZeroBytes_size]) ?_
  intro i hi1
  rw [nvZeroBytes_size] at hi1
  rw [zeroBodyProof_byte_zero mode bodyLen (by omega) (by omega)]
  simp [nvZeroBytes]

private theorem zeroBodyProof_readFrontExt5 (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 40 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readFrontExt5 =
      some (⟨zeroBodyProof mode bodyLen, f + 40, b⟩, GoldilocksExt5.zero) :=
  readFrontExt5_zero_of_get! hle (by rw [zeroBodyProof_size]; exact hb) fun j hj => by
    rw [byteArray_get!_eq_data (by rw [zeroBodyProof_size]; omega)]
    exact zeroBodyProof_byte_zero mode bodyLen (by omega) (by omega)

private theorem zeroBodyProof_readFrontBase (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 8 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readFrontBase =
      some (⟨zeroBodyProof mode bodyLen, f + 8, b⟩, Goldilocks.zero) := by
  unfold TwoCursor.readFrontBase TwoCursor.readFrontU64 TwoCursor.getU64LE
  have hcond : (f + 8 ≤ b && b ≤ (zeroBodyProof mode bodyLen).size) = true := by
    rw [zeroBodyProof_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hw : LittleEndian.word64 (zeroBodyProof mode bodyLen) f = 0 := by
    unfold LittleEndian.word64
    have hb_zero : ∀ j < 8, LittleEndian.byteOrZero (zeroBodyProof mode bodyLen) (f + j) = 0 := fun j hj => by
      unfold LittleEndian.byteOrZero
      rw [dite_eq_left (by rw [zeroBodyProof_size]; omega)]
      exact zeroBodyProof_byte_zero mode bodyLen (by omega) (by omega)
    have h0 := hb_zero 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hb_zero 1 (by omega), hb_zero 2 (by omega), hb_zero 3 (by omega),
      hb_zero 4 (by omega), hb_zero 5 (by omega), hb_zero 6 (by omega), hb_zero 7 (by omega)]
    decide
  have hc0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := by decide
  rw [hw, hc0]; rfl

private theorem zeroBodyProof_readFrontDigest64 (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 64 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readFrontDigest64 =
      some (⟨zeroBodyProof mode bodyLen, f + 64, b⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readFrontDigest64 TwoCursor.readFrontBytes
  have hcond : (f + 64 ≤ b && b ≤ (zeroBodyProof mode bodyLen).size) = true := by
    rw [zeroBodyProof_size]; simp [hle, hb]
  dsimp only; rw [hcond, ite_eq_left rfl]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [zeroBodyProof_extract_zero mode bodyLen hlo (by omega)]
  have hsz : f + 64 - f = 64 := by omega
  rw [hsz]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

private theorem zeroBodyProof_readBackBytes (mode : WhirMode) (bodyLen : Nat) {f b n : Nat}
    (hlo : 4 ≤ f) (hle : f + n ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readBackBytes n =
      some (⟨zeroBodyProof mode bodyLen, f, b - n⟩, nvZeroBytes n) := by
  simp only [TwoCursor.readBackBytes, zeroBodyProof_size, hle, hb, decide_true, Bool.and_self, ↓reduceIte]
  rw [zeroBodyProof_extract_zero mode bodyLen (by omega) hb]
  have hsz : b - (b - n) = n := by omega
  rw [hsz]

private theorem zeroBodyProof_readBackDigest64 (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (hlo : 4 ≤ f) (hle : f + 64 ≤ b) (hb : b ≤ 4 + bodyLen) :
    (TwoCursor.mk (zeroBodyProof mode bodyLen) f b).readBackDigest64 =
      some (⟨zeroBodyProof mode bodyLen, f, b - 64⟩, V7Challenger.zeroDigest) := by
  unfold TwoCursor.readBackDigest64
  rw [zeroBodyProof_readBackBytes mode bodyLen hlo hle hb]; simp only [Option.bind_eq_bind, Option.bind_some]
  have hdig : Digest64.ofBytes? (nvZeroBytes 64) = some V7Challenger.zeroDigest := by decide
  rw [hdig]; rfl

private theorem zbp_readAndVerifyPrunedOpening (mode : WhirMode) (bodyLen : Nat)
    {f b logLeaves qCount payloadBytes saltBytes : Nat} (leafDom : Blake2bDomain)
    (hlo : 4 ≤ f) (hq : 0 < qCount) (hl : 0 < logLeaves)
    (hle : f + (saltBytes + payloadBytes + 64 * logLeaves) ≤ b) (hb : b ≤ 4 + bodyLen) :
    readAndVerifyPrunedOpeningWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩
      V7Challenger.zeroDigest logLeaves (Array.replicate qCount 0) payloadBytes saltBytes leafDom =
      some (⟨zeroBodyProof mode bodyLen, f, b - (saltBytes + payloadBytes + 64 * logLeaves)⟩,
        Array.replicate qCount (nvZeroBytes payloadBytes)) := by
  unfold readAndVerifyPrunedOpeningWith
  have hemp : (Array.replicate qCount 0).isEmpty = false := by simp [Array.isEmpty]; omega
  have hall : (Array.replicate qCount 0).all (· < 2 ^ logLeaves) = true := by
    rw [Array.all_eq_true]; intro i hi; simp [Array.getElem_replicate]
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true,
    nv_uniqueSortedIndices_zero hq, nv_countMissingSiblings_zero]
  set saltBuf : ByteArray := if saltBytes > 0 then nvZeroBytes saltBytes else ByteArray.empty
  set leafBytes : ByteArray := nvZeroBytes payloadBytes ++ saltBuf
  have hloop1 :
      forIn (m := Option) [0]
        (TwoCursor.mk (zeroBodyProof mode bodyLen) f b,
          ([] : List (Nat × ByteArray)), ([] : List (Nat × ByteArray)))
        (fun idx r => do
          let mut cur := r.1
          let salt ←
            if saltBytes > 0 then
              let __x ← cur.readBackBytes saltBytes
              cur := __x.1
              some __x.2
            else
              some ByteArray.empty
          let __x ← cur.readBackBytes payloadBytes
          pure (ForInStep.yield (__x.1, (idx, __x.2 ++ salt) :: r.2.1, (idx, __x.2) :: r.2.2))) =
      some (⟨zeroBodyProof mode bodyLen, f, b - saltBytes - payloadBytes⟩,
        [(0, leafBytes)], [(0, nvZeroBytes payloadBytes)]) := by
    simp only [List.forIn_cons, List.forIn_nil]
    by_cases hs : saltBytes > 0
    · have hrs := zeroBodyProof_readBackBytes mode bodyLen (f := f) (b := b) (n := saltBytes)
        hlo (by omega) hb
      have hrp := zeroBodyProof_readBackBytes mode bodyLen (f := f) (b := b - saltBytes) (n := payloadBytes)
        hlo (by omega) (by omega)
      simp only [hs, ↓reduceIte, hrs, hrp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        leafBytes, saltBuf]
    · have hs0 : saltBytes = 0 := by omega
      have hrp := zeroBodyProof_readBackBytes mode bodyLen (f := f) (b := b) (n := payloadBytes)
        hlo (by omega) hb
      simp only [hs, ↓reduceIte, hrp, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, leafBytes, saltBuf]
      rw [hs0, Nat.sub_zero]
  rw [Option.bind_eq_bind, hloop1, Option.bind_some, range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [Option.bind_eq_bind, list_range_forIn_option_fin
    (fun i : Fin (logLeaves + 1) =>
      (TwoCursor.mk (zeroBodyProof mode bodyLen) f (b - saltBytes - payloadBytes - 64 * i.val),
        Array.replicate i.val V7Challenger.zeroDigest))]
  · simp only [Fin.last, Option.bind_some]
    rw [← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind,
      list_forIn_option_fin (fun i : Fin ((List.replicate qCount 0).length + 1) =>
        (Array.replicate i.val #[#[leafBytes]], Array.replicate i.val (nvZeroBytes payloadBytes)))]
    · simp only [Fin.last, List.length_replicate, Option.bind_some]
      have hvm := prunedMmcs_verifyMultiBatch_allZero (whirMerkleHasherWith emptyH leafDom)
        (logLeaves := logLeaves) hq leafBytes V7Challenger.zeroDigest (fun _ => V7Challenger.zeroDigest)
        (by simp [whirMerkleHasherWith, emptyH_hashBytes])
        (fun _ _ => emptyH_compressPair .whirNode _ _) rfl
      rw [hvm, ite_eq_left rfl]
      congr 2; congr 1; omega
    · simp
    · intro i
      dsimp only
      have hget : (List.replicate qCount 0)[i.val]'i.isLt = 0 := List.getElem_replicate _
      have hlu1 : lookupBytes [(0, leafBytes)] 0 = some leafBytes := rfl
      have hlu2 : lookupBytes [(0, nvZeroBytes payloadBytes)] 0 = some (nvZeroBytes payloadBytes) := rfl
      rw [hget, hlu1, hlu2]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext (array_replicate_push i.val #[#[leafBytes]])
          (array_replicate_push i.val (nvZeroBytes payloadBytes)))
  · simp
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hi : i.val < logLeaves := i.isLt
    have hrb := zeroBodyProof_readBackDigest64 mode bodyLen (f := f)
      (b := b - saltBytes - payloadBytes - 64 * i.val) hlo (by omega) (by omega)
    rw [Option.bind_eq_bind, hrb, Option.bind_some]
    exact congrArg (fun p => some (ForInStep.yield p))
      (Prod.ext (congrArg (TwoCursor.mk (zeroBodyProof mode bodyLen) f) (by omega))
        (array_replicate_push i.val V7Challenger.zeroDigest))

private theorem zbp_runSumcheck_zero (mode : WhirMode) (bodyLen : Nat) :
    ∀ (k f b : Nat) (ch : V7Challenger),
      4 ≤ f → f + 80 * k ≤ b → b ≤ 4 + bodyLen → ZeroSqueezeChWith emptyH ch →
      ∃ ch',
        runSumcheckRoundsWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩ ch GoldilocksExt5.zero k =
          some (⟨zeroBodyProof mode bodyLen, f + 80 * k, b⟩, ch', GoldilocksExt5.zero,
            Array.replicate k GoldilocksExt5.zero) ∧
        ZeroSqueezeChWith emptyH ch' := by
  have hchain : ∀ (k : Nat) (ch : V7Challenger), ZeroSqueezeChWith emptyH ch →
      ∃ chs : Fin (k + 1) → V7Challenger, chs 0 = ch ∧
        (∀ i : Fin k, sampleChallengeExt5With emptyH
          (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
            (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
          some (chs i.succ, GoldilocksExt5.zero)) ∧
        ZeroSqueezeChWith emptyH (chs (Fin.last k)) := by
    intro k; induction k with
    | zero => intro ch hz; exact ⟨fun _ => ch, rfl, fun i => Fin.elim0 i, hz⟩
    | succ k ih =>
      intro ch hz
      obtain ⟨chs, h0, hsteps, hzL⟩ := ih ch hz
      obtain ⟨chF, hstepF, hzF⟩ := nvR1_scCh_step (chs (Fin.last k)) hzL GoldilocksExt5.zero GoldilocksExt5.zero
      refine ⟨Fin.snoc chs chF, by simpa [Fin.snoc] using h0, fun i => ?_, by simpa [Fin.snoc_last] using hzF⟩
      refine Fin.lastCases (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hstepF) (fun j => ?_) i
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hsteps j
  intro k f b ch hlo hle hb hz
  obtain ⟨chs, h0, hsteps, hzL⟩ := hchain k ch hz
  refine ⟨chs (Fin.last k), ?_, hzL⟩
  let curs : Fin (k + 1) → TwoCursor := fun i => ⟨zeroBodyProof mode bodyLen, f + 80 * i.val, b⟩
  have hrun := runSumcheckRoundsWith_of_zero_steps k curs chs (fun i => by
    have hi : i.val < k := i.isLt
    refine ⟨⟨zeroBodyProof mode bodyLen, f + 80 * i.val + 40, b⟩, ?_, ?_, hsteps i⟩
    · simpa [curs] using zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val) (b := b)
        (by omega) (by omega) hb
    · have hadd : f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) := by omega
      simpa [curs, hadd] using zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val + 40) (b := b)
        (by omega) (by omega) hb)
  simpa [curs, h0, Fin.last] using hrun

private theorem zbp_runSumcheck_oneDrop (mode : WhirMode) (bodyLen : Nat) {f b : Nat}
    (ch : V7Challenger) (hlo : 4 ≤ f) (hle : f + 240 ≤ b) (hb : b ≤ 4 + bodyLen)
    (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      runSumcheckRoundsWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩ ch GoldilocksExt5.one 3 =
        some (⟨zeroBodyProof mode bodyLen, f + 240, b⟩, ch', GoldilocksExt5.zero,
          Array.replicate 3 GoldilocksExt5.zero) ∧
      ZeroSqueezeChWith emptyH ch' := by
  have hdrop :
      sumcheckCheckDeg2 GoldilocksExt5.one GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero = true ∧
      sumcheckEvalDeg2 GoldilocksExt5.zero
        (sumcheckRecoverC1 GoldilocksExt5.one GoldilocksExt5.zero GoldilocksExt5.zero)
        GoldilocksExt5.zero GoldilocksExt5.zero = GoldilocksExt5.zero := by decide
  obtain ⟨c1, hs1, hz1⟩ := nvR1_scCh_step ch hz GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c2, hs2, hz2⟩ := nvR1_scCh_step c1 hz1 GoldilocksExt5.zero GoldilocksExt5.zero
  obtain ⟨c3, hs3, hz3⟩ := nvR1_scCh_step c2 hz2 GoldilocksExt5.zero GoldilocksExt5.zero
  let chs : Fin 4 → V7Challenger := ![ch, c1, c2, c3]
  refine ⟨c3, ?_, hz3⟩
  unfold runSumcheckRoundsWith
  simp only [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  rw [list_range_forIn_option_fin
    (fun i : Fin 4 => (TwoCursor.mk (zeroBodyProof mode bodyLen) (f + 80 * i.val) b, chs i,
      if i.val = 0 then GoldilocksExt5.one else GoldilocksExt5.zero,
      Array.replicate i.val GoldilocksExt5.zero))]
  · simp only [Fin.last, show f + 80 * 3 = f + 240 by omega, Option.bind_eq_bind, Option.bind_some]; rfl
  · rfl
  · intro i
    have hr1 := zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val) (b := b)
      (by omega) (by omega) hb
    have hr2 : (TwoCursor.mk (zeroBodyProof mode bodyLen) (f + 80 * i.val + 40) b).readFrontExt5 =
        some (⟨zeroBodyProof mode bodyLen, f + 80 * (i.val + 1), b⟩, GoldilocksExt5.zero) := by
      simpa only [show f + 80 * i.val + 40 + 40 = f + 80 * (i.val + 1) by omega] using
        zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 80 * i.val + 40) (b := b)
          (by omega) (by omega) hb
    have hsc : sampleChallengeExt5With emptyH
        (observeTaggedWith emptyH (chs i.castSucc) .whirSumcheck
          (encodeSumcheckRound GoldilocksExt5.zero GoldilocksExt5.zero)) =
        some (chs i.succ, GoldilocksExt5.zero) := by
      fin_cases i; exact hs1; exact hs2; exact hs3
    dsimp only; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Option.bind_eq_bind, hr1, Option.bind_some, Option.bind_eq_bind, hr2, Option.bind_some]
    dsimp only
    fin_cases i
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [hdrop.1, Bool.not_true, ite_eq_right Bool.false_ne_true,
        Option.bind_eq_bind, hsc, Option.bind_some, hdrop.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 0 GoldilocksExt5.zero))))
    · simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 1 GoldilocksExt5.zero))))
    · simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.succ_ne_zero]
      rw [nv_sumcheck_step_zero.1, nv_sumcheck_step_zero.2.1, Bool.not_true,
        ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hsc, Option.bind_some,
        nv_sumcheck_step_zero.2.2]
      simp only [Option.pure_def]
      exact congrArg (fun p => some (ForInStep.yield p))
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (array_replicate_push 2 GoldilocksExt5.zero))))

private theorem zbp_readOod (mode : WhirMode) (bodyLen : Nat) {f b : Nat} {ch : V7Challenger}
    (hlo : 4 ≤ f) (hle : f + 80 ≤ b) (hb : b ≤ 4 + bodyLen) (hz : ZeroSqueezeChWith emptyH ch) :
    ∃ ch',
      readOodSamplesWith emptyH ⟨zeroBodyProof mode bodyLen, f, b⟩ ch 2 =
        some (⟨zeroBodyProof mode bodyLen, f + 80, b⟩, ch',
          #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) ∧
      ch'.absorbDomain = .whirAbsorb ∧ ch'.squeezeDomain = .whirSqueeze ∧
      ch'.pending = digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest := by
  obtain ⟨c1, h1, hz1, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz
  obtain ⟨c2, h2, hz2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hz1
  have hobs1 : observeTaggedWith emptyH c2 .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes, hz2.1, byteArray_empty_append_nv]; rfl
  have hobs2 : observeTaggedWith emptyH
      { c2 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } .whirOod
      (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { c2 with
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        outWords := #[], outPos := 8 } := by
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes]; rfl
  have hr0 := zeroBodyProof_readFrontExt5 mode bodyLen (f := f) (b := b) hlo (by omega) hb
  have hr1 := zeroBodyProof_readFrontExt5 mode bodyLen (f := f + 40) (b := b) (by omega) (by omega) hb
  refine ⟨{ c2 with
      pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
      outWords := #[], outPos := 8 }, ?_, hz2.2.1, hz2.2.2.1, rfl⟩
  unfold readOodSamplesWith
  simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, h1, h2, hr0, hr1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hobs1, hobs2]
  exact congrArg some (Prod.ext (congrArg (fun x => TwoCursor.mk (zeroBodyProof mode bodyLen) x b) (by omega)) rfl)

private theorem zbp_hfq_r0_trans (leaf : ByteArray)
    (hdec : decodeBaseColsLeaf leaf 20 8 = some (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)))
    (qCount logD logL : Nat) (hl : logL ≤ logD) (hd : logD ≤ 32) :
    forIn (m := Option) (List.range qCount) (Array.mkEmpty qCount) (fun i out => do
      let qIdx := (Array.replicate qCount 0)[i]!
      let payload := (Array.replicate qCount leaf)[i]!
      let cols ← decodeBaseColsLeaf payload 20 8
      let witnessCols := cols.extract 0 20
      let baseComb ← combineBaseColsLeaf witnessCols GoldilocksExt5.zero 8
      let xLeaf ← cosetLeafPoint logD logL qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf baseComb xLeaf (Array.replicate 3 GoldilocksExt5.zero)
      pure (ForInStep.yield (out.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) =
    some (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  have hextr : (Array.replicate 20 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
      Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
    apply Array.ext; simp; intro k hk1 hk2; simp
  rw [Array.mkEmpty_eq]
  exact list_range_forIn_option_fin
    (fun k : Fin (qCount + 1) => Array.replicate k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))
    rfl (fun k => by
      dsimp only
      rw [getElem!_pos _ k.val (by simp), getElem!_pos _ k.val (by simp),
        Array.getElem_replicate, Array.getElem_replicate,
        Option.bind_eq_bind, hdec, Option.bind_some,
        hextr, Option.bind_eq_bind, nvR1_combineBaseColsLeaf_zero, Option.bind_some,
        Option.bind_eq_bind, nv_cosetLeafPoint_zero logD logL hl hd, Option.bind_some,
        Option.bind_eq_bind, nv_foldCosetLeaf_zero, Option.bind_some, Option.pure_def]
      exact congrArg (fun a => some (ForInStep.yield a))
        (array_replicate_push k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)))

private theorem zbp_zk_mask_loop (cols : Array (Array Goldilocks)) :
    (forIn (m := Option) [:8] (Array.mkEmpty 8) (fun u (outV : Array GoldilocksExt5) =>
        let maskVal : GoldilocksExt5 :=
          ⟨(cols[20]!)[u]!, (cols[21]!)[u]!, (cols[22]!)[u]!, (cols[23]!)[u]!, (cols[24]!)[u]!⟩
        pure (ForInStep.yield (outV.push ((Array.replicate 8 GoldilocksExt5.zero)[u]!.add
          (GoldilocksExt5.zero.mul maskVal)))))) =
    some (Array.replicate 8 GoldilocksExt5.zero) := by
  rw [range_zero_forIn_eq_list, Array.mkEmpty_eq]
  exact list_range_forIn_option_fin (fun u : Fin 9 => Array.replicate u.val GoldilocksExt5.zero) rfl
    (fun u => by
      dsimp only; rw [nv_zero_mul, getElem!_pos _ u.val (by simp), Array.getElem_replicate, nv_zero_add]
      exact congrArg (fun a => some (ForInStep.yield a)) (array_replicate_push u.val GoldilocksExt5.zero))

private theorem zbp_hfq_r0_zk (leaf : ByteArray)
    (hdec : decodeBaseColsLeaf leaf 25 8 = some (Array.replicate 25 (Array.replicate 8 Goldilocks.zero)))
    (qCount logD logL : Nat) (hl : logL ≤ logD) (hd : logD ≤ 32) :
    forIn (m := Option) (List.range qCount) (Array.mkEmpty qCount) (fun i out => do
      let qIdx := (Array.replicate qCount 0)[i]!
      let payload := (Array.replicate qCount leaf)[i]!
      let cols ← decodeBaseColsLeaf payload 25 8
      let witnessCols := cols.extract 0 20
      let baseComb ← combineBaseColsLeaf witnessCols GoldilocksExt5.zero 8
      let combinedVals ← do
        let mut outV := Array.mkEmpty 8
        for u in [0:8] do
          let maskVal : GoldilocksExt5 :=
            ⟨(cols[20]!)[u]!, (cols[21]!)[u]!, (cols[22]!)[u]!, (cols[23]!)[u]!, (cols[24]!)[u]!⟩
          outV := outV.push (baseComb[u]!.add (GoldilocksExt5.zero.mul maskVal))
        some outV
      let xLeaf ← cosetLeafPoint logD logL qIdx
      let (foldedVal, foldedPtBase) ← foldCosetLeaf combinedVals xLeaf (Array.replicate 3 GoldilocksExt5.zero)
      pure (ForInStep.yield (out.push (GoldilocksExt5.embed foldedPtBase, foldedVal)))) =
    some (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)) := by
  have hextr : (Array.replicate 25 (Array.replicate 8 Goldilocks.zero)).extract 0 20 =
      Array.replicate 20 (Array.replicate 8 Goldilocks.zero) := by
    apply Array.ext; simp; intro k hk1 hk2; simp
  rw [Array.mkEmpty_eq]
  exact list_range_forIn_option_fin
    (fun k : Fin (qCount + 1) => Array.replicate k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))
    rfl (fun k => by
      dsimp only
      rw [getElem!_pos _ k.val (by simp), getElem!_pos _ k.val (by simp),
        Array.getElem_replicate, Array.getElem_replicate,
        Option.bind_eq_bind, hdec, Option.bind_some,
        hextr, Option.bind_eq_bind, nvR1_combineBaseColsLeaf_zero, Option.bind_some,
        Option.bind_eq_bind, zbp_zk_mask_loop, Option.bind_some, Option.bind_some,
        Option.bind_eq_bind, nv_cosetLeafPoint_zero logD logL hl hd, Option.bind_some,
        nv_foldCosetLeaf_zero, Option.bind_some, Option.pure_def]
      exact congrArg (fun a => some (ForInStep.yield a))
        (array_replicate_push k.val (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)))

private def zbpBackRoundBytes (pAct : WhirParams) (isZk : Bool) (r : Nat) : Nat :=
  pAct.zkSaltBytes + (if r == 0 then (if isZk then 25 else 20) * 64 else 320) +
    64 * pAct.roundLeaves r

private def zbpBackSum (pAct : WhirParams) (isZk : Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => zbpBackSum pAct isZk k + zbpBackRoundBytes pAct isZk k

private theorem zbpBackSum_mono (pAct : WhirParams) (isZk : Bool) {a b : Nat} (h : a ≤ b) :
    zbpBackSum pAct isZk a ≤ zbpBackSum pAct isZk b := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

private def zbpFrontAt (frontInit R fln r : Nat) : Nat :=
  if r < R then frontInit + 392 * r
  else frontInit + 392 * (R - 1) + 248 + 40 * 2 ^ fln

/-- Exact total zero-body byte length for `p` under `emptyDB` (satisfies `cFin.finish = true`). -/
def zbpBodyLen (p : WhirParams) : Nat :=
  let isZk := p.mode == .zk
  let pAct := p.activeParams
  let setupFront := if isZk then 184 else 144
  let R := p.numRounds
  let fln := pAct.logFinalPolyLen
  setupFront + 392 * (R - 1) + 248 + 40 * 2 ^ fln + 80 * fln + zbpBackSum pAct isZk R

private theorem zbp_verifyWhirCoreWith_emptyH
    (p : WhirParams) (chInit : V7Challenger) (hzInit : ZeroSqueezeChWith emptyH chInit)
    (hCols : p.numCols = 20) (hK3 : p.foldingFactor = 3) (hOod2 : p.oodSamples = 2)
    (hR2 : 2 ≤ p.numRounds) (hShape : p.shapeValid = true)
    (hQpowPos : 0 < p.queryPowBits) :
    let isZk := p.mode == .zk
    let pAct := p.activeParams
    let frontInit := if isZk then 188 else 148
    let proof := zeroBodyProof p.mode (zbpBodyLen p)
    let evalPt := Array.replicate pAct.logNumRows GoldilocksExt5.zero
    let zookRhoOpt := if isZk then some GoldilocksExt5.zero else none
    verifyWhirCoreWith emptyH pAct ⟨proof, frontInit, 4 + zbpBodyLen p⟩ chInit evalPt
      GoldilocksExt5.one V7Challenger.zeroDigest GoldilocksExt5.zero
      #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]
      GoldilocksExt5.zero zookRhoOpt = true := by
  intro isZk pAct frontInit proof evalPt zookRhoOpt
  -- Extract structural bounds on `pAct` from `hShape`
  have hpActCols : pAct.numCols = 20 := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> exact hCols
  have hpActK3 : pAct.foldingFactor = 3 := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> exact hK3
  have hpActOod2 : pAct.oodSamples = 2 := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> exact hOod2
  have hpActR : pAct.numRounds = p.numRounds := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams WhirParams.numRounds; cases p.mode <;> rfl
  have hpActQ : pAct.queries = p.queries := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> rfl
  have hpActQpow : pAct.queryPowBits = p.queryPowBits := by
    unfold pAct WhirParams.activeParams WhirParams.zkExtParams; cases p.mode <;> rfl
  have hpActMode : pAct.mode = p.mode := by
    cases hm : p.mode <;> simp [pAct, WhirParams.activeParams, WhirParams.zkExtParams, hm]
  have hShapeUnp :
      p.logNumRows = p.logFinalPolyLen + p.numRounds * p.foldingFactor ∧
      p.queryPowBits < 64 ∧
      (∀ q ∈ p.queries, 0 < q) ∧
      pAct.roundDomain 0 ≤ 32 ∧
      (∀ r < pAct.numRounds, 0 < pAct.roundLeaves r ∧ pAct.roundLeaves r < 63) := by
    have hs := hShape
    unfold WhirParams.shapeValid at hs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs
    exact ⟨hs.1.1.1.1.1.2, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩
  obtain ⟨hLogEq, hQpowLt, hQsPos, hDom0Le32, hLeavesRange⟩ := hShapeUnp
  have hpActLogEq : pAct.logNumRows = pAct.logFinalPolyLen + pAct.numRounds * 3 := by
    rw [hpActR]
    rw [hK3] at hLogEq
    cases hm : p.mode <;> simp only [pAct, WhirParams.activeParams, WhirParams.zkExtParams, hm] <;> omega
  have hDomLe32 : ∀ r, pAct.roundDomain r ≤ 32 := fun r => by
    have : pAct.roundDomain r ≤ pAct.roundDomain 0 := by
      unfold WhirParams.roundDomain; omega
    omega
  have hLeavesLeDom : ∀ r, pAct.roundLeaves r ≤ pAct.roundDomain r := fun r => by
    unfold WhirParams.roundLeaves; omega
  have hFrontInitEq : frontInit = 4 + (if isZk then 184 else 144) := by
    dsimp only [frontInit]; cases isZk <;> rfl
  have hTotalEq : 4 + zbpBodyLen p =
      frontInit + 392 * (p.numRounds - 1) + 248 + 40 * 2 ^ pAct.logFinalPolyLen +
        80 * pAct.logFinalPolyLen + zbpBackSum pAct isZk p.numRounds := by
    unfold zbpBodyLen
    change 4 + ((if isZk then 184 else 144) + 392 * (p.numRounds - 1) + 248 +
      40 * 2 ^ pAct.logFinalPolyLen + 80 * pAct.logFinalPolyLen +
      zbpBackSum pAct isZk p.numRounds) = _
    rw [hFrontInitEq]; omega
  set R := p.numRounds
  set fln := pAct.logFinalPolyLen
  set bodyLen := zbpBodyLen p
  set backAt : Nat → Nat := fun r => 4 + bodyLen - zbpBackSum pAct isZk r
  set frontAt : Nat → Nat := fun r => zbpFrontAt frontInit R fln r
  -- Loop invariant over `r ∈ [0..R]`
  let Inv : Nat →
      TwoCursor × V7Challenger × GoldilocksExt5 × Digest64 ×
        Array GoldilocksExt5 × Array GluedClaim × Array GoldilocksExt5 → Prop :=
    fun r st =>
      st.1 = ⟨proof, frontAt r, backAt r⟩ ∧
      ZeroSqueezeChWith emptyH st.2.1 ∧
      st.2.2.1 = (if r == 0 then GoldilocksExt5.one else GoldilocksExt5.zero) ∧
      st.2.2.2.1 = V7Challenger.zeroDigest ∧
      st.2.2.2.2.1 = Array.replicate (3 * r) GoldilocksExt5.zero ∧
      (∀ g ∈ st.2.2.2.2.2.1.toList, g.foldStart ≤ pAct.logNumRows) ∧
      (r = R → st.2.2.2.2.2.2 = Array.replicate (2 ^ fln) GoldilocksExt5.zero)
  unfold verifyWhirCoreWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  dsimp only
  rw [range_zero_forIn_eq_list, hpActR]
  have hInv0 : Inv 0 (⟨proof, frontInit, 4 + bodyLen⟩, chInit, GoldilocksExt5.one,
      V7Challenger.zeroDigest, #[], #[], #[]) := by
    refine ⟨?_, hzInit, rfl, rfl, rfl, fun _ h => by simp at h, fun h => by omega⟩
    dsimp only [frontAt, backAt, zbpFrontAt, zbpBackSum]
    rw [ite_eq_left (by omega : 0 < R)]; simp
  rw [Option.bind_eq_bind]
  refine option_bind_forIn_range_inv Inv R _ hInv0 (fun r hr st hst => by
      obtain ⟨hcur, hzch, hcl, hroot, hfolds, hgl, _⟩ := hst
      rcases st with ⟨cur, ch, claim, currentRoot, allFolds, glued, residual⟩
      dsimp only at hcur hzch hcl hroot hfolds hgl
      subst hcur; subst hcl; subst hroot; subst hfolds
      have hqLen : r < pAct.queries.length := by rw [← WhirParams.numRounds, hpActR]; exact hr
      set qCount := pAct.queries[r]'hqLen
      have hqGet : pAct.queries[r]? = some qCount := List.getElem?_eq_getElem hqLen
      have hqPos : 0 < qCount := hQsPos qCount (by rw [← hpActQ]; exact List.getElem_mem hqLen)
      have hlr := hLeavesRange r (by rw [hpActR]; exact hr)
      have hflAt : frontAt r = frontInit + 392 * r := by
        dsimp only [frontAt, zbpFrontAt]; rw [ite_eq_left hr]
      have h4leF : 4 ≤ frontAt r := by rw [hflAt, hFrontInitEq]; omega
      have hBackStep : zbpBackSum pAct isZk (r + 1) =
          zbpBackSum pAct isZk r + zbpBackRoundBytes pAct isZk r := rfl
      have hBackMono : zbpBackSum pAct isZk (r + 1) ≤ zbpBackSum pAct isZk R :=
        zbpBackSum_mono pAct isZk (by omega)
      have hBackSub : backAt r - zbpBackRoundBytes pAct isZk r = backAt (r + 1) := by
        dsimp only [backAt]; omega
      have hBackLe : backAt r ≤ 4 + bodyLen := Nat.sub_le _ _
      -- Step 1: 3 sumcheck rounds (drops `1 ↦ 0` at `r = 0`, stays `0` at `r > 0`)
      have hFscLeB : frontAt r + 240 ≤ backAt r := by
        dsimp only [backAt]; rw [hflAt]
        have : 392 * r ≤ 392 * (R - 1) := Nat.mul_le_mul_left 392 (by omega)
        have : zbpBackSum pAct isZk r ≤ zbpBackSum pAct isZk R := zbpBackSum_mono pAct isZk (by omega)
        omega
      have hsc : ∃ t1,
          runSumcheckRoundsWith emptyH ⟨proof, frontAt r, backAt r⟩ ch
            (if (r == 0) = true then GoldilocksExt5.one else GoldilocksExt5.zero) 3 =
            some (⟨proof, frontAt r + 240, backAt r⟩, t1, GoldilocksExt5.zero,
              Array.replicate 3 GoldilocksExt5.zero) ∧
          ZeroSqueezeChWith emptyH t1 := by
        by_cases hr0 : r = 0
        · subst hr0; simp only [beq_self_eq_true, ↓reduceIte]
          exact zbp_runSumcheck_oneDrop p.mode bodyLen ch h4leF hFscLeB hBackLe hzch
        · have hne : (r == 0) = false := beq_false_of_ne hr0
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simpa only [show 80 * 3 = 240 from rfl] using
            zbp_runSumcheck_zero p.mode bodyLen 3 (frontAt r) (backAt r) ch h4leF hFscLeB hBackLe hzch
      obtain ⟨t1, hscEq, hzt1⟩ := hsc
      have hAllFoldsPush :
          Array.replicate (3 * r) GoldilocksExt5.zero ++ Array.replicate 3 GoldilocksExt5.zero =
            Array.replicate (3 * (r + 1)) GoldilocksExt5.zero := by
        apply Array.ext; simp; omega
        intro i hi1 hi2
        by_cases hi : i < 3 * r
        · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate, Array.getElem_replicate]
        · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate, Array.getElem_replicate]
      -- Common helper for leaf opening + folding at round `r`
      set payBytes := if r == 0 then (if isZk then 25 else 20) * 64 else 320
      have hBackRoundEq : pAct.zkSaltBytes + payBytes + 64 * pAct.roundLeaves r =
          zbpBackRoundBytes pAct isZk r := rfl
      -- Split on `isFinal : r + 1 == R`
      by_cases hfin : r + 1 = R
      · -- Final round (`r = R - 1`, so `r ≠ 0` since `2 ≤ R`)
        have hrNe0 : r ≠ 0 := by omega
        have hrBeq0 : (r == 0) = false := beq_false_of_ne hrNe0
        have hpay320 : payBytes = 320 := by simp [payBytes, hrBeq0]
        have hFrontFin : frontAt (r + 1) = frontAt r + 240 + 40 * 2 ^ fln + 8 := by
          dsimp only [frontAt, zbpFrontAt]
          rw [ite_eq_right (by omega : ¬ r + 1 < R), ite_eq_left hr]; omega
        have hSpaceFin : frontAt r + 240 + 40 * 2 ^ fln + 8 + zbpBackRoundBytes pAct isZk r ≤ backAt r := by
          dsimp only [backAt]; rw [hflAt]; omega
        -- Read `2 ^ fln` residual zeros
        let resBytes := (List.range (2 ^ fln)).foldl
          (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty
        have hResLoop :
            forIn (m := Option) (List.range (2 ^ fln))
              (TwoCursor.mk proof (frontAt r + 240) (backAt r), Array.mkEmpty (2 ^ fln), ByteArray.empty)
              (fun _ stR => do
                let __x ← stR.1.readFrontExt5
                pure (ForInStep.yield (__x.1, stR.2.1.push __x.2, GoldilocksExt5.pushBytes stR.2.2 __x.2))) =
            some (⟨proof, frontAt r + 240 + 40 * 2 ^ fln, backAt r⟩,
              Array.replicate (2 ^ fln) GoldilocksExt5.zero, resBytes) := by
          rw [list_range_forIn_option_fin
            (fun k : Fin (2 ^ fln + 1) =>
              (TwoCursor.mk proof (frontAt r + 240 + 40 * k.val) (backAt r),
               Array.replicate k.val GoldilocksExt5.zero,
               (List.range k.val).foldl (fun b _ => GoldilocksExt5.pushBytes b GoldilocksExt5.zero) ByteArray.empty))]
          · rfl
          · simp [Array.mkEmpty_eq]
          · intro k
            have hrk := zeroBodyProof_readFrontExt5 p.mode bodyLen
              (f := frontAt r + 240 + 40 * k.val) (b := backAt r) (by omega)
              (by have := k.isLt; omega) hBackLe
            dsimp only
            simp only [Fin.val_castSucc, Fin.val_succ]
            rw [Option.bind_eq_bind, hrk, Option.bind_some]
            simp only [Option.pure_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact congrArg (fun p => some (ForInStep.yield p))
              (Prod.ext (congrArg (fun f => TwoCursor.mk proof f (backAt r)) (by omega))
                (Prod.ext (array_replicate_push k.val GoldilocksExt5.zero) rfl))
        -- Observe residual + PoW + query indices
        have hobsRes : observeTaggedWith emptyH t1 .whirSumcheck resBytes =
            { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [emptyH_hashBytes, hzt1.1, byteArray_empty_append_nv]; rfl
        have hflRes := chFlushWith_emptyH
          (c := { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
        let t4 := (chFlushWith emptyH (observeTaggedWith emptyH t1 .whirSumcheck resBytes)).observeDigest64
          V7Challenger.zeroDigest
        have hpow : checkRoundPowWith emptyH
            ⟨proof, frontAt r + 240 + 40 * 2 ^ fln, backAt r⟩
            (observeTaggedWith emptyH t1 .whirSumcheck resBytes) pAct.queryPowBits =
            some (⟨proof, frontAt r + 240 + 40 * 2 ^ fln + 8, backAt r⟩, t4) :=
          checkRoundPowWith_of_step (by rw [hpActQpow]; exact beq_false_of_ne (by omega))
            (zeroBodyProof_readFrontBase p.mode bodyLen (by omega) (by omega) hBackLe)
            (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hobsRes, hflRes.1]))
            (checkPowDigest_zero_any _ (by rw [hpActQpow]; exact hQpowLt))
        have hobsQ : t4 =
            { chFlushWith emptyH (observeTaggedWith emptyH t1 .whirSumcheck resBytes) with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [hobsRes, hflRes.2.1, byteArray_empty_append_nv]; rfl
        have hflQ := chFlushWith_emptyH
          (c :=
            { chFlushWith emptyH (observeTaggedWith emptyH t1 .whirSumcheck resBytes) with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          (by rw [hobsRes]; exact hflRes.2.2.1) (by rw [hobsRes]; exact hflRes.2.2.2.1)
          (by rw [digest64Bytes_size]; decide)
        obtain ⟨t5, hqs5, hzt5, _, _⟩ := sampleQueryIndicesWith_of_zeroSqueeze hflQ.2 (by omega : pAct.roundLeaves r < 64)
        rw [← hobsQ, ← sampleQueryIndicesWith_eq_flush emptyH t4 (pAct.roundLeaves r) qCount hqPos] at hqs5
        have hopen := zbp_readAndVerifyPrunedOpening p.mode bodyLen pAct.mode.leafDomain
          (f := frontAt r + 240 + 40 * 2 ^ fln + 8) (b := backAt r)
          (logLeaves := pAct.roundLeaves r) (qCount := qCount)
          (payloadBytes := 320) (saltBytes := pAct.zkSaltBytes)
          (by omega) hqPos hlr.1 (by rw [← hpay320, hBackRoundEq]; exact hSpaceFin) hBackLe
        have hopenSub : backAt r - (pAct.zkSaltBytes + 320 + 64 * pAct.roundLeaves r) = backAt (r + 1) := by
          rw [← hpay320, hBackRoundEq, hBackSub]
        rw [hopenSub] at hopen
        -- Assemble final round step
        refine ⟨(⟨proof, frontAt (r + 1), backAt (r + 1)⟩, t5, GoldilocksExt5.zero,
          V7Challenger.zeroDigest, Array.replicate (3 * (r + 1)) GoldilocksExt5.zero, glued,
          Array.replicate (2 ^ fln) GoldilocksExt5.zero), ?_,
          ⟨rfl, hzt5, by simp [beq_false_of_ne (Nat.succ_ne_zero r)], rfl, rfl, hgl, fun _ => rfl⟩⟩
        rw [Option.bind_eq_bind, hqGet, Option.bind_some, hpActK3,
          Option.bind_eq_bind, hscEq, Option.bind_some, hAllFoldsPush,
          show ((r + 1 == R) = true) from beq_iff_eq.mpr hfin,
          ite_eq_left rfl, range_zero_forIn_eq_list, Option.bind_eq_bind]
        change (forIn (m := Option) (List.range (2 ^ fln))
          (TwoCursor.mk proof (frontAt r + 240) (backAt r), Array.mkEmpty (2 ^ fln), ByteArray.empty) _).bind _ = _
        rw [hResLoop, Option.bind_some, Option.bind_eq_bind, hpow, Option.bind_some,
          Option.bind_eq_bind, hqs5, Option.bind_some]
        dsimp only
        simp only [hrBeq0, Bool.false_eq_true, ↓reduceIte, show (2 ^ 3 * 40 : Nat) = 320 from rfl]
        rw [Option.bind_eq_bind, hopen, Option.bind_some,
          Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
        conv_lhs =>
          arg 1
          simp only [show (2 ^ 3 : Nat) = 8 from rfl]
        rw [nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8)
            qCount (pAct.roundDomain r) (pAct.roundLeaves r) qCount (Array.mkEmpty qCount)
            (hLeavesLeDom r) (hDomLe32 r) le_rfl,
          Option.bind_some, Array.mkEmpty_eq, Array.empty_append,
          ← Array.forIn_toList, Array.toList_replicate, Option.bind_eq_bind]
        rw [list_forIn_option_fin
          (fun _ : Fin ((List.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero)).length + 1) =>
            PUnit.unit)]
        · rw [Option.bind_some, hFrontFin]; rfl
        · rfl
        · intro k
          simp only [List.getElem_replicate, evalUnivariateHorner_replicate_zero,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      · -- Non-final round (`r + 1 < R`)
        have hNotFin : (r + 1 == R) = false := beq_false_of_ne hfin
        have hFrontNext : frontAt (r + 1) = frontAt r + 392 := by
          dsimp only [frontAt, zbpFrontAt]
          rw [ite_eq_left (by omega : r + 1 < R), ite_eq_left hr]; omega
        have hSpaceMid : frontAt r + 392 + zbpBackRoundBytes pAct isZk r ≤ backAt r := by
          dsimp only [backAt]; rw [hflAt]
          have : 392 * (r + 1) ≤ 392 * (R - 1) := Nat.mul_le_mul_left 392 (by omega)
          omega
        -- Read `nextRoot`, `2` OODs, PoW, `queries`, pruned opening, `shiftRand`
        have hrd := zeroBodyProof_readFrontDigest64 p.mode bodyLen
          (f := frontAt r + 240) (b := backAt r) (by omega) (by omega) hBackLe
        have hobsR : t1.observeDigest64 V7Challenger.zeroDigest =
            { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [hzt1.1, byteArray_empty_append_nv]; rfl
        have hflR := chFlushWith_emptyH
          (c := { t1 with pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          hzt1.2.1 hzt1.2.2.1 (by rw [digest64Bytes_size]; decide)
        obtain ⟨t3, hoods0, ht3a, ht3s, ht3p⟩ :=
          zbp_readOod p.mode bodyLen (f := frontAt r + 240 + 64) (b := backAt r)
            (by omega) (by omega) hBackLe hflR.2
        have hoods : readOodSamplesWith emptyH ⟨proof, frontAt r + 240 + 64, backAt r⟩
            (t1.observeDigest64 V7Challenger.zeroDigest) 2 =
            some (⟨proof, frontAt r + 240 + 64 + 80, backAt r⟩, t3,
              #[(GoldilocksExt5.zero, GoldilocksExt5.zero), (GoldilocksExt5.zero, GoldilocksExt5.zero)]) := by
          unfold readOodSamplesWith at hoods0 ⊢
          simp only [range_zero_forIn_eq_list, show List.range 2 = [0, 1] from rfl,
            List.forIn_cons, List.forIn_nil] at hoods0 ⊢
          rwa [sampleChallengeExt5With_eq_flush, hobsR]
        have hflP := chFlushWith_emptyH ht3a ht3s (by rw [ht3p, digest64PairBytes_size]; decide)
        let t4 := (chFlushWith emptyH t3).observeDigest64 V7Challenger.zeroDigest
        have hpow : checkRoundPowWith emptyH ⟨proof, frontAt r + 240 + 64 + 80, backAt r⟩ t3
            pAct.queryPowBits = some (⟨proof, frontAt r + 392, backAt r⟩, t4) := by
          simpa only [show frontAt r + 240 + 64 + 80 + 8 = frontAt r + 392 by omega] using
            checkRoundPowWith_of_step (by rw [hpActQpow]; exact beq_false_of_ne (by omega))
              (zeroBodyProof_readFrontBase p.mode bodyLen (f := frontAt r + 240 + 64 + 80) (b := backAt r)
                (by omega) (by omega) hBackLe)
              (powDigestWith_of_hash (emptyH_hashBytes .whirPow _) rfl rfl (by rw [hflP.1]))
              (checkPowDigest_zero_any _ (by rw [hpActQpow]; exact hQpowLt))
        have hobsQ : t4 =
            { chFlushWith emptyH t3 with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 } := by
          unfold t4 V7Challenger.observeDigest64 V7Challenger.observeBytes
          rw [hflP.2.1, byteArray_empty_append_nv]; rfl
        have hflQ := chFlushWith_emptyH
          (c :=
            { chFlushWith emptyH t3 with
              pending := digest64Bytes V7Challenger.zeroDigest, outWords := #[], outPos := 8 })
          hflP.2.2.1 hflP.2.2.2.1 (by rw [digest64Bytes_size]; decide)
        obtain ⟨t5, hqs5, hzt5, _, _⟩ :=
          sampleQueryIndicesWith_of_zeroSqueeze hflQ.2 (by omega : pAct.roundLeaves r < 64)
        rw [← hobsQ, ← sampleQueryIndicesWith_eq_flush emptyH t4 (pAct.roundLeaves r) qCount hqPos] at hqs5
        obtain ⟨t6, hsh6, hzt6, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzt5
        have hopen := zbp_readAndVerifyPrunedOpening p.mode bodyLen pAct.mode.leafDomain
          (f := frontAt r + 392) (b := backAt r) (logLeaves := pAct.roundLeaves r)
          (qCount := qCount) (payloadBytes := payBytes) (saltBytes := pAct.zkSaltBytes)
          (by omega) hqPos hlr.1 (by rw [hBackRoundEq]; exact hSpaceMid) hBackLe
        rw [hBackRoundEq, hBackSub] at hopen
        -- Leaf folding (handles `r = 0` transparent, `r = 0` ZK, and `r > 0`)
        let glA := glued ++ Array.replicate 2
          { foldStart := 3 * (r + 1), scalar := GoldilocksExt5.zero, point := GoldilocksExt5.zero }
        let glB := glA ++ Array.replicate qCount
          { foldStart := 3 * (r + 1), scalar := GoldilocksExt5.zero, point := GoldilocksExt5.embed nvFoldedPt }
        obtain ⟨hglA, hglB⟩ := nvR1_glued_const GoldilocksExt5.zero qCount (3 * (r + 1)) glued hqPos
        have hglB_le : ∀ g ∈ glB.toList, g.foldStart ≤ pAct.logNumRows := fun g hg => by
          have hfs : 3 * (r + 1) ≤ pAct.logNumRows := by rw [hpActLogEq, hpActR]; omega
          rw [Array.toList_append, List.mem_append] at hg
          rcases hg with hgA | hgQ
          · rw [Array.toList_append, List.mem_append] at hgA
            rcases hgA with hgOld | hgO
            · exact hgl g hgOld
            · rw [Array.toList_replicate] at hgO; rw [List.eq_of_mem_replicate hgO]; exact hfs
          · rw [Array.toList_replicate] at hgQ; rw [List.eq_of_mem_replicate hgQ]; exact hfs
        refine ⟨(⟨proof, frontAt (r + 1), backAt (r + 1)⟩, t6, GoldilocksExt5.zero,
          V7Challenger.zeroDigest, Array.replicate (3 * (r + 1)) GoldilocksExt5.zero, glB, residual), ?_,
          ⟨rfl, hzt6, by simp [beq_false_of_ne (Nat.succ_ne_zero r)], rfl, rfl, hglB_le, fun h => by omega⟩⟩
        rw [Option.bind_eq_bind, hqGet, Option.bind_some, hpActK3,
          Option.bind_eq_bind, hscEq, Option.bind_some, hAllFoldsPush,
          hNotFin, ite_eq_right Bool.false_ne_true,
          Option.bind_eq_bind, hrd, Option.bind_some,
          hpActOod2, Option.bind_eq_bind, hoods, Option.bind_some,
          Option.bind_eq_bind, hpow, Option.bind_some,
          Option.bind_eq_bind, hqs5, Option.bind_some]
        dsimp only
        rw [Option.bind_eq_bind]
        refine Eq.trans (congrArg (fun x => Option.bind x _) (a₂ := some
          (⟨proof, frontAt r + 392, backAt (r + 1)⟩, Array.replicate qCount (nvZeroBytes payBytes))) ?_) ?_
        · dsimp only [zookRhoOpt]
          by_cases hr0 : r = 0
          · subst hr0
            cases hzk : isZk
            · have hp : payBytes = 1280 := by simp [payBytes, hzk]
              simpa [hzk, hpActCols, hp] using hopen
            · have hp : payBytes = 1600 := by simp [payBytes, hzk]
              simpa [hzk, hpActCols, hp] using hopen
          · have hrBeq0 : (r == 0) = false := beq_false_of_ne hr0
            have hp : payBytes = 320 := by simp [payBytes, hrBeq0]
            simpa [hrBeq0, hp] using hopen
        · rw [Option.bind_some, Array.size_replicate, range_zero_forIn_eq_list, Option.bind_eq_bind]
          refine Eq.trans (congrArg (fun x => Option.bind x _) (a₂ := some
            (Array.replicate qCount (GoldilocksExt5.embed nvFoldedPt, GoldilocksExt5.zero))) ?_) ?_
          · by_cases hr0 : r = 0
            · subst hr0
              simp only [beq_self_eq_true, ↓reduceIte, show (2 ^ 3 : Nat) = 8 from rfl, hpActCols]
              cases hzk : isZk
              · have hp1280 : payBytes = 1280 := by simp [payBytes, hzk]
                dsimp only [zookRhoOpt]; simp only [hzk, Bool.false_eq_true, ↓reduceIte, hp1280,
                  Option.bind_eq_bind, Option.bind_some]
                exact zbp_hfq_r0_trans (nvZeroBytes 1280)
                  (by rw [show (1280 : Nat) = 20 * 8 * 8 from rfl]; exact nv_decodeBaseColsLeaf_zero 20 8)
                  qCount (pAct.roundDomain 0) (pAct.roundLeaves 0) (hLeavesLeDom 0) (hDomLe32 0)
              · have hp1600 : payBytes = 1600 := by simp [payBytes, hzk]
                dsimp only [zookRhoOpt]; simp only [hzk, ↓reduceIte, hp1600]
                exact zbp_hfq_r0_zk (nvZeroBytes 1600)
                  (by rw [show (1600 : Nat) = 25 * 8 * 8 from rfl]; exact nv_decodeBaseColsLeaf_zero 25 8)
                  qCount (pAct.roundDomain 0) (pAct.roundLeaves 0) (hLeavesLeDom 0) (hDomLe32 0)
            · have hrBeq0 : (r == 0) = false := beq_false_of_ne hr0
              have hp320 : payBytes = 320 := by simp [payBytes, hrBeq0]
              simp only [hrBeq0, Bool.false_eq_true, ↓reduceIte, show (2 ^ 3 : Nat) = 8 from rfl, hp320]
              simpa only [Array.mkEmpty_eq, Array.empty_append] using
                nv_hfq_ext5 (nvZeroBytes 320) GoldilocksExt5.zero (nv_decodeExt5Leaf_zero 8)
                  qCount (pAct.roundDomain r) (pAct.roundLeaves r) qCount (Array.mkEmpty qCount)
                  (hLeavesLeDom r) (hDomLe32 r) le_rfl
          · rw [Option.bind_some, ite_eq_right Bool.false_ne_true,
              Option.bind_eq_bind, hsh6, Option.bind_some]
            simp only [Array.size_replicate,
              show (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
                (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size = 2 from rfl]
            rw [Option.bind_eq_bind, option_forIn_range_yield_eq_foldl, hglA, Option.bind_some,
              option_forIn_range_yield_eq_foldl, hglB, Option.bind_some, hFrontNext]
            rfl) (fun res hInvEnd => by
  rcases res with ⟨curE, chE, clE, rootE, foldsE, glE, resE⟩
  obtain ⟨hcurE, hzE, hclE, _, hfoldsE, hglE, hresE⟩ := hInvEnd
  dsimp only at hcurE hzE hclE hfoldsE hglE hresE
  have hclE0 : clE = GoldilocksExt5.zero := by
    rw [hclE, beq_false_of_ne (by omega : R ≠ 0)]; rfl
  have hresE0 : resE = Array.replicate (2 ^ fln) GoldilocksExt5.zero := hresE rfl
  subst hcurE; subst hclE0; subst hfoldsE; subst hresE0
  -- Terminal sumcheck (`fln` rounds) + exact `finish` + weight/residual check!
  have hFrontEnd : frontAt R = frontInit + 392 * (R - 1) + 248 + 40 * 2 ^ fln := by
    dsimp only [frontAt, zbpFrontAt]; rw [ite_eq_right (Nat.lt_irrefl R)]
  have hFinMeet : frontAt R + 80 * fln = backAt R := by
    dsimp only [backAt]; rw [hFrontEnd]; omega
  obtain ⟨tFin, hscFin, _⟩ := zbp_runSumcheck_zero p.mode bodyLen fln (frontAt R) (backAt R) chE
    (by rw [hFrontEnd, hFrontInitEq]; omega) (by omega) (Nat.sub_le _ _) hzE
  change (runSumcheckRoundsWith emptyH ⟨proof, frontAt R, backAt R⟩ chE GoldilocksExt5.zero fln).bind _ = some ()
  rw [hscFin, Option.bind_some, hFinMeet]
  have hfinT : (TwoCursor.mk proof (backAt R) (backAt R)).finish = true := by
    unfold TwoCursor.finish; simp
  change (if (!(TwoCursor.mk proof (backAt R) (backAt R)).finish) = true then _ else _) = some ()
  rw [hfinT, Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hfpEq : Array.replicate (3 * R) GoldilocksExt5.zero ++ Array.replicate fln GoldilocksExt5.zero =
      evalPt := by
    apply Array.ext
    · simp only [Array.size_append, Array.size_replicate, evalPt]; rw [hpActLogEq, hpActR]; omega
    · intro i hi1 hi2
      by_cases hi : i < 3 * R
      · rw [Array.getElem_append_left (by simp [hi]), Array.getElem_replicate]; simp [evalPt]
      · rw [Array.getElem_append_right (by simp; omega), Array.getElem_replicate]; simp [evalPt]
  rw [hfpEq, show (evalPt.size != evalPt.size) = false by simp, ite_eq_right Bool.false_ne_true]
  obtain ⟨bw, hbw⟩ : ∃ bw, eqEval evalPt evalPt = some bw := by unfold eqEval; simp
  rw [Option.bind_eq_bind, hbw, Option.bind_some]
  obtain ⟨bw', hbw'⟩ : ∃ bw',
      forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] bw (fun i a =>
        let (oodPt, _) := (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!
        let wOod := univariateWeightEval oodPt evalPt
        pure (ForInStep.yield (a.add ((powersExt5 GoldilocksExt5.zero
          ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
            (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul wOod)))) =
      some bw' := by
    rw [option_forIn_range_yield_eq_foldl]; exact ⟨_, rfl⟩
  rw [Option.bind_eq_bind, hbw', Option.bind_some]
  obtain ⟨tw, htw⟩ := nv_evalGluedWeight_some evalPt glE bw' (by simpa [evalPt] using hglE)
  rw [htw, Option.bind_some, nv_mleEval_zero fln, Option.bind_some, nv_mul_zero,
    show (GoldilocksExt5.zero != GoldilocksExt5.zero) = false from rfl,
    ite_eq_right Bool.false_ne_true])

private theorem zbp_batchedTarget_one :
    forIn (m := Option) [0:nvTargetsR1.size] GoldilocksExt5.zero (fun c acc =>
      pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero nvTargetsR1.size)[c]!.mul
        nvTargetsR1[c]!)))) = some GoldilocksExt5.one := by
  rw [option_forIn_range_yield_eq_foldl]
  have hsz : nvTargetsR1.size = 20 := by simp [nvTargetsR1]
  rw [hsz, nv_powersExt5_zero]
  have hstep : ∀ k ≤ 19,
      (List.range k).foldl (fun (acc : GoldilocksExt5) i =>
        acc.add ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[1 + i]!.mul
          nvTargetsR1[1 + i]!)) GoldilocksExt5.one = GoldilocksExt5.one := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      rw [getElem!_pos _ (1 + k) (by simp; omega), Array.getElem_append_right (by simp),
        Array.getElem_replicate, nv_zero_mul]
      decide
  have hsplit : List.range 20 = [0] ++ (List.range 19).map (fun i => 1 + i) := by decide
  rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  have h0 : GoldilocksExt5.zero.add
      ((#[GoldilocksExt5.one] ++ Array.replicate 19 GoldilocksExt5.zero)[0]!.mul nvTargetsR1[0]!) =
      GoldilocksExt5.one := by decide
  rw [h0, hstep 19 le_rfl]

private theorem zbp_claim0_one :
    forIn (m := Option) [0:(#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
        (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size] GoldilocksExt5.one (fun i acc =>
      pure (ForInStep.yield (acc.add ((powersExt5 GoldilocksExt5.zero
        ((#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)]).size + 1))[1 + i]!.mul
        (#[(GoldilocksExt5.zero, GoldilocksExt5.zero),
          (GoldilocksExt5.zero, GoldilocksExt5.zero)])[i]!.2)))) = some GoldilocksExt5.one := by
  rw [option_forIn_range_yield_eq_foldl]; decide

private theorem zbp_verifyTransparentMultiWith_emptyH (p : WhirParams)
    (hMode : p.mode = .transparent) (hCols : p.numCols = 20) (hK3 : p.foldingFactor = 3)
    (hOod2 : p.oodSamples = 2) (hR2 : 2 ≤ p.numRounds) (hShape : p.shapeValid = true)
    (hQpowPos : 0 < p.queryPowBits) :
    let evalPt := Array.replicate p.logNumRows GoldilocksExt5.zero
    let proof := zeroBodyProof .transparent (zbpBodyLen p)
    proofRoot0 proof = some V7Challenger.zeroDigest ∧
    verifyTransparentMultiWith emptyH p evalPt nvTargetsR1 proof = true := by
  intro evalPt proof
  set bodyLen := zbpBodyLen p
  have hBodyGe : 144 ≤ bodyLen := by
    unfold bodyLen zbpBodyLen; simp [hMode]; omega
  have hrRoot := zeroBodyProof_readFrontDigest64 .transparent bodyLen
    (f := 4) (b := 4 + bodyLen) (by omega) (by omega) le_rfl
  refine ⟨by unfold proofRoot0; rw [zeroBodyProof_size, hrRoot]; rfl, ?_⟩
  have hch0 : initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1 =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } :=
    initWhirChallengerMultiWith_of_hash (emptyH_hashBytes .whirTranscriptInit _)
      (emptyH_hashBytes .whirAbsorb _) rfl rfl
  have hobs0 : (initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
      V7Challenger.zeroDigest =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
    rw [hch0]; unfold V7Challenger.observeDigest64 V7Challenger.observeBytes; simp [digest64Bytes]
  have hfl1 := chFlushWith_emptyH
    (c :=
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64Bytes V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 })
    rfl rfl (by rw [digest64Bytes_size]; decide)
  obtain ⟨ch2, hbg0, hzch2, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl1.2
  have hbg : sampleChallengeExt5With emptyH
      ((initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
        V7Challenger.zeroDigest) = some (ch2, GoldilocksExt5.zero) := by
    rw [hobs0, sampleChallengeExt5With_eq_flush]; exact hbg0
  obtain ⟨ch3, hoods0, hch3a, hch3s, hch3p⟩ :=
    zbp_readOod .transparent bodyLen (f := 68) (b := 4 + bodyLen) (by decide) (by omega) le_rfl hzch2
  have hfl2 := chFlushWith_emptyH hch3a hch3s (by rw [hch3p, digest64PairBytes_size]; decide)
  obtain ⟨ch4, hcomb0, hzch4, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl2.2
  have hcomb : sampleChallengeExt5With emptyH ch3 = some (ch4, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush]; exact hcomb0
  have hcore := zbp_verifyWhirCoreWith_emptyH p ch4 hzch4 hCols hK3 hOod2 hR2 hShape hQpowPos
  simp only [hMode, WhirParams.activeParams, show (WhirMode.transparent == .zk) = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at hcore
  unfold verifyTransparentMultiWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  have hg : (p.mode != .transparent || !p.shapeValid ||
      evalPt.size != p.logNumRows || nvTargetsR1.size != p.numCols) = false := by
    simp [hMode, hShape, evalPt, nvTargetsR1, hCols]
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, zeroBodyProof_init, Option.bind_some,
    show (WhirMode.transparent != WhirMode.transparent) = false from rfl,
    ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hrRoot, Option.bind_some,
    Option.bind_eq_bind, hbg, Option.bind_some, Option.bind_eq_bind, zbp_batchedTarget_one,
    Option.bind_some, Option.bind_eq_bind, hOod2, hoods0, Option.bind_some,
    Option.bind_eq_bind, hcomb, Option.bind_some, zbp_claim0_one, Option.bind_some,
    hcore, Bool.not_true, ite_eq_right Bool.false_ne_true]

private theorem zbp_verifyZkMultiWith_emptyH (p : WhirParams)
    (hMode : p.mode = .zk) (hSalt : p.zkSaltBytes = 64) (hCols : p.numCols = 20)
    (hK3 : p.foldingFactor = 3) (hOod2 : p.oodSamples = 2) (hR2 : 2 ≤ p.numRounds)
    (hShape : p.shapeValid = true) (hQpowPos : 0 < p.queryPowBits) :
    let evalPt := Array.replicate p.logNumRows GoldilocksExt5.zero
    let proof := zeroBodyProof .zk (zbpBodyLen p)
    proofRoot0 proof = some V7Challenger.zeroDigest ∧
    verifyZkMultiWith emptyH p evalPt nvTargetsR1 proof = true := by
  intro evalPt proof
  set bodyLen := zbpBodyLen p
  have hBodyGe : 184 ≤ bodyLen := by
    unfold bodyLen zbpBodyLen; simp [hMode]; omega
  have hrRoot := zeroBodyProof_readFrontDigest64 .zk bodyLen
    (f := 4) (b := 4 + bodyLen) (by omega) (by omega) le_rfl
  have hrMask := zeroBodyProof_readFrontExt5 .zk bodyLen
    (f := 68) (b := 4 + bodyLen) (by omega) (by omega) le_rfl
  refine ⟨by unfold proofRoot0; rw [zeroBodyProof_size, hrRoot]; rfl, ?_⟩
  have hch0 : initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1 =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0, pending := ByteArray.empty,
        squeezeCtr := 0, outWords := #[], outPos := 8 } :=
    initWhirChallengerMultiWith_of_hash (emptyH_hashBytes .whirTranscriptInit _)
      (emptyH_hashBytes .whirAbsorb _) rfl rfl
  have hobs2 : observeTaggedWith emptyH
      ((initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
        V7Challenger.zeroDigest)
      .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero) =
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 } := by
    rw [hch0]
    unfold observeTaggedWith V7Challenger.observeDigest64 V7Challenger.observeBytes
    rw [emptyH_hashBytes]; simp [digest64PairBytes]
  have hfl1 := chFlushWith_emptyH
    (c :=
      { absorbDomain := .whirAbsorb, squeezeDomain := .whirSqueeze,
        state := V7Challenger.zeroDigest, round := 0,
        pending := digest64PairBytes V7Challenger.zeroDigest V7Challenger.zeroDigest,
        squeezeCtr := 0, outWords := #[], outPos := 8 })
    rfl rfl (by rw [digest64PairBytes_size]; decide)
  obtain ⟨ch3, hrho0, hzch3, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl1.2
  have hrho : sampleChallengeExt5With emptyH
      (observeTaggedWith emptyH
        ((initWhirChallengerMultiWith emptyH p evalPt nvTargetsR1).observeDigest64
          V7Challenger.zeroDigest)
        .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty GoldilocksExt5.zero)) =
      some (ch3, GoldilocksExt5.zero) := by
    rw [hobs2, sampleChallengeExt5With_eq_flush]; exact hrho0
  obtain ⟨ch4, hgam, hzch4, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hzch3
  obtain ⟨ch5, hoods0, hch5a, hch5s, hch5p⟩ :=
    zbp_readOod .zk bodyLen (f := 108) (b := 4 + bodyLen) (by decide) (by omega) le_rfl hzch4
  have hfl2 := chFlushWith_emptyH hch5a hch5s (by rw [hch5p, digest64PairBytes_size]; decide)
  obtain ⟨ch6, hcomb0, hzch6, _, _⟩ := sampleChallengeExt5With_of_zeroSqueeze hfl2.2
  have hcomb : sampleChallengeExt5With emptyH ch5 = some (ch6, GoldilocksExt5.zero) := by
    rw [sampleChallengeExt5With_eq_flush]; exact hcomb0
  have hcore := zbp_verifyWhirCoreWith_emptyH p ch6 hzch6 hCols hK3 hOod2 hR2 hShape hQpowPos
  simp only [hMode, WhirParams.activeParams, beq_self_eq_true, ↓reduceIte] at hcore
  have hExtPt : evalPt.push GoldilocksExt5.zero =
      Array.replicate p.zkExtParams.logNumRows GoldilocksExt5.zero := by
    simpa [evalPt, WhirParams.zkExtParams] using array_replicate_push p.logNumRows GoldilocksExt5.zero
  have hBlind1 : GoldilocksExt5.one.add (GoldilocksExt5.zero.mul GoldilocksExt5.zero) =
      GoldilocksExt5.one := by decide
  unfold verifyZkMultiWith
  rw [Option.isSome_iff_exists]; refine ⟨(), ?_⟩
  have hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      evalPt.size != p.logNumRows || nvTargetsR1.size != p.numCols) = false := by
    simp [hMode, hSalt, hShape, evalPt, nvTargetsR1, hCols]
  dsimp only
  rw [hg, ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, zeroBodyProof_init, Option.bind_some,
    show (WhirMode.zk != WhirMode.zk) = false from rfl,
    ite_eq_right Bool.false_ne_true, Option.bind_eq_bind, hrRoot, Option.bind_some,
    Option.bind_eq_bind, hrMask, Option.bind_some,
    Option.bind_eq_bind, hrho, Option.bind_some, Option.bind_eq_bind, hgam, Option.bind_some,
    Option.bind_eq_bind, zbp_batchedTarget_one, Option.bind_some, hBlind1,
    Option.bind_eq_bind, hOod2, hoods0, Option.bind_some]
  dsimp only
  rw [hcomb, Option.bind_some, zbp_claim0_one, Option.bind_some,
    hExtPt, hcore, Bool.not_true, ite_eq_right Bool.false_ne_true]

/-! ## 2. Generic Non-Opening Lemmas & Constructive Non-Vacuity Witnesses -/

private theorem emptyDB_noValidOpeningTransparent (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (hl0 : 0 < p.roundLeaves 0) (hdle : rc0.cert.d ≤ rc0.cert.thrLo) :
    ¬ ExistsValidWhirOpeningTransparent emptyDB p rc0
        (Array.replicate p.logNumRows GoldilocksExt5.zero) nvTargetsR1 V7Challenger.zeroDigest := by
  have hw0 : ∀ x, dbExtractTransCols emptyDB p V7Challenger.zeroDigest 0 x = 0 := fun x =>
    dbExtractBaseCol_eq_zero_of_leaves x fun idx => Or.inl (by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none (emptyDB_preimage_none _)
        (p.roundLeaves 0) _ hl0, Option.bind_none])
  rintro ⟨v, hvDeg, ⟨B, _, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < rc0.cert.d := by
      have hd := hvDeg 0; rw [Polynomial.degree_eq_natDegree hne] at hd; exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, hw0 x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable p.logNumRows (0 : Fp5Model[X]))
      (arrayToFinExt5 p.logNumRows (Array.replicate p.logNumRows GoldilocksExt5.zero)) = 0 := by
    unfold Multilinear.mleEval polyTable; simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargetsR1[0]! = (1 : Fp5Model) := by
    have : nvTargetsR1[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

private theorem emptyDB_noValidOpeningZk (p : WhirParams) (rc0 : WhirMCA.WhirRoundCert)
    (hl0 : 0 < p.zkExtParams.roundLeaves 0) (hdle : rc0.cert.d ≤ rc0.cert.thrLo) :
    ¬ ExistsValidWhirOpeningZk emptyDB p rc0
        (Array.replicate p.logNumRows GoldilocksExt5.zero) nvTargetsR1 V7Challenger.zeroDigest := by
  have hw0 : ∀ x, dbExtractZkCols emptyDB p V7Challenger.zeroDigest 0 x = 0 := fun x =>
    dbExtractBaseCol_eq_zero_of_leaves x fun idx => Or.inl (by
      unfold dbExtractMerkleLeaf
      rw [dbExtractMerkleNode_none_of_preimage_none (emptyDB_preimage_none _)
        (p.zkExtParams.roundLeaves 0) _ hl0, Option.bind_none])
  rintro ⟨v, hvDeg, ⟨B, _, hBcard, hBag⟩, hvEval⟩
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hdeg : (v 0).natDegree < rc0.cert.d := by
      have hd := hvDeg 0; rw [Polynomial.degree_eq_natDegree hne] at hd; exact_mod_cast hd
    have hroots : B ⊆ (v 0).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← hBag 0 x hx, hw0 x]
    have hle : B.card ≤ (v 0).natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have hev := hvEval 0
  rw [hv0] at hev
  have h0mle : Multilinear.mleEval (polyTable (p.logNumRows + 1) (0 : Fp5Model[X]))
      (fun i : Fin (p.logNumRows + 1) =>
        if i.val < p.logNumRows then
          GoldilocksExt5.toModel (Array.replicate p.logNumRows GoldilocksExt5.zero)[i.val]!
        else 0) = 0 := by
    unfold Multilinear.mleEval polyTable; simp
  rw [h0mle] at hev
  simp only [Fin.val_zero] at hev
  have h1 : GoldilocksExt5.toModel nvTargetsR1[0]! = (1 : Fp5Model) := by
    have : nvTargetsR1[0]! = GoldilocksExt5.one := rfl
    rw [this]; exact GoldilocksExt5.toModel_one
  rw [h1] at hev
  exact zero_ne_one hev

/-- **Constructive ZK Non-Vacuity Witness (`whirForgeZk_nonvacuous`, `v7JZkCtx`, `R = 4`, `F9 05`):**
Exhibits concrete collision-free `(evalPointArr, targetsArr, proof, D)` at locked MSB-blinded
`v7JParams .zk` (`F9 05 00 06`, `maskTarget → ρ → γ`, `64 B` leaf salts, `qpow = 28`) satisfying
`¬ DbHasCollision whirObs D ∧ WhirForgeZk`. -/
theorem whirForgeZk_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeZk (v7JZkCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyZkMultiWith_emptyH (Cryptix.CertiWHIR.v7JParams .zk)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningZk (Cryptix.CertiWHIR.v7JParams .zk) v7JZkRound0
    (by decide) (by decide)
  exact ⟨Array.replicate 20 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .zk (zbpBodyLen (Cryptix.CertiWHIR.v7JParams .zk)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1, by rw [← emptyH_eq]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `v7-J` ZK Non-Vacuity Witness
(`whirForgeZkGen_hop4V7J_nonvacuous`, `hop4V7JZkCtx`, `R = 5`, `F9 05`, `qpow = 32`):**
Exercises the full `verifyZkMultiWith (whirOracleOfDbFor 5 D)` pipeline (`F9 05 00 06`,
`maskTarget → ρ → γ`, MSB blinding `m_ext = 23, fln_ext = 8`, `64 B` leaf salts across all 5 rounds)
on collision-free `D = emptyDB` with `¬ ExistsValidWhirOpeningZk`. -/
theorem whirForgeZkGen_hop4V7J_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeZkGen (hop4V7JZkCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyZkMultiWith_emptyH (Cryptix.CertiWHIR.hop4V7JParams .zk)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningZk (Cryptix.CertiWHIR.hop4V7JParams .zk)
    ((hop4V7JZkCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 22 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .zk (zbpBodyLen (Cryptix.CertiWHIR.hop4V7JParams .zk)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `CDHZ25` ZK Non-Vacuity Witness
(`whirForgeZkGen_hop4Cdhz25_nonvacuous`, `hop4Cdhz25ZkCtx`, `R = 5`, `F9 05`, `qpow = 34`):**
Exercises the full `verifyZkMultiWith (whirOracleOfDbFor 5 D)` pipeline at locked `qpow = 34`
(`maskTarget → ρ → γ`, MSB blinding `m_ext = 23, fln_ext = 8`, `64 B` leaf salts) on collision-free
`D = emptyDB` with `¬ ExistsValidWhirOpeningZk`. -/
theorem whirForgeZkGen_hop4Cdhz25_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeZkGen (hop4Cdhz25ZkCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyZkMultiWith_emptyH (Cryptix.CertiWHIR.hop4Cdhz25Params .zk)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningZk (Cryptix.CertiWHIR.hop4Cdhz25Params .zk)
    ((hop4Cdhz25ZkCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 22 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .zk (zbpBodyLen (Cryptix.CertiWHIR.hop4Cdhz25Params .zk)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `v7-J` Transparent Non-Vacuity Witness
(`whirForgeTransparentGen_hop4V7J_nonvacuous`, `hop4V7JTransCtx`, `R = 5`, `F9 04`):**
Exercises `verifyTransparentMultiWith (whirOracleOfDbFor 5 D)` at locked `Hop 4` transparent
(`R = 5`, `m = 22, fln = 7, qpow = 28`) on collision-free `D = emptyDB` with
`¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparentGen_hop4V7J_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparentGen (hop4V7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyTransparentMultiWith_emptyH (Cryptix.CertiWHIR.hop4V7JParams .transparent)
    rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningTransparent (Cryptix.CertiWHIR.hop4V7JParams .transparent)
    ((hop4V7JTransCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 22 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .transparent (zbpBodyLen (Cryptix.CertiWHIR.hop4V7JParams .transparent)),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 3` `v7-J` `S ≤ 8` Transparent Non-Vacuity Witness
(`whirForgeTransparentGen_hop3V7J8Sh_nonvacuous`, `hop3V7J8ShCtx`, `R = 6`, `F9 04`):**
Exercises `verifyTransparentMultiWith (whirOracleOfDbFor 6 D)` at locked `Hop 3` general tier
(`R = 6`, `m = 27, fln = 9, d0 = 32, qpow = 28`) on collision-free `D = emptyDB` with
`¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparentGen_hop3V7J8Sh_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparentGen (hop3V7J8ShCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyTransparentMultiWith_emptyH Cryptix.CertiWHIR.hop3V7J8ShParams
    rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningTransparent Cryptix.CertiWHIR.hop3V7J8ShParams
    ((hop3V7J8ShCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 27 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .transparent (zbpBodyLen Cryptix.CertiWHIR.hop3V7J8ShParams),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/-- **Constructive Option D2 `Hop 4` `v7-J` `m = 24` Transparent Non-Vacuity Witness
(`whirForgeTransparentGen_hop4V7JM24_nonvacuous`, `hop4V7JM24TransCtx`, `R = 5`, `F9 04`, `qpow = 32`):**
Exercises `verifyTransparentMultiWith (whirOracleOfDbFor 5 D)` at locked Path I `m = 24, b0 = 8,
fln = 9, d0 = 32, qpow = 32` on collision-free `D = emptyDB` with
`¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparentGen_hop4V7JM24_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparentGen (hop4V7JM24TransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) := by
  have hacc := zbp_verifyTransparentMultiWith_emptyH Cryptix.CertiWHIR.hop4V7JM24TransParams
    rfl rfl rfl rfl (by decide) (by decide) (by decide)
  have hno := emptyDB_noValidOpeningTransparent Cryptix.CertiWHIR.hop4V7JM24TransParams
    ((hop4V7JM24TransCtx #[] #[]).rcAt 0) (by decide) (by decide)
  exact ⟨Array.replicate 24 GoldilocksExt5.zero, nvTargetsR1,
    zeroBodyProof .transparent (zbpBodyLen Cryptix.CertiWHIR.hop4V7JM24TransParams),
    emptyDB, emptyDB_noCollision, fun _ =>
      ⟨V7Challenger.zeroDigest, hacc.1,
        by rw [whirOracleOfDbFor_emptyDB_eq_emptyH]; exact hacc.2, hno⟩⟩

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZk_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZk_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4V7J_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4V7J_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4Cdhz25_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZkGen_hop4Cdhz25_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7J_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7J_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop3V7J8Sh_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop3V7J8Sh_nonvacuous

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7JM24_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeTransparentGen_hop4V7JM24_nonvacuous

end Cryptix.CertiWHIR.Qrom
