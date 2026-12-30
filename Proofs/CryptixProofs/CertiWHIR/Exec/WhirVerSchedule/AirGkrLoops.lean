import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.AirFrame

/-!
# Generic `Option`-`forIn` Bridges & Phase 2b (`4`-Ary GKR LogUp, `AirGkr`)

Provides:
1. Reusable `pushExt5Slice` and `Option`-monad `forIn` lemmas (`forIn_stdRange_option`,
   `forIn_array_option`, `forIn_range_readFrontExt5`, `forIn_range_sampleExt5`,
   `forIn_range_recvSc`) shared by `AirGkr`, `AirSection`, `WhirRound`, and `WhirBody`.
2. Flat slice peeling (`Phase2bSlices`, `peel_phase2b`) of `emitPhase2b` (`177` instructions).
3. Modular sub-specifications for every inner loop and gate of Phase 2b (`phase2b_scLoop`,
   `phase2b_rdChLoop`, `phase2b_cpLoop`, `phase2b_gate4Ary`, `phase2b_gate2Ary`,
   `phase2b_layerStep`, `phase2b_pushDag`) and the combined theorem `phase2b_spec` matching
   `verifyGkrLogupTransparentWith blake2bWhirOracle (sp.p.logNumRows + 2)`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Reusable `pushExt5Slice` & `Option`-`forIn` Bridges -/

/-- Canonical byte serialization of an `Array GoldilocksExt5` (`40 * xs.size` bytes). -/
def pushExt5Slice (xs : Array GoldilocksExt5) : ByteArray :=
  xs.foldl (fun acc x => x.pushBytes acc) ByteArray.empty

theorem pushExt5Slice_empty : pushExt5Slice #[] = ByteArray.empty := rfl

theorem pushExt5Slice_push (xs : Array GoldilocksExt5) (x : GoldilocksExt5) :
    pushExt5Slice (xs.push x) = pushExt5Slice xs ++ x.pushBytes ByteArray.empty := by
  unfold pushExt5Slice
  rw [Array.foldl_push, pushBytes_ext5_eq_append, pushBytes_ext5_eq_append ByteArray.empty]
  simp only [byteArray_empty_append, ByteArray.append_assoc]

theorem array_ind {α : Type} {P : Array α → Prop} (h0 : P #[])
    (hpush : ∀ (xs : Array α) (x : α), P xs → P (xs.push x)) (xs : Array α) : P xs := by
  rcases xs with ⟨l⟩
  induction l using List.reverseRecOn with
  | nil => exact h0
  | append_singleton xs x ih =>
    have h : Array.mk (xs ++ [x]) = (Array.mk xs).push x := by simp
    rw [h]; exact hpush _ _ ih

theorem array_extract_zero_size {α : Type} (xs : Array α) : xs.extract 0 xs.size = xs := by
  apply Array.ext
  · simp
  · intro i hi1 _; simp

theorem list_range'_zero (n : Nat) : List.range' 0 n 1 = List.range n := by
  apply List.ext_getElem <;> simp

theorem forIn_stdRange_eq_range' {α : Type} (n : Nat) (init : α)
    (f : Nat → α → Option (ForInStep α)) :
    forIn (m := Option) [0:n] init f = forIn (m := Option) (List.range' 0 n 1) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n; omega
  rw [hsz]

theorem forIn_range'_shift {α : Type} (f : α → Option (ForInStep α)) :
    ∀ (m start : Nat) (init : α),
      forIn (m := Option) (List.range' start m 1) init (fun _ st => f st) =
      forIn (m := Option) (List.range' 0 m 1) init (fun _ st => f st)
  | 0, _, _ => by simp
  | m + 1, start, init => by
    rw [List.range'_succ, List.range'_succ, List.forIn_cons, List.forIn_cons]
    cases f init with
    | none => rfl
    | some step =>
      cases step with
      | done a => rfl
      | yield a =>
        exact (forIn_range'_shift f m (start + 1) a).trans (forIn_range'_shift f m 1 a).symm

theorem array_append_cons_eq_push_append {α : Type} (xs ys : Array α) (x : α) :
    xs ++ (#[x] ++ ys) = xs.push x ++ ys := by
  rw [← Array.append_assoc]; simp

theorem option_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

theorem option_pure_bind {α β : Type} (a : α) (f : α → Option β) :
    (pure a >>= f) = f a := rfl

theorem ext5_sub_self_c0 (x : GoldilocksExt5) : (x.sub x).c0 = Goldilocks.ofNat 0 := by
  rw [(ext5_sub_eq_zero_iff x x).mpr rfl]; rfl

theorem ext5_eq_of_sub_eq_zero {a b : GoldilocksExt5}
    (h : a.sub b = GoldilocksExt5.zero) : a = b :=
  (ext5_sub_eq_zero_iff a b).mp h

theorem gl_sub_ofNat_ne_zero {a b : Nat} (ha : a < Goldilocks.order)
    (hb : b < Goldilocks.order) (hne : a ≠ b) :
    (Goldilocks.ofNat a).sub (Goldilocks.ofNat b) ≠ Goldilocks.ofNat 0 :=
  (gl_sub_eq_zero_iff _ _).not.mpr (gl_ofNat_ne_of_ne ha hb hne)

theorem fsmRegSel_regA1 (s : FsmState) : fsmRegSel s regA1 = s.a1 := rfl

theorem iStoreIdxFrom_len (base idxReg valReg : Nat) :
    (iStoreIdxFrom base idxReg valReg).length = 3 := rfl

theorem iIncMemTo_len (addr target : Nat) :
    (iIncMemTo addr target).length = 2 := rfl

theorem pushExt5Slice_size (xs : Array GoldilocksExt5) :
    (pushExt5Slice xs).size = 40 * xs.size := by
  refine array_ind (P := fun xs => (pushExt5Slice xs).size = 40 * xs.size) ?_ ?_ xs
  · simp [pushExt5Slice]
  · intro xs x ih
    rw [pushExt5Slice_push, ByteArray.size_append, ih, pushBytes_ext5_size,
      ByteArray.size_empty, Array.size_push]
    omega

theorem pushExt5Slice_append (xs ys : Array GoldilocksExt5) :
    pushExt5Slice (xs ++ ys) = pushExt5Slice xs ++ pushExt5Slice ys := by
  refine array_ind (P := fun ys => pushExt5Slice (xs ++ ys) = pushExt5Slice xs ++ pushExt5Slice ys) ?_ ?_ ys
  · simp [pushExt5Slice]
  · intro ys y ih
    rw [← Array.push_append, pushExt5Slice_push, pushExt5Slice_push, ih, ByteArray.append_assoc]

theorem forIn_range'_option {α : Type} {f : Nat → α → Option (ForInStep α)}
    {P : Nat → α → Prop} :
    ∀ (len start : Nat) (init : α),
      P 0 init →
      (∀ k < len, ∀ a, P k a → ∃ a', f (start + k) a = some (.yield a') ∧ P (k + 1) a') →
      ∃ aFin, forIn (m := Option) (List.range' start len 1) init f = some aFin ∧ P len aFin
  | 0, _, init, h0, _ => ⟨init, by simp, h0⟩
  | len + 1, start, init, h0, hstep => by
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨a1, hf1, hP1⟩ := hstep 0 (by omega) init h0
    rw [Nat.add_zero] at hf1
    simp only [hf1]
    obtain ⟨aFin, hfin, hPfin⟩ :=
      forIn_range'_option (P := fun k a => P (k + 1) a) len (start + 1) a1 hP1
        (fun k hk a hPa => by
          have h := hstep (k + 1) (by omega) a hPa
          rwa [show start + (k + 1) = start + 1 + k by omega] at h)
    exact ⟨aFin, hfin, hPfin⟩

theorem forIn_stdRange_option {α : Type} {f : Nat → α → Option (ForInStep α)}
    {n : Nat} {init : α} {P : Nat → α → Prop}
    (h0 : P 0 init)
    (hstep : ∀ k < n, ∀ a, P k a → ∃ a', f k a = some (.yield a') ∧ P (k + 1) a') :
    ∃ aFin, forIn (m := Option) [0:n] init f = some aFin ∧ P n aFin := by
  rw [forIn_stdRange_eq_range']
  exact forIn_range'_option n 0 init h0 (fun k hk a hPa => by simpa using hstep k hk a hPa)

theorem forIn_list_option {β α : Type} {f : β → α → Option (ForInStep α)} :
    ∀ (l : List β) (init : α) (P : Nat → α → Prop),
      P 0 init →
      (∀ k (hk : k < l.length) a, P k a → ∃ a', f (l[k]'hk) a = some (.yield a') ∧ P (k + 1) a') →
      ∃ aFin, forIn (m := Option) l init f = some aFin ∧ P l.length aFin
  | [], init, _, h0, _ => ⟨init, by simp, h0⟩
  | x :: xs, init, P, h0, hstep => by
    rw [List.forIn_cons]
    obtain ⟨a1, hf1, hP1⟩ := hstep 0 (by simp) init h0
    simp only [List.getElem_cons_zero] at hf1
    simp only [hf1]
    obtain ⟨aFin, hfin, hPfin⟩ :=
      forIn_list_option xs a1 (fun k a => P (k + 1) a) hP1
        (fun k hk a hPa => by
          have h := hstep (k + 1) (by simp; omega) a hPa
          simpa only [List.getElem_cons_succ] using h)
    exact ⟨aFin, hfin, by simpa using hPfin⟩

theorem forIn_array_option {β α : Type} {xs : Array β} {f : β → α → Option (ForInStep α)}
    {init : α} {P : Nat → α → Prop}
    (h0 : P 0 init)
    (hstep : ∀ k (hk : k < xs.size) a, P k a → ∃ a', f (xs[k]'hk) a = some (.yield a') ∧ P (k + 1) a') :
    ∃ aFin, forIn (m := Option) xs init f = some aFin ∧ P xs.size aFin := by
  rw [← Array.forIn_toList]
  simpa using forIn_list_option xs.toList init P h0
    (fun k hk a hPa => hstep k (by simpa using hk) a hPa)

/-- Reading `xs.size` `GoldilocksExt5` elements from a `TwoCursor` holding `pushExt5Slice xs ++ rest`. -/
theorem forIn_range_readFrontExt5 {n : Nat} (xs : Array GoldilocksExt5) (hsz : xs.size = n)
    (cur : TwoCursor) (rest : ByteArray) (acc0 : Array GoldilocksExt5)
    (hfront : HasFrontPrefix cur (pushExt5Slice xs ++ rest)) :
    forIn (m := Option) [0:n] (cur, acc0)
      (fun _ st => do
        let (c', v) ← st.1.readFrontExt5
        pure (.yield (c', st.2.push v))) =
      some ({ cur with front := cur.front + 40 * n }, acc0 ++ xs) ∧
    HasFrontPrefix { cur with front := cur.front + 40 * n } rest := by
  have hP : ∀ k (hk : k ≤ n),
      pushExt5Slice xs = pushExt5Slice (xs.extract 0 k) ++ pushExt5Slice (xs.extract k n) := by
    intro k hk
    rw [← pushExt5Slice_append]
    congr 1; apply Array.ext
    · simp only [Array.size_append, Array.size_extract, hsz]; omega
    · intro i hi1 hi2
      simp only [Array.getElem_append, Array.size_extract, hsz, Nat.sub_zero,
        Nat.min_eq_left hk]
      by_cases hik : i < k
      · simp only [hik, ↓reduceDIte, Array.getElem_extract, Nat.zero_add]
      · simp only [hik, ↓reduceDIte, Array.getElem_extract]
        congr 1; omega
  obtain ⟨stFin, hfor, hstFin⟩ :=
    forIn_stdRange_option (n := n) (init := (cur, acc0))
      (f := fun _ st => do
        let (c', v) ← st.1.readFrontExt5
        pure (.yield (c', st.2.push v)))
      (P := fun k st =>
        st = ({ cur with front := cur.front + 40 * k }, acc0 ++ xs.extract 0 k) ∧
        HasFrontPrefix st.1 (pushExt5Slice (xs.extract k n) ++ rest))
      ⟨by simp, by
        have h0 : xs.extract 0 n = xs := by rw [← hsz, array_extract_zero_size]
        simpa [h0] using hfront⟩
      (fun k hk st ⟨hstEq, hfr⟩ => by
        subst hstEq
        have hsplit : xs.extract k n = #[xs[k]'(by omega)] ++ xs.extract (k + 1) n := by
          apply Array.ext
          · simp only [Array.size_append, Array.size_extract, Array.size_singleton, hsz]; omega
          · intro i hi1 hi2
            simp only [Array.getElem_extract, Array.getElem_append, Array.size_singleton]
            cases i with
            | zero => simp
            | succ i' =>
              simp only [show ¬(i' + 1 < 1) by omega, ↓reduceDIte]
              congr 1; omega
        have hfr' : HasFrontPrefix { cur with front := cur.front + 40 * k }
            ((xs[k]'(by omega)).pushBytes ByteArray.empty ++ (pushExt5Slice (xs.extract (k + 1) n) ++ rest)) := by
          rw [hsplit, pushExt5Slice_append, ByteArray.append_assoc] at hfr
          simpa [pushExt5Slice] using hfr
        obtain ⟨hrd, hfr2⟩ := readFrontExt5_of_hasFrontPrefix hfr'
        refine ⟨({ cur with front := cur.front + 40 * (k + 1) }, acc0 ++ xs.extract 0 (k + 1)), ?_, ?_, ?_⟩
        · dsimp only; rw [hrd, option_bind_some]
          simp only [pure, Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq]
          refine ⟨by congr 1, ?_⟩
          rw [Array.push_append]; congr 1
          apply Array.ext
          · simp only [Array.size_push, Array.size_extract, hsz]; omega
          · intro i hi1 hi2
            simp only [Array.getElem_push, Array.size_extract, hsz, Nat.sub_zero, Nat.min_eq_left (by omega : k ≤ n)]
            by_cases hik : i < k
            · simp only [hik, ↓reduceDIte, Array.getElem_extract]
            · have hiEq : i = k := by simp only [Array.size_extract, hsz] at hi2; omega
              subst hiEq; simp only [Nat.lt_irrefl, ↓reduceDIte, Array.getElem_extract, Nat.zero_add]
        · rfl
        · simpa [show cur.front + 40 * k + 40 = cur.front + 40 * (k + 1) by omega] using hfr2)
  rcases hstFin with ⟨hstEq, hfrFin⟩
  have hfull : xs.extract 0 n = xs := by rw [← hsz, array_extract_zero_size]
  have hempty : xs.extract n n = #[] := by apply Array.ext <;> simp
  rw [hstEq, hfull] at hfor
  rw [hstEq, hempty, pushExt5Slice_empty, byteArray_empty_append] at hfrFin
  exact ⟨hfor, hfrFin⟩

/-- Sampling `n` challenges from `V7Challenger` via `for _ in [0:n]`. -/
theorem forIn_range_sampleExt5 {n : Nat} {chAt : Nat → V7Challenger} {xs : Array GoldilocksExt5}
    (hsz : xs.size = n)
    (hstep : ∀ k (hk : k < n),
      sampleChallengeExt5With blake2bWhirOracle (chAt k) = some (chAt (k + 1), xs[k]'(by omega))) :
    forIn (m := Option) [0:n] (chAt 0, Array.mkEmpty n)
      (fun _ st => do
        let (t', v) ← sampleChallengeExt5With blake2bWhirOracle st.1
        pure (.yield (t', st.2.push v))) =
      some (chAt n, xs) := by
  obtain ⟨stFin, hfor, hstEq⟩ :=
    forIn_stdRange_option (n := n) (init := (chAt 0, Array.mkEmpty n))
      (f := fun _ st => do
        let (t', v) ← sampleChallengeExt5With blake2bWhirOracle st.1
        pure (.yield (t', st.2.push v)))
      (P := fun k st => st = (chAt k, xs.extract 0 k))
      (by simp)
      (fun k hk st hst => by
        subst hst
        refine ⟨(chAt (k + 1), xs.extract 0 (k + 1)), ?_, rfl⟩
        dsimp only; rw [hstep k hk, option_bind_some]
        simp only [pure, Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq, true_and]
        apply Array.ext
        · simp only [Array.size_push, Array.size_extract, hsz]; omega
        · intro i hi1 hi2
          simp only [Array.getElem_push, Array.size_extract, hsz, Nat.sub_zero, Nat.min_eq_left (by omega : k ≤ n)]
          by_cases hik : i < k
          · simp only [hik, ↓reduceDIte, Array.getElem_extract]
          · have hiEq : i = k := by simp only [Array.size_extract, hsz] at hi2; omega
            subst hiEq; simp only [Nat.lt_irrefl, ↓reduceDIte, Array.getElem_extract, Nat.zero_add])
  have hfull : xs.extract 0 n = xs := by rw [← hsz, array_extract_zero_size]
  rw [hstEq, hfull] at hfor
  exact hfor

/-- Running `n` sumcheck rounds via `for _ in [0:n] do recvSumcheckPolyWith`. -/
theorem forIn_range_recvSc {deg n : Nat}
    {bsAt : Nat → ByteArray} {chAt : Nat → V7Challenger} {clAt : Nat → GoldilocksExt5}
    {alphas : Array GoldilocksExt5} (hsz : alphas.size = n)
    (hstep : ∀ k (hk : k < n) (cur : TwoCursor) (rest : ByteArray),
      HasFrontPrefix cur (bsAt k ++ rest) →
      recvSumcheckPolyWith blake2bWhirOracle deg (clAt k) cur (chAt k) =
        some ({ cur with front := cur.front + (bsAt k).size }, chAt (k + 1), alphas[k]'(by omega), clAt (k + 1)) ∧
      HasFrontPrefix { cur with front := cur.front + (bsAt k).size } rest)
    (cur : TwoCursor) (rest : ByteArray) :
    let allBs := (List.range n).foldl (fun acc k => acc ++ bsAt k) ByteArray.empty
    HasFrontPrefix cur (allBs ++ rest) →
    forIn (m := Option) [0:n] (cur, chAt 0, clAt 0, Array.mkEmpty n)
      (fun _ st => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
        pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
      some ({ cur with front := cur.front + allBs.size }, chAt n, clAt n, alphas) ∧
    HasFrontPrefix { cur with front := cur.front + allBs.size } rest := by
  intro allBs hfront
  let prefBs : Nat → ByteArray := fun k => (List.range k).foldl (fun acc j => acc ++ bsAt j) ByteArray.empty
  let suffBs : Nat → ByteArray := fun k => (List.range' k (n - k) 1).foldl (fun acc j => acc ++ bsAt j) ByteArray.empty
  have hfold_append : ∀ (l : List Nat) (init : ByteArray),
      l.foldl (fun acc j => acc ++ bsAt j) init = init ++ l.foldl (fun acc j => acc ++ bsAt j) ByteArray.empty := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, byteArray_empty_append]
      rw [ih (init ++ bsAt x), ih (bsAt x), ByteArray.append_assoc]
  have hsuff0 : suffBs 0 = allBs := by
    dsimp only [suffBs, allBs]; rw [Nat.sub_zero, list_range'_zero]
  have hsuffN : suffBs n = ByteArray.empty := by
    dsimp only [suffBs]; simp
  have hsuffStep : ∀ k < n, suffBs k = bsAt k ++ suffBs (k + 1) := by
    intro k hk
    dsimp only [suffBs]
    rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ, List.foldl_cons,
      byteArray_empty_append, hfold_append]
  have hprefStep : ∀ k, (prefBs (k + 1)).size = (prefBs k).size + (bsAt k).size := by
    intro k; dsimp only [prefBs]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ByteArray.size_append]
  obtain ⟨stFin, hfor, hstFin⟩ :=
    forIn_stdRange_option (n := n) (init := (cur, chAt 0, clAt 0, Array.mkEmpty n))
      (f := fun _ st => do
        let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
        pure (.yield (c', t', nextClaim, st.2.2.2.push α)))
      (P := fun k st =>
        st = ({ cur with front := cur.front + (prefBs k).size }, chAt k, clAt k, alphas.extract 0 k) ∧
        HasFrontPrefix st.1 (suffBs k ++ rest))
      ⟨by simp [prefBs], by simpa [hsuff0] using hfront⟩
      (fun k hk st ⟨hstEq, hfr⟩ => by
        subst hstEq
        rw [hsuffStep k hk, ByteArray.append_assoc] at hfr
        obtain ⟨hrec, hfr2⟩ := hstep k hk _ _ hfr
        refine ⟨({ cur with front := cur.front + (prefBs (k + 1)).size }, chAt (k + 1), clAt (k + 1),
          alphas.extract 0 (k + 1)), ?_, rfl, ?_⟩
        · dsimp only; rw [hrec, option_bind_some]
          simp only [pure, Option.some.injEq, ForInStep.yield.injEq, Prod.mk.injEq, true_and]
          refine ⟨by congr 1; rw [hprefStep k]; omega, ?_⟩
          apply Array.ext
          · simp only [Array.size_push, Array.size_extract, hsz]; omega
          · intro i hi1 hi2
            simp only [Array.getElem_push, Array.size_extract, hsz, Nat.sub_zero, Nat.min_eq_left (by omega : k ≤ n)]
            by_cases hik : i < k
            · simp only [hik, ↓reduceDIte, Array.getElem_extract]
            · have hiEq : i = k := by simp only [Array.size_extract, hsz] at hi2; omega
              subst hiEq; simp only [Nat.lt_irrefl, ↓reduceDIte, Array.getElem_extract, Nat.zero_add]
        · simpa [hprefStep k, Nat.add_assoc] using hfr2)
  rcases hstFin with ⟨hstEq, hfrFin⟩
  have hprefN : prefBs n = allBs := rfl
  have hfull : alphas.extract 0 n = alphas := by rw [← hsz, array_extract_zero_size]
  rw [hstEq, hprefN, hfull] at hfor
  rw [hstEq, hprefN, hsuffN, byteArray_empty_append] at hfrFin
  exact ⟨hfor, hfrFin⟩

/-! ## 2. Flat Slice Peeling of `emitPhase2b` (`177` Instructions) -/

section Phase2b

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

open H4MemLayout in
/-- The 9 flat contiguous chunks of `emitPhase2b sp pcs` (`b + 0 .. b + 176`). -/
structure Phase2bSlices (table : Array PhaseEntry) (sp : ScheduleParams) (pcs : SubPc) : Prop where
  hL1 : PhaseSlice table pcs.phase2b (seqEmit pcs.phase2b
    [ iLoadA0 gkrCur, iBrEq sp.gkrLen (pcs.phase2b + 163),
      iOp opMLoadE gkrLTbl 1 0, iStoreE gkrCurL,
      iOp opMLoadE gkrStepTbl 1 0, iStoreE gkrCurStep,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE lam,
      iMulMem vDen, iAddMem vNum, iStoreE claim,
      iLoadA0 gkrCurStep, iBrEq 2 (pcs.phase2b + 16),
      iStoreImm i1 3, iStoreImmTo i2 4 (pcs.phase2b + 18),
      iStoreImm i1 5, iStoreImm i2 8,
      iStoreImm i0 0,
      iLoadE gkrCurL, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (pcs.phase2b + 30),
      iLoadA0 i1, iStoreA0 arg0, iCall raL0 pcs.whirScRnd ])
  hS1 : PhaseSlice table (pcs.phase2b + 26) (seqEmit (pcs.phase2b + 26) (iStoreIdxFrom gkrUL i0 ret0))
  hL2 : PhaseSlice table (pcs.phase2b + 29) (seqEmit (pcs.phase2b + 29)
    [ iOpTo opChStoreA0 i0 0 1 (pcs.phase2b + 19),
      iStoreImm i0 0,
      iLoadE i2, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (pcs.phase2b + 40),
      iCall raL0 pcs.readExt5 ])
  hS2 : PhaseSlice table (pcs.phase2b + 36) (seqEmit (pcs.phase2b + 36) (iStoreIdxFrom gkrCh i0 ret0))
  hL3 : PhaseSlice table (pcs.phase2b + 39) (seqEmit (pcs.phase2b + 39)
    [ iOpTo opChStoreA0 i0 0 1 (pcs.phase2b + 31),
      iStoreImm arg0 8, iStoreImm arg1 gkrCh, iLoadA0 i2, iStoreA0 arg2,
      iCall raL0 pcs.chObsExt5,
      iStoreImm arg0 gkrRCur, iStoreImm arg1 gkrUL, iLoadA0 gkrCurL, iStoreA0 arg2,
      iCall raL0 pcs.eqEval, iLoadE ret0, iStoreE t0,
      iLoadA0 gkrCurStep, iBrEq 1 (pcs.phase2b + 136),
      iLoadE gkrCh, iMulMem (gkrCh + 4 + 1), iStoreE t1,
      iLoadE (gkrCh + 1), iMulMem (gkrCh + 4), iAddMem t1, iStoreE t1,
      iLoadE (gkrCh + 4), iMulMem (gkrCh + 4 + 1), iStoreE t2,
      iLoadE (gkrCh + 2), iMulMem (gkrCh + 4 + 3), iStoreE t3,
      iLoadE (gkrCh + 3), iMulMem (gkrCh + 4 + 2), iAddMem t3, iStoreE t3,
      iLoadE (gkrCh + 4 + 2), iMulMem (gkrCh + 4 + 3), iStoreE t4,
      iLoadE t1, iMulMem t4, iStoreE t5,
      iLoadE t3, iMulMem t2, iAddMem t5, iStoreE t5,
      iLoadE t2, iMulMem t4, iMulMem lam, iAddMem t5,
      iMulMem t0, iSubMem claim, iOp opMrkAssertE0 0 0 0,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE t1,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE t2,
      iSetA0 0,
      iLoadY t1, iLoadE gkrCh, iOp opMFoldPair (gkrCh + 1) 0 0, iStoreE t3,
      iLoadE (gkrCh + 2), iOp opMFoldPair (gkrCh + 3) 0 0, iStoreE t4,
      iLoadY t2, iLoadE t3, iOp opMFoldPair t4 0 0, iStoreE vNum,
      iLoadY t1, iLoadE (gkrCh + 4), iOp opMFoldPair (gkrCh + 4 + 1) 0 0, iStoreE t3,
      iLoadE (gkrCh + 4 + 2), iOp opMFoldPair (gkrCh + 4 + 3) 0 0, iStoreE t4,
      iLoadY t2, iLoadE t3, iOp opMFoldPair t4 0 0, iStoreE vDen,
      iStoreImm i0 0,
      iLoadE gkrCurL, iSubMem i0, iOp opChGetE0 0 0 0, iBrEq 0 (pcs.phase2b + 130),
      iLoadA0 i0, iOp opMLoadE gkrUL 1 0, iOp opChMovA1 0 0 0,
      iLoadA0 gkrCurStep, iOp opMRegLin regA1 1 0, iOp opMStoreE gkrRCur 1 0 ])
  hI1 : PhaseSlice table (pcs.phase2b + 128) (seqEmit (pcs.phase2b + 128) (iIncMemTo i0 (pcs.phase2b + 118)))
  hL4 : PhaseSlice table (pcs.phase2b + 130) (seqEmit (pcs.phase2b + 130)
    [ iLoadE t1, iStoreE gkrRCur, iLoadA0 gkrCurStep, iBrEq 1 (pcs.phase2b + 161),
      iLoadE t2, iStoreETo (gkrRCur + 1) (pcs.phase2b + 161),
      iLoadE gkrCh, iMulMem (gkrCh + 2 + 1), iStoreE t1,
      iLoadE (gkrCh + 1), iMulMem (gkrCh + 2), iAddMem t1, iStoreE t1,
      iLoadE (gkrCh + 2), iMulMem (gkrCh + 2 + 1), iMulMem lam, iAddMem t1,
      iMulMem t0, iSubMem claim, iOp opMrkAssertE0 0 0 0,
      iCall raL0 pcs.chSampExt5, iLoadE ret0, iStoreE t1,
      iSetA0 0, iLoadY t1,
      iLoadE gkrCh, iOp opMFoldPair (gkrCh + 1) 0 0, iStoreE vNum,
      iLoadE (gkrCh + 2), iOp opMFoldPair (gkrCh + 2 + 1) 0 0, iStoreETo vDen (pcs.phase2b + 117) ])
  hI2 : PhaseSlice table (pcs.phase2b + 161) (seqEmit (pcs.phase2b + 161) (iIncMemTo gkrCur pcs.phase2b))
  hL5 : PhaseSlice table (pcs.phase2b + 163) (seqEmit (pcs.phase2b + 163)
    [ iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opMLoadE gkrRCur 1 0, iOp opChDagPush DagReg.rSlot 0 1,
      iAddA0 1, iOp opChMovJ 0 0 0, iBrEqElse 4 (pcs.phase2b + 170) (pcs.phase2b + 165),
      iSetA0 0, iOp opChMovJ 0 0 0,
      iOp opMLoadE (gkrRCur + 4) 1 0, iOp opChDagPush DagReg.rHiLu 0 1,
      iAddA0 1, iOp opChMovJ 0 0 0, iBrEqElse sp.mHi (pcs.phase2b + 177) (pcs.phase2b + 172) ])

theorem peel_phase2b {sp : ScheduleParams} {pcs : SubPc}
    (h : PhaseSlice table pcs.phase2b (emitPhase2b sp pcs)) :
    Phase2bSlices table sp pcs := by
  unfold emitPhase2b at h; dsimp only at h
  obtain ⟨h, hL5⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h, hI2⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h, hL4⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h, hI1⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h, hL3⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h, hS2⟩ := phaseSlice_seqEmit_split h
  obtain ⟨h, hL2⟩ := phaseSlice_seqEmit_split h
  obtain ⟨hL1, hS1⟩ := phaseSlice_seqEmit_split h
  simp only [List.length_append, List.length_cons, List.length_nil,
    iStoreIdxFrom_len, iIncMemTo_len, Nat.reduceAdd] at hS1 hL2 hS2 hL3 hI1 hL4 hI2 hL5
  exact ⟨hL1, hS1, hL2, hS2, hL3, hI1, hL4, hI2, hL5⟩

/-! ## 3. Phase 2b Inner Loop & Gate Lemmas -/

/-- `gkr_sc_loop` (`b + 19 .. b + 29` → `b + 30`): runs `l` degree-`deg` sumcheck rounds,
storing the sampled challenges `uL` in `gkrUL[0..l-1]` and updating `claim` and challenger. -/
theorem phase2b_scLoop {sp : ScheduleParams} {pcs : SubPc} {l deg fuel : Nat}
    {ch0 : V7Challenger} {cl0 : GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hl : l ≤ 32) (hdegLo : 2 ≤ deg) (hdegHi : deg ≤ 5)
    (hst : s.st = pcs.phase2b + 19)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 .empty s)
    (hgkrL : s.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat l))
    (hi1 : (s.mem H4MemLayout.i1).c0 = Goldilocks.ofNat deg)
    (hi0 : s.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat 0))
    (hcl : s.mem H4MemLayout.claim = cl0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (scBytes : ByteArray) (ch' : V7Challenger) (uL : Array GoldilocksExt5)
      (cl' : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      uL.size = l ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 30 ∧
      (ChStuckOnTape tape ∨
        ∀ (cur : TwoCursor) (rest : ByteArray),
          HasFrontPrefix cur (scBytes ++ rest) →
          forIn (m := Option) [0:l] (cur, ch0, cl0, Array.mkEmpty l)
            (fun _ st => do
              let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
              pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
            some ({ cur with front := cur.front + scBytes.size }, ch', cl', uL) ∧
          HasFrontPrefix { cur with front := cur.front + scBytes.size } rest) ∧
      MemHasExt5Array s'.mem H4MemLayout.gkrUL uL ∧
      s'.mem H4MemLayout.claim = cl' ∧
      ChMemInv ch' .empty s' ∧
      CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
        a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
        ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
        ¬(H4MemLayout.gkrUL ≤ a ∧ a < H4MemLayout.gkrUL + 32)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  let scKeep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧
    a ≠ H4MemLayout.i0 ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
    a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
    a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
    ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
    ¬(H4MemLayout.gkrUL ≤ a ∧ a < H4MemLayout.gkrUL + 32)
  have hkeep_gkrL : scKeep H4MemLayout.gkrCurL := by
    refine ⟨chUnchanged_580_599 (by decide) (by decide), ?_⟩
    unfold H4MemLayout.gkrCurL H4MemLayout.raL0 H4MemLayout.raL1 H4MemLayout.raL2
      H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.arg2 H4MemLayout.ret0 H4MemLayout.tmpSt
      H4MemLayout.claim H4MemLayout.i0 H4MemLayout.t5 H4MemLayout.t6 H4MemLayout.t7
      H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2
      H4MemLayout.scCoeffs H4MemLayout.gkrUL; omega
  have hkeep_i1 : scKeep H4MemLayout.i1 := by
    refine ⟨chUnchanged_488_572 (by decide) (by decide), ?_⟩
    unfold H4MemLayout.i1 H4MemLayout.raL0 H4MemLayout.raL1 H4MemLayout.raL2
      H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.arg2 H4MemLayout.ret0 H4MemLayout.tmpSt
      H4MemLayout.claim H4MemLayout.i0 H4MemLayout.t5 H4MemLayout.t6 H4MemLayout.t7
      H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2
      H4MemLayout.scCoeffs H4MemLayout.gkrUL; omega
  -- Loop induction on remaining iterations `rem = l - idx`:
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ l) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {clL : GoldilocksExt5} {uAcc : Array GoldilocksExt5},
      sL.st = pcs.phase2b + 19 →
      uAcc.size = l - rem →
      CoreFrame sp sL →
      ChMemInv chL .empty sL →
      sL.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat l) →
      (sL.mem H4MemLayout.i1).c0 = Goldilocks.ofNat deg →
      sL.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat (l - rem)) →
      sL.mem H4MemLayout.claim = clL →
      MemHasExt5Array sL.mem H4MemLayout.gkrUL uAcc →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (bs : ByteArray) (chF : V7Challenger) (uTail : Array GoldilocksExt5)
        (clF : GoldilocksExt5) (fF : Nat) (sF : FsmState),
        uTail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase2b + 30 ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (rest : ByteArray),
            HasFrontPrefix cur (bs ++ rest) →
            forIn (m := Option) [0:rem] (cur, chL, clL, uAcc)
              (fun _ st => do
                let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
                pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
              some ({ cur with front := cur.front + bs.size }, chF, clF, uAcc ++ uTail) ∧
            HasFrontPrefix { cur with front := cur.front + bs.size } rest) ∧
        MemHasExt5Array sF.mem H4MemLayout.gkrUL (uAcc ++ uTail) ∧
        sF.mem H4MemLayout.claim = clF ∧
        ChMemInv chF .empty sF ∧
        CoreFrame sp sF ∧
        MemKept sL.mem sF.mem scKeep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ fL sL chL clL uAcc hstL huSz hfL hchL hgkrLL hi1L hi0L hclL huMem hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h2b.hL1, 19) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h2b.hL1, 20) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h2b.hL1, 21) hr2
      dsimp only at hr3
      have hdiff0 : ((sL.mem H4MemLayout.gkrCurL).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        rw [hgkrLL, hi0L, Nat.sub_zero]; exact ext5_sub_self_c0 _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h2b.hL1, 22) (by omega)
        (by dsimp only; exact hdiff0) hr3
      dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      refine ⟨ByteArray.empty, chL, #[], clL, f4, s4, rfl, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4],
        Or.inr (fun cur rest hfr => by
          rw [byteArray_empty_append] at hfr
          rw [forIn_stdRange_eq_range']
          simpa [ByteArray.size_empty] using hfr),
        (by rw [hs4]; simpa using huMem), (by rw [hs4]; exact hclL),
        chMemInv_mem_congr_core hchL (by rw [hs4]; dsimp only; omega) (fun _ _ => by rw [hs4]),
        coreFrame_of_step hfL (by rw [hs4]; dsimp only; omega) (by rw [hs4]), fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL chL clL uAcc hstL huSz hfL hchL hgkrLL hi1L hi0L hclL huMem hrL
      set idx : Nat := l - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h2b.hL1, 19) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h2b.hL1, 20) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h2b.hL1, 21) hr2
      dsimp only at hr3
      have hdiffNe : ((sL.mem H4MemLayout.gkrCurL).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        rw [hgkrLL, hi0L]
        change (Goldilocks.ofNat l).sub (Goldilocks.ofNat idx) ≠ Goldilocks.ofNat 0
        exact gl_sub_ofNat_ne_zero (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h2b.hL1, 22) (by omega)
        (by dsimp only; exact hdiffNe) hr3
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at h2b.hL1, 23) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨_, f6, hf6, hr6⟩ := elim_storeA0_abs (by ps_at h2b.hL1, 24) (gl_lt_order_of_le_65536 (by decide)) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_storeImm_abs (by ps_at h2b.hL1, 25) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨_, trans, ch1, α, cl1, f8, s8, htsz, hf8, hstep8, hst8, hsc1, hret8, hcl8, hch8, hf8', hkept8, hr8⟩ :=
        call_whirScRnd (deg := deg) (claimIn := clL) hs hpcs rfl
          (coreFrame_of_ge_bitrev hfL
            (b2NextHOk_preserved hfL.hnext (by dsimp only; omega)
              (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
          hdegLo hdegHi
          (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi1L, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hclL])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hr7
      -- `26..28`: `iStoreIdxFrom gkrUL i0 ret0`; `29`: `i0 := i0 + 1; jmp b+19`
      have hkeep8_sc : ∀ a, scKeep a → s8.mem a = sL.mem a := fun a ha => by
        rw [hkept8 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩]
        dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.1]
      have hi0_8 : s8.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat idx) := by
        rw [hkept8 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.i0 H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0L]
      have hi0_nat : (s8.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_8]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by rw [hst8]; ps_at h2b.hS1, 0) (gl_lt_order_of_le_65536 (by decide)) hr8
      obtain ⟨_, f10, hf10, hr10⟩ := elim_loadE_abs (by ps_at h2b.hS1, 1) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeE_idx (by ps_at h2b.hS1, 2)
        (by dsimp only; rw [hi0_nat]; unfold H4MemLayout.gkrUL Goldilocks.order; omega) hr10
      dsimp only at hr11
      obtain ⟨_, f12, hf12, hr12⟩ := elim_storeA0_abs (by ps_at h2b.hL2, 0) (gl_lt_order_of_le_65536 (by decide)) hr11
      dsimp only at hr12
      have hidxStep : idx + 1 = l - r := by omega
      have huMem1 : MemHasExt5Array
          (memWrite (memWrite s8.mem (H4MemLayout.gkrUL + (s8.mem H4MemLayout.i0).c0.toNat) (s8.mem H4MemLayout.ret0))
            H4MemLayout.i0 (GoldilocksExt5.embed ((s8.mem H4MemLayout.i0).c0.add (Goldilocks.ofNat 1))))
          H4MemLayout.gkrUL (uAcc.push α) := by
        intro k hk
        rw [hi0_nat, mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.i0; omega)]
        by_cases hkeq : k = idx
        · subst hkeq; rw [mw_eq, hret8]
          rw [Array.getElem_push]; simp [show ¬(idx < uAcc.size) by omega]
        · have hklt : k < uAcc.size := by simp only [Array.size_push] at hk; omega
          rw [mw_ne (by omega), Array.getElem_push_lt hklt]
          rw [hkept8 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.gkrUL; omega),
            by unfold H4MemLayout.gkrUL H4MemLayout.raL0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.raL1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.raL2; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.arg0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.arg1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.arg2; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.ret0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.tmpSt; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.claim; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.t5; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.t6; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.t7; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subI0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subI2; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT0; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT1; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.subT2; omega,
            by unfold H4MemLayout.gkrUL H4MemLayout.scCoeffs; omega⟩]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.raL0; omega),
            mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.arg0; omega), huMem k hklt]
      obtain ⟨bsTail, chF, uTail, clF, fF, sF, huTailSz, hfF, hstepF, hstF, hforTail,
        huMemF, hclF, hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (clL := cl1) rfl (by simp only [Array.size_push]; omega)
          (coreFrame_of_ge_bitrev hf8'
            (b2NextHOk_preserved hf8'.hnext (by dsimp only; omega)
              (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.gkrUL H4MemLayout.b2NextH; omega)]))
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
              mw_ne (by rw [hi0_nat]; unfold H4MemLayout.raL0 H4MemLayout.gkrUL at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
              mw_ne (by rw [hi0_nat]; unfold H4MemLayout.bitrevT0 H4MemLayout.gkrUL at *; omega)]))
          (chMemInv_mem_congr_core hch8 (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.gkrUL; omega)]))
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.gkrUL H4MemLayout.gkrCurL; omega),
              hkeep8_sc _ hkeep_gkrL, hgkrLL])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.gkrUL H4MemLayout.i1; omega),
              hkeep8_sc _ hkeep_i1, hi1L])
          (by dsimp only; rw [mw_eq, hi0_8]; dsimp only [GoldilocksExt5.embed]; rw [gl_ofNat_add, hidxStep])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.gkrUL H4MemLayout.claim; omega), hcl8])
          huMem1 hr12
      have hpushAppend : uAcc ++ (#[α] ++ uTail) = uAcc.push α ++ uTail :=
        array_append_cons_eq_push_append uAcc uTail α
      let bs1 := pushExt5Slice trans
      have hbs1Sz : bs1.size = 40 * deg := by rw [pushExt5Slice_size, htsz]
      refine ⟨bs1 ++ bsTail, chF, #[α] ++ uTail, clF, fF, sF,
        by simp [huTailSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hfF; omega,
        by clear * - hstep8 hstepF; dsimp only at *; omega, hstF, ?_,
        by rwa [hpushAppend], hclF, hchF, hfF', ?_, hrF⟩
      · rcases hforTail with hstuck | hforT
        · exact Or.inl hstuck
        · by_cases hst : ChStuckOnTape tape
          · exact Or.inl hst
          · right; intro cur rest hfr
            rw [ByteArray.append_assoc] at hfr
            rcases hsc1 cur (bsTail ++ rest) hfr with ⟨hrec1, hfr1⟩ | hst1
            · dsimp only [ChPend.apply] at hrec1
              rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
              dsimp only; rw [hrec1, option_bind_some, option_pure_bind]; dsimp only
              have htail := hforT { cur with front := cur.front + 40 * deg } rest hfr1
              rw [forIn_stdRange_eq_range'] at htail
              rw [forIn_range'_shift _ r 1, htail.1, hpushAppend]
              have hszEq : cur.front + 40 * deg + bsTail.size = cur.front + (bs1 ++ bsTail).size := by
                rw [ByteArray.size_append, hbs1Sz]; omega
              dsimp only at htail ⊢
              exact ⟨by rw [hszEq], by rw [← hszEq]; exact htail.2⟩
            · exact absurd hst1 hst
      · intro a ha
        have hnotUL : ¬(H4MemLayout.gkrUL ≤ a ∧ a < H4MemLayout.gkrUL + 32) :=
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hkeptF a ha]; dsimp only
        rw [mw_ne ha.2.2.2.2.2.2.2.2.2.2.1,
          mw_ne (by rw [hi0_nat]; intro heq; exact hnotUL ⟨by clear * - heq; omega, by clear * - heq hl hrle; omega⟩),
          hkeep8_sc a ha]
  obtain ⟨bs, chF, uTail, clF, fF, sF, huSz, hfF, hstepF, hstF, hforF, huMemF, hclF, hchF, hfF', hkeptF, hrF⟩ :=
    hloop l (le_refl _) (uAcc := #[]) hst (by simp) hf hch hgkrL hi1 (by rwa [Nat.sub_self]) hcl (fun _ hk => by simp at hk) hrun
  exact ⟨bs, chF, uTail, clF, fF, sF, huSz, hfF, hstepF, hstF,
    by rcases hforF with hst | hf'; exact Or.inl hst; exact Or.inr (fun cur rest hfr => by
        rw [Array.mkEmpty_eq]; have h := hf' cur rest hfr; rwa [Array.empty_append] at h),
    by simpa using huMemF, hclF, hchF, hfF', hkeptF, hrF⟩

/-- `gkr_rdch_loop` (`b + 30 .. b + 39` → `b + 40`): reads `cnt ∈ {4, 8}` child `Ext5` values
into `gkrCh[0..cnt-1]`. -/
theorem phase2b_rdChLoop {sp : ScheduleParams} {pcs : SubPc} {cnt fuel : Nat}
    {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hcnt : cnt ≤ 8)
    (hst : s.st = pcs.phase2b + 30)
    (hi2 : s.mem H4MemLayout.i2 = GoldilocksExt5.embed (Goldilocks.ofNat cnt))
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (chVals : Array GoldilocksExt5) (f' : Nat) (s' : FsmState),
      chVals.size = cnt ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 40 ∧
      MemHasExt5Array s'.mem H4MemLayout.gkrCh chVals ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
        a ≠ H4MemLayout.i0 ∧ ¬(H4MemLayout.gkrCh ≤ a ∧ a < H4MemLayout.gkrCh + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at h2b.hL2, 1) (gl_lt_order_of_le_65536 (by decide)) hrun
  let rdKeep : Nat → Prop := fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
    a ≠ H4MemLayout.i0 ∧ ¬(H4MemLayout.gkrCh ≤ a ∧ a < H4MemLayout.gkrCh + 8)
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ cnt) {fL : Nat} {sL : FsmState} {acc : Array GoldilocksExt5},
      sL.st = pcs.phase2b + 31 →
      acc.size = cnt - rem →
      sL.mem H4MemLayout.i2 = GoldilocksExt5.embed (Goldilocks.ofNat cnt) →
      sL.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat (cnt - rem)) →
      MemHasExt5Array sL.mem H4MemLayout.gkrCh acc →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (tail : Array GoldilocksExt5) (fF : Nat) (sF : FsmState),
        tail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase2b + 40 ∧
        MemHasExt5Array sF.mem H4MemLayout.gkrCh (acc ++ tail) ∧
        MemKept sL.mem sF.mem rdKeep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ fL sL acc hstL haccSz hi2L hi0L hmemL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h2b.hL2, 2) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h2b.hL2, 3) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h2b.hL2, 4) hr2
      dsimp only at hr3
      have hdiff0 : ((sL.mem H4MemLayout.i2).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        rw [hi2L, hi0L, Nat.sub_zero]; exact ext5_sub_self_c0 _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h2b.hL2, 5) (by omega)
        (by dsimp only; exact hdiff0) hr3
      dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨#[], f4, s4, rfl, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4], by rw [hs4]; simpa using hmemL,
        fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL acc hstL haccSz hi2L hi0L hmemL hrL
      set idx : Nat := cnt - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h2b.hL2, 2) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h2b.hL2, 3) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h2b.hL2, 4) hr2
      dsimp only at hr3
      have hdiffNe : ((sL.mem H4MemLayout.i2).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        rw [hi2L, hi0L]
        change (Goldilocks.ofNat cnt).sub (Goldilocks.ofNat idx) ≠ Goldilocks.ofNat 0
        exact gl_sub_ofNat_ne_zero (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h2b.hL2, 5) (by omega)
        (by dsimp only; exact hdiffNe) hr3
      obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at h2b.hL2, 6) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨v, f6, s6, hf6, hstep6, hst6, hret6, hkept6, hr6⟩ :=
        sub_readExt5_spec hs.hReadExt5 rfl (by dsimp only; rw [mw_eq]; rfl) (by omega) hr5
      have hi0_6 : s6.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat idx) := by
        rw [hkept6 _ (by decide)]; dsimp only; rw [mw_ne (by decide), hi0L]
      have hi0_nat : (s6.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_6]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by rw [hst6]; ps_at h2b.hS2, 0) (gl_lt_order_of_le_65536 (by decide)) hr6
      obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by ps_at h2b.hS2, 1) (gl_lt_order_of_le_65536 (by decide)) hr7
      dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_idx (by ps_at h2b.hS2, 2)
        (by dsimp only; rw [hi0_nat]; unfold H4MemLayout.gkrCh Goldilocks.order; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at h2b.hL3, 0) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      have hmem1 : MemHasExt5Array
          (memWrite (memWrite s6.mem (H4MemLayout.gkrCh + (s6.mem H4MemLayout.i0).c0.toNat) (s6.mem H4MemLayout.ret0))
            H4MemLayout.i0 (GoldilocksExt5.embed ((s6.mem H4MemLayout.i0).c0.add (Goldilocks.ofNat 1))))
          H4MemLayout.gkrCh (acc.push v) := by
        intro k hk
        rw [hi0_nat, mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.i0; omega)]
        by_cases hkeq : k = idx
        · subst hkeq; rw [mw_eq, hret6]
          rw [Array.getElem_push]; simp [show ¬(idx < acc.size) by omega]
        · have hklt : k < acc.size := by simp only [Array.size_push] at hk; omega
          rw [mw_ne (by omega), Array.getElem_push_lt hklt,
            hkept6 _ (by unfold H4MemLayout.gkrCh H4MemLayout.ret0; omega)]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.raL0; omega), hmemL k hklt]
      obtain ⟨tail, fF, sF, htailSz, hfF, hstepF, hstF, hmemF, hkeptF, hrF⟩ :=
        ih (by omega) rfl (by simp only [Array.size_push]; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.gkrCh H4MemLayout.i2; omega),
              hkept6 _ (by decide)]; dsimp only; rw [mw_ne (by decide), hi2L])
          (by dsimp only; rw [mw_eq, hi0_6]; dsimp only [GoldilocksExt5.embed]
              rw [gl_ofNat_add, show idx + 1 = cnt - r by omega])
          hmem1 hr10
      have hpushAppend : acc ++ (#[v] ++ tail) = acc.push v ++ tail :=
        array_append_cons_eq_push_append acc tail v
      refine ⟨#[v] ++ tail, fF, sF, by simp [htailSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hfF; omega,
        by clear * - hstep6 hstepF; dsimp only at *; omega, hstF,
        by rwa [hpushAppend], ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      rw [mw_ne ha.2.2.1, mw_ne (by rw [hi0_nat]; intro heq; exact ha.2.2.2 ⟨by omega, by omega⟩),
        hkept6 a ha.2.1]; dsimp only; rw [mw_ne ha.1]
  obtain ⟨tail, fF, sF, htailSz, hfF, hstepF, hstF, hmemF, hkeptF, hrF⟩ :=
    hloop cnt (le_refl _) (acc := #[]) rfl (by simp)
      (by dsimp only; rw [mw_ne (by decide), hi2])
      (by dsimp only; rw [mw_eq, Nat.sub_self])
      (fun _ hk => by simp at hk) hr0
  refine ⟨tail, fF, sF, htailSz, by omega, by dsimp only at hstepF; omega, hstF,
    by simpa using hmemF, fun a ha => ?_, hrF⟩
  rw [hkeptF a ha]; dsimp only; rw [mw_ne ha.2.2.1]

/-- `gkr_cp_start .. gkr_cp_done` (`b + 117 .. b + 135` → `b + 161`): shifts `gkrUL[0..l-1]`
to `gkrRCur[step..step+l-1]` and writes `t1` (and `t2` if `step = 2`) into `gkrRCur[0..step-1]`. -/
theorem phase2b_cpLoop {sp : ScheduleParams} {pcs : SubPc} {l step fuel : Nat}
    {uL : Array GoldilocksExt5} {b0 b1 : GoldilocksExt5} {s : FsmState}
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hstepRange : step = 1 ∨ step = 2) (hl : l + step ≤ 32) (huSz : uL.size = l)
    (hst : s.st = pcs.phase2b + 117)
    (hgkrL : s.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat l))
    (hgkrStep : (s.mem H4MemLayout.gkrCurStep).c0 = Goldilocks.ofNat step)
    (ht1 : s.mem H4MemLayout.t1 = b0) (ht2 : s.mem H4MemLayout.t2 = b1)
    (huMem : MemHasExt5Array s.mem H4MemLayout.gkrUL uL)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let rNext : Array GoldilocksExt5 := if step == 1 then #[b0] ++ uL else #[b0, b1] ++ uL
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 161 ∧
      MemHasExt5Array s'.mem H4MemLayout.gkrRCur rNext ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.i0 ∧
        ¬(H4MemLayout.gkrRCur ≤ a ∧ a < H4MemLayout.gkrRCur + 32)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro rNext
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at h2b.hL3, 78) (gl_lt_order_of_le_65536 (by decide)) hrun
  let cpKeep : Nat → Prop := fun a => a ≠ H4MemLayout.i0 ∧
    ¬(H4MemLayout.gkrRCur ≤ a ∧ a < H4MemLayout.gkrRCur + 32)
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ l) {fL : Nat} {sL : FsmState},
      sL.st = pcs.phase2b + 118 →
      sL.mem H4MemLayout.gkrCurL = GoldilocksExt5.embed (Goldilocks.ofNat l) →
      (sL.mem H4MemLayout.gkrCurStep).c0 = Goldilocks.ofNat step →
      sL.mem H4MemLayout.i0 = GoldilocksExt5.embed (Goldilocks.ofNat (l - rem)) →
      MemHasExt5Array sL.mem H4MemLayout.gkrUL uL →
      (∀ k (hk : k < l - rem), sL.mem (H4MemLayout.gkrRCur + (step + k)) = uL[k]'(by omega)) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fD sD, fD < fL ∧ sL.step < sD.step ∧ sD.st = pcs.phase2b + 130 ∧
        (∀ k (hk : k < l), sD.mem (H4MemLayout.gkrRCur + (step + k)) = uL[k]'(by omega)) ∧
        MemKept sL.mem sD.mem cpKeep ∧
        runWhirVerFsmFuel table pubIo memSize tape fD sD = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ fL sL hstL hgkrLL hgkrStL hi0L huL hcpL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h2b.hL3, 79) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h2b.hL3, 80) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h2b.hL3, 81) hr2
      dsimp only at hr3
      have hdiff0 : ((sL.mem H4MemLayout.gkrCurL).sub (sL.mem H4MemLayout.i0)).c0 = Goldilocks.ofNat 0 := by
        rw [hgkrLL, hi0L, Nat.sub_zero]; exact ext5_sub_self_c0 _
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h2b.hL3, 82) (by omega)
        (by dsimp only; exact hdiff0) hr3
      dsimp only at hr4
      obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
      exact ⟨f4, s4, by omega, by rw [hs4]; dsimp only; omega, by rw [hs4], by rw [hs4]; simpa using hcpL,
        fun _ _ => by rw [hs4], hr4⟩
    | succ r ih =>
      intro hrle fL sL hstL hgkrLL hgkrStL hi0L huL hcpL hrL
      set idx : Nat := l - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstL]; ps_at h2b.hL3, 79) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at h2b.hL3, 80) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at h2b.hL3, 81) hr2
      dsimp only at hr3
      have hdiffNe : ((sL.mem H4MemLayout.gkrCurL).sub (sL.mem H4MemLayout.i0)).c0 ≠ Goldilocks.ofNat 0 := by
        rw [hgkrLL, hi0L]
        change (Goldilocks.ofNat l).sub (Goldilocks.ofNat idx) ≠ Goldilocks.ofNat 0
        exact gl_sub_ofNat_ne_zero (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h2b.hL3, 82) (by omega)
        (by dsimp only; exact hdiffNe) hr3
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at h2b.hL3, 83) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      have hi0_nat : (sL.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0L]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_idx (by ps_at h2b.hL3, 84)
        (by dsimp only; rw [hi0_nat]; unfold H4MemLayout.gkrUL Goldilocks.order; omega) hr5
      dsimp only at hr6
      obtain ⟨f7, hf7, hr7⟩ := elim_movA1 (by ps_at h2b.hL3, 85) hr6
      dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by ps_at h2b.hL3, 86) (gl_lt_order_of_le_65536 (by decide)) hr7
      dsimp only at hr8
      obtain ⟨f9, hf9, hr9⟩ := elim_regLin (by ps_at h2b.hL3, 87) (by decide) hr8
      dsimp only at hr9; rw [fsmRegSel_regA1] at hr9; dsimp only at hr9
      have hdstGl : (((sL.mem H4MemLayout.gkrCurStep).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (sL.mem H4MemLayout.i0).c0)) = Goldilocks.ofNat (step + idx) := by
        rw [hgkrStL, hi0L]; dsimp only [GoldilocksExt5.embed]
        rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl,
          show Goldilocks.ofNat 1 = Goldilocks.one from rfl, gl_add_zero, gl_one_mul, gl_ofNat_add]
      have hdstNat : (((sL.mem H4MemLayout.gkrCurStep).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (sL.mem H4MemLayout.i0).c0)).toNat = step + idx := by
        rw [hdstGl]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_idx (by ps_at h2b.hL3, 88)
        (by dsimp only; rw [hdstNat]; unfold H4MemLayout.gkrRCur Goldilocks.order; omega) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_incMem (by ps_at h2b.hI1, 0) (by ps_at h2b.hI1, 1)
        (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      rw [hdstNat, hi0_nat, huL idx (by omega), mw_ne (by unfold H4MemLayout.i0 H4MemLayout.gkrRCur; omega)] at hr11
      obtain ⟨fD, sD, hfD, hstepD, hstD, hcpD, hkeptD, hrD⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.gkrCurL H4MemLayout.gkrRCur; omega), hgkrLL])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.gkrCurStep H4MemLayout.gkrRCur; omega), hgkrStL])
          (by dsimp only; rw [mw_eq, hi0L]; dsimp only [GoldilocksExt5.embed]
              rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show idx + 1 = l - r by omega])
          (fun k hk => by dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.i0; omega),
              mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.gkrRCur; omega), huL k hk])
          (fun k hk => by
            dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.i0; omega)]
            by_cases hkeq : k = idx
            · subst hkeq; rw [mw_eq]
            · rw [mw_ne (by omega)]; exact hcpL k (by omega))
          hr11
      refine ⟨fD, sD, by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hfD; omega,
        by dsimp only at hstepD; omega, hstD, hcpD, fun a ha => ?_, hrD⟩
      rw [hkeptD a ha]; dsimp only
      rw [mw_ne ha.1, mw_ne (by intro heq; exact ha.2 ⟨by omega, by omega⟩)]
  obtain ⟨fD, sD, hfD, hstepD, hstD, hcpD, hkeptD, hrD⟩ :=
    hloop l (le_refl _) rfl
      (by dsimp only; rw [mw_ne (by decide), hgkrL])
      (by dsimp only; rw [mw_ne (by decide), hgkrStep])
      (by dsimp only; rw [mw_eq, Nat.sub_self])
      (fun k hk => by dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrUL H4MemLayout.i0; omega), huMem k hk])
      (fun _ hk => by omega) hr0
  have ht1D : sD.mem H4MemLayout.t1 = b0 := by
    rw [hkeptD _ ⟨by decide, by unfold H4MemLayout.t1 H4MemLayout.gkrRCur; omega⟩]; dsimp only
    rw [mw_ne (by decide), ht1]
  have ht2D : sD.mem H4MemLayout.t2 = b1 := by
    rw [hkeptD _ ⟨by decide, by unfold H4MemLayout.t2 H4MemLayout.gkrRCur; omega⟩]; dsimp only
    rw [mw_ne (by decide), ht2]
  have hstD_step : (sD.mem H4MemLayout.gkrCurStep).c0 = Goldilocks.ofNat step := by
    rw [hkeptD _ ⟨by decide, by unfold H4MemLayout.gkrCurStep H4MemLayout.gkrRCur; omega⟩]; dsimp only
    rw [mw_ne (by decide), hgkrStep]
  -- `b + 130 .. b + 135`: `gkrRCur[0] := t1`, and if `step ≠ 1` then `gkrRCur[1] := t2`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hstD]; ps_at h2b.hL4, 0) (gl_lt_order_of_le_65536 (by decide)) hrD
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeE_abs (by ps_at h2b.hL4, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at h2b.hL4, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  rcases hstepRange with rfl | rfl
  · obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at h2b.hL4, 3) (by omega)
      (by dsimp only; rw [mw_ne (by decide), hstD_step]) hr3
    dsimp only at hr4
    obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
    refine ⟨f4, s4, by clear * - hf0 hfD hf1 hf2 hf3 hf4; omega,
      by rw [hs4]; dsimp only at hstepD ⊢; omega, by rw [hs4], ?_, ?_, hr4⟩
    · intro k hk
      dsimp only [rNext] at hk ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hk ⊢
      rw [hs4]; dsimp only
      cases k with
      | zero => rw [Nat.add_zero, mw_eq, ht1D]; simp
      | succ k' =>
        rw [mw_ne (by omega)]
        have hk' : k' < l := by simp only [Array.size_append, Array.size_singleton, huSz] at hk; omega
        rw [show H4MemLayout.gkrRCur + (k' + 1) = H4MemLayout.gkrRCur + (1 + k') by omega, hcpD k' hk']
        simp only [Array.getElem_append, Array.size_singleton, show ¬(k' + 1 < 1) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · intro a ha; rw [hs4]; dsimp only
      rw [mw_ne (by intro h; subst h; exact ha.2 ⟨by omega, by omega⟩), hkeptD a ha]
      dsimp only; rw [mw_ne ha.1]
  · obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at h2b.hL4, 3) (by omega)
      (by dsimp only; rw [mw_ne (by decide), hstD_step]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr3
    obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by ps_at h2b.hL4, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeE_abs (by ps_at h2b.hL4, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨s6, hs6, hr6⟩ : ∃ s6, s6 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f6 s6 = some true := ⟨_, rfl, hr6⟩
    have hpairSz : (#[b0, b1] : Array GoldilocksExt5).size = 2 := rfl
    refine ⟨f6, s6, by clear * - hf0 hfD hf1 hf2 hf3 hf4 hf5 hf6; omega,
      by rw [hs6]; dsimp only at hstepD ⊢; omega, by rw [hs6], ?_, ?_, hr6⟩
    · intro k hk
      dsimp only [rNext] at hk ⊢; simp only [show ((2 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [hs6]; dsimp only
      match k with
      | 0 => simp only [Nat.add_zero]; rw [mw_ne (by decide), mw_eq, ht1D]; simp
      | 1 => rw [mw_eq, mw_ne (by decide), ht2D]; simp
      | k' + 2 =>
        rw [mw_ne (by omega), mw_ne (by omega)]
        have hk' : k' < l := by simp only [Array.size_append, hpairSz, huSz] at hk; omega
        rw [show H4MemLayout.gkrRCur + (k' + 2) = H4MemLayout.gkrRCur + (2 + k') by omega, hcpD k' hk']
        simp only [Array.getElem_append, hpairSz, show ¬(k' + 2 < 2) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    · intro a ha; rw [hs6]; dsimp only
      rw [mw_ne (by intro h; subst h; exact ha.2 ⟨by omega, by omega⟩),
        mw_ne (by intro h; subst h; exact ha.2 ⟨by omega, by omega⟩),
        hkeptD a ha]; dsimp only; rw [mw_ne ha.1]

/-- `4`-ary GKR gate check (`b + 54 .. b + 87` → `b + 88`): verifies `eqV * gate4Ary ... = clV`. -/
private theorem phase2b_gate4Ary_check {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {oct : Array GoldilocksExt5} {lamV eqV clV : GoldilocksExt5} {s : FsmState}
    (h2b : Phase2bSlices table sp pcs)
    (hoctSz : oct.size = 8)
    (hst : s.st = pcs.phase2b + 54)
    (hoct : MemHasExt5Array s.mem H4MemLayout.gkrCh oct)
    (hlam : s.mem H4MemLayout.lam = lamV)
    (heqV : s.mem H4MemLayout.t0 = eqV)
    (hcl : s.mem H4MemLayout.claim = clV)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
    let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
    eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lamV) = clV ∧
    ∃ (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 88 ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧
        a ≠ H4MemLayout.t3 ∧ a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hn : ∀ i < 8, s.mem (H4MemLayout.gkrCh + i) = oct[i]! := fun i hi => by
    rw [hoct i (by omega), getElem!_pos oct i (by omega)]
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at h2b.hL3, 15) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 16) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeE_abs (by ps_at h2b.hL3, 17) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by ps_at h2b.hL3, 18) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 19) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_addMem_abs (by ps_at h2b.hL3, 20) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_abs (by ps_at h2b.hL3, 21) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by ps_at h2b.hL3, 22) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 23) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at h2b.hL3, 24) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_abs (by ps_at h2b.hL3, 25) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 26) (gl_lt_order_of_le_65536 (by decide)) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_abs (by ps_at h2b.hL3, 27) (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_loadE_abs (by ps_at h2b.hL3, 28) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 29) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_addMem_abs (by ps_at h2b.hL3, 30) (gl_lt_order_of_le_65536 (by decide)) hr15
  dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_storeE_abs (by ps_at h2b.hL3, 31) (gl_lt_order_of_le_65536 (by decide)) hr16
  dsimp only at hr17
  have hf17_lt : f17 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17; omega
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by ps_at h2b.hL3, 32) (gl_lt_order_of_le_65536 (by decide)) hr17
  dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 33) (gl_lt_order_of_le_65536 (by decide)) hr18
  dsimp only at hr19
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_abs (by ps_at h2b.hL3, 34) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_loadE_abs (by ps_at h2b.hL3, 35) (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 36) (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_storeE_abs (by ps_at h2b.hL3, 37) (gl_lt_order_of_le_65536 (by decide)) hr22
  dsimp only at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_loadE_abs (by ps_at h2b.hL3, 38) (gl_lt_order_of_le_65536 (by decide)) hr23
  dsimp only at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 39) (gl_lt_order_of_le_65536 (by decide)) hr24
  dsimp only at hr25
  obtain ⟨_, f26, hf26, hr26⟩ := elim_addMem_abs (by ps_at h2b.hL3, 40) (gl_lt_order_of_le_65536 (by decide)) hr25
  dsimp only at hr26
  obtain ⟨_, f27, hf27, hr27⟩ := elim_storeE_abs (by ps_at h2b.hL3, 41) (gl_lt_order_of_le_65536 (by decide)) hr26
  dsimp only at hr27
  obtain ⟨_, f28, hf28, hr28⟩ := elim_loadE_abs (by ps_at h2b.hL3, 42) (gl_lt_order_of_le_65536 (by decide)) hr27
  dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 43) (gl_lt_order_of_le_65536 (by decide)) hr28
  dsimp only at hr29
  obtain ⟨_, f30, hf30, hr30⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 44) (gl_lt_order_of_le_65536 (by decide)) hr29
  dsimp only at hr30
  obtain ⟨_, f31, hf31, hr31⟩ := elim_addMem_abs (by ps_at h2b.hL3, 45) (gl_lt_order_of_le_65536 (by decide)) hr30
  dsimp only at hr31
  obtain ⟨_, f32, hf32, hr32⟩ := elim_mulMem_abs (by ps_at h2b.hL3, 46) (gl_lt_order_of_le_65536 (by decide)) hr31
  dsimp only at hr32
  obtain ⟨_, f33, hf33, hr33⟩ := elim_subMem_abs (by ps_at h2b.hL3, 47) (gl_lt_order_of_le_65536 (by decide)) hr32
  dsimp only at hr33
  obtain ⟨hassert, f34, hf34, hr34⟩ := elim_assertE0 (by ps_at h2b.hL3, 48) hr33
  dsimp only at hassert hr34
  obtain ⟨s34, hs34, hr34⟩ : ∃ s34, s34 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f34 s34 = some true := ⟨_, rfl, hr34⟩
  simp only [mw_eq, mw_ne (by decide : H4MemLayout.gkrCh + 1 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 1 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 3 ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.gkrCh + 3 ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.gkrCh + 3 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t4),
    mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.t3 ≠ H4MemLayout.t5),
    mw_ne (by decide : H4MemLayout.t3 ≠ H4MemLayout.t4),
    mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t5),
    mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t4),
    mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.t4 ≠ H4MemLayout.t5),
    mw_ne (by decide : H4MemLayout.lam ≠ H4MemLayout.t5),
    mw_ne (by decide : H4MemLayout.lam ≠ H4MemLayout.t4),
    mw_ne (by decide : H4MemLayout.lam ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.lam ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.lam ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t5),
    mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t4),
    mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.claim ≠ H4MemLayout.t5),
    mw_ne (by decide : H4MemLayout.claim ≠ H4MemLayout.t4),
    mw_ne (by decide : H4MemLayout.claim ≠ H4MemLayout.t3),
    mw_ne (by decide : H4MemLayout.claim ≠ H4MemLayout.t2),
    mw_ne (by decide : H4MemLayout.claim ≠ H4MemLayout.t1)] at hassert
  have hgateEq : eqV.mul (gate4Ary oct[0]! oct[1]! oct[2]! oct[3]! oct[4]! oct[5]! oct[6]! oct[7]! lamV) = clV := by
    have h0 : s.mem H4MemLayout.gkrCh = oct[0]! := by simpa using hn 0 (by omega)
    have h1 := hn 1 (by omega); have h2 := hn 2 (by omega); have h3 := hn 3 (by omega)
    have h4 := hn 4 (by omega)
    have h5 : s.mem (H4MemLayout.gkrCh + 4 + 1) = oct[5]! := hn 5 (by omega)
    have h6 : s.mem (H4MemLayout.gkrCh + 4 + 2) = oct[6]! := hn 6 (by omega)
    have h7 : s.mem (H4MemLayout.gkrCh + 4 + 3) = oct[7]! := hn 7 (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hlam, heqV, hcl, gate4Ary_fsm_eq] at hassert
    exact ext5_eq_of_sub_eq_zero hassert
  refine ⟨hgateEq, f34, s34,
    by clear * - hf17_lt hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32 hf33 hf34; omega,
    by rw [hs34]; dsimp only; omega, by rw [hs34], fun a ha => ?_, hr34⟩
  rw [hs34]; dsimp only
  rw [mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.2, mw_ne ha.2.2.2.1, mw_ne ha.2.2.1, mw_ne ha.2.2.1,
    mw_ne ha.2.1, mw_ne ha.1, mw_ne ha.1]

/-- `4`-ary GKR 2 challenge samples + `foldQuad` (`b + 88 .. b + 116` → `b + 117`). -/
private theorem phase2b_gate4Ary_fold {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch0 : V7Challenger} {oct : Array GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hoctSz : oct.size = 8)
    (hst : s.st = pcs.phase2b + 88)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice oct)))) s)
    (hoct : MemHasExt5Array s.mem H4MemLayout.gkrCh oct)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
    let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
    ∃ (ch1 ch2 : V7Challenger) (b0 b1 : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 117 ∧
      (ChStuckOnTape tape ∨
        (sampleChallengeExt5With blake2bWhirOracle (observeExt5SliceWith blake2bWhirOracle ch0 oct) = some (ch1, b0) ∧
         sampleChallengeExt5With blake2bWhirOracle ch1 = some (ch2, b1))) ∧
      s'.mem H4MemLayout.t1 = b0 ∧ s'.mem H4MemLayout.t2 = b1 ∧
      s'.mem H4MemLayout.vNum = foldQuad n0 n1 n2 n3 b0 b1 ∧
      s'.mem H4MemLayout.vDen = foldQuad d0 d1 d2 d3 b0 b1 ∧
      ChMemInv ch2 .empty s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧
        a ≠ H4MemLayout.vNum ∧ a ≠ H4MemLayout.vDen ∧
        a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧ a ≠ H4MemLayout.t4 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hn : ∀ i < 8, s.mem (H4MemLayout.gkrCh + i) = oct[i]! := fun i hi => by
    rw [hoct i (by omega), getElem!_pos oct i (by omega)]
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at h2b.hL3, 49) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, ch1, b0, f2, s2, hf2, hstep2, hst2, hsamp1, hret2, hch2, hf2', hkept2, hr2⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr1
  have hpendApp : (ChPend.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice oct)))).apply ch0 =
      observeExt5SliceWith blake2bWhirOracle ch0 oct := by
    unfold ChPend.apply observeExt5SliceWith observeTaggedWith; dsimp only
    rw [rawDigToDigest_digestToRawDig]; rfl
  rw [hpendApp] at hsamp1
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by rw [hst2]; ps_at h2b.hL3, 50) (gl_lt_order_of_le_65536 (by decide)) hr2
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeE_abs (by ps_at h2b.hL3, 51) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at h2b.hL3, 52) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, ch2, b1, f6, s6, hf6, hstep6, hst6, hsamp2, hret6, hch6, hf6', hkept6, hr6⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf2'
        (b2NextHOk_preserved hf2'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega)]))
      (chMemInv_mem_congr_core hch2 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.t1; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr5
  have hf6_lt : f6 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6; omega
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by rw [hst6]; ps_at h2b.hL3, 53) (gl_lt_order_of_le_65536 (by decide)) hr6
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeE_abs (by ps_at h2b.hL3, 54) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨f9, hf9, hr9⟩ := elim_setA0 (by ps_at h2b.hL3, 55) hr8
  dsimp only at hr9
  have ha0_0 : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  obtain ⟨_, f10, hf10, hr10⟩ := elim_loadY_abs (by ps_at h2b.hL3, 56) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_loadE_abs (by ps_at h2b.hL3, 57) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_foldPair (by ps_at h2b.hL3, 58) (by dsimp only; rw [ha0_0]; decide) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_abs (by ps_at h2b.hL3, 59) (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_loadE_abs (by ps_at h2b.hL3, 60) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_foldPair (by ps_at h2b.hL3, 61) (by dsimp only; rw [ha0_0]; decide) hr14
  dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_storeE_abs (by ps_at h2b.hL3, 62) (gl_lt_order_of_le_65536 (by decide)) hr15
  dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_loadY_abs (by ps_at h2b.hL3, 63) (gl_lt_order_of_le_65536 (by decide)) hr16
  dsimp only at hr17
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by ps_at h2b.hL3, 64) (gl_lt_order_of_le_65536 (by decide)) hr17
  dsimp only at hr18
  obtain ⟨_, f19, hf19, hr19⟩ := elim_foldPair (by ps_at h2b.hL3, 65) (by dsimp only; rw [ha0_0]; decide) hr18
  dsimp only at hr19
  obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_abs (by ps_at h2b.hL3, 66) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  have hf20_lt : f20 < fuel := by clear * - hf6_lt hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20; omega
  obtain ⟨_, f21, hf21, hr21⟩ := elim_loadY_abs (by ps_at h2b.hL3, 67) (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_loadE_abs (by ps_at h2b.hL3, 68) (gl_lt_order_of_le_65536 (by decide)) hr21
  dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_foldPair (by ps_at h2b.hL3, 69) (by dsimp only; rw [ha0_0]; decide) hr22
  dsimp only at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_storeE_abs (by ps_at h2b.hL3, 70) (gl_lt_order_of_le_65536 (by decide)) hr23
  dsimp only at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_loadE_abs (by ps_at h2b.hL3, 71) (gl_lt_order_of_le_65536 (by decide)) hr24
  dsimp only at hr25
  obtain ⟨_, f26, hf26, hr26⟩ := elim_foldPair (by ps_at h2b.hL3, 72) (by dsimp only; rw [ha0_0]; decide) hr25
  dsimp only at hr26
  obtain ⟨_, f27, hf27, hr27⟩ := elim_storeE_abs (by ps_at h2b.hL3, 73) (gl_lt_order_of_le_65536 (by decide)) hr26
  dsimp only at hr27
  obtain ⟨_, f28, hf28, hr28⟩ := elim_loadY_abs (by ps_at h2b.hL3, 74) (gl_lt_order_of_le_65536 (by decide)) hr27
  dsimp only at hr28
  obtain ⟨_, f29, hf29, hr29⟩ := elim_loadE_abs (by ps_at h2b.hL3, 75) (gl_lt_order_of_le_65536 (by decide)) hr28
  dsimp only at hr29
  obtain ⟨_, f30, hf30, hr30⟩ := elim_foldPair (by ps_at h2b.hL3, 76) (by dsimp only; rw [ha0_0]; decide) hr29
  dsimp only at hr30
  obtain ⟨_, f31, hf31, hr31⟩ := elim_storeE_abs (by ps_at h2b.hL3, 77) (gl_lt_order_of_le_65536 (by decide)) hr30
  dsimp only at hr31
  obtain ⟨s31, hs31, hr31⟩ : ∃ s31, s31 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f31 s31 = some true := ⟨_, rfl, hr31⟩
  have hkeep6_s : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.t1 → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      s6.mem a = s.mem a := fun a hchA h0 h1 h2 hr hts ht1 hi0 hi2 hst0 hst1 hst2 => by
    rw [hkept6 a ⟨hchA, h1, h2, hr, hts, hi0, hi2, hst0, hst1, hst2⟩]; dsimp only
    rw [mw_ne h0, mw_ne ht1, hkept2 a ⟨hchA, h1, h2, hr, hts, hi0, hi2, hst0, hst1, hst2⟩]; dsimp only
    rw [mw_ne h0]
  have ht1_6 : s6.mem H4MemLayout.t1 = b0 := by
    rw [hkept6 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩]
    dsimp only; rw [mw_ne (by decide), mw_eq, hret2]
  have hoct6 : ∀ i < 8, s6.mem (H4MemLayout.gkrCh + i) = oct[i]! := fun i hi => by
    rw [hkeep6_s _ (chUnchanged_ge_616 (by unfold H4MemLayout.gkrCh; omega))
      (by unfold H4MemLayout.gkrCh H4MemLayout.raL0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.raL1; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.raL2; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.ret0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.tmpSt; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.t1; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subI0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subI2; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subT0; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subT1; omega)
      (by unfold H4MemLayout.gkrCh H4MemLayout.subT2; omega), hn i hi]
  have hnotFin : ∀ a, a ≠ H4MemLayout.t2 → a ≠ H4MemLayout.t3 → a ≠ H4MemLayout.t4 →
      a ≠ H4MemLayout.vNum → a ≠ H4MemLayout.vDen →
      ∀ (v1 v2 v3 v4 v5 v6 v7 : GoldilocksExt5),
      memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite s6.mem
        H4MemLayout.t2 v1) H4MemLayout.t3 v2) H4MemLayout.t4 v3) H4MemLayout.vNum v4)
        H4MemLayout.t3 v5) H4MemLayout.t4 v6) H4MemLayout.vDen v7 a = s6.mem a := by
    intro a h2 h3 h4 hn hd v1 v2 v3 v4 v5 v6 v7
    rw [mw_ne hd, mw_ne h4, mw_ne h3, mw_ne hn, mw_ne h4, mw_ne h3, mw_ne h2]
  refine ⟨ch1, ch2, b0, b1, f31, s31,
    by clear * - hf20_lt hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31; omega,
    by rw [hs31]; clear * - hstep2 hstep6; dsimp only at *; omega, by rw [hs31], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr31⟩
  · rcases hsamp1 with hs1 | hst1
    · rcases hsamp2 with hs2 | hst2
      · exact Or.inr ⟨hs1, hs2⟩
      · exact Or.inl hst2
    · exact Or.inl hst1
  · rw [hs31]; dsimp only; rw [hnotFin _ (by decide) (by decide) (by decide) (by decide) (by decide), ht1_6]
  · rw [hs31]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      mw_ne (by decide), mw_ne (by decide), mw_eq, hret6]
  · rw [hs31]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
    simp only [ha0_0, Nat.add_zero, mw_eq,
      mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.t3 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.gkrCh + 1 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.gkrCh + 3 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh + 3 ≠ H4MemLayout.t2)]
    rw [ht1_6, hret6, show s6.mem H4MemLayout.gkrCh = oct[0]! by simpa using hoct6 0 (by omega),
      hoct6 1 (by omega), hoct6 2 (by omega), hoct6 3 (by omega)]; rfl
  · rw [hs31]; dsimp only
    rw [mw_eq]
    simp only [ha0_0, Nat.add_zero, mw_eq,
      mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.vNum),
      mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.t1 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.t3 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.t2 ≠ H4MemLayout.vNum),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 ≠ H4MemLayout.vNum),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 1 ≠ H4MemLayout.vNum),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 1 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 1 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 1 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.vNum),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 2 ≠ H4MemLayout.t2),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.t3),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.vNum),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.t4),
      mw_ne (by decide : H4MemLayout.gkrCh + 4 + 3 ≠ H4MemLayout.t2)]
    rw [ht1_6, hret6, hoct6 4 (by omega),
      show s6.mem (H4MemLayout.gkrCh + 4 + 1) = oct[5]! from hoct6 5 (by omega),
      show s6.mem (H4MemLayout.gkrCh + 4 + 2) = oct[6]! from hoct6 6 (by omega),
      show s6.mem (H4MemLayout.gkrCh + 4 + 3) = oct[7]! from hoct6 7 (by omega)]; rfl
  · exact chMemInv_mem_congr_core hch6 (by rw [hs31]; dsimp only; omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha; rw [hs31]; dsimp only
      exact hnotFin a (by unfold H4MemLayout.t2; omega) (by unfold H4MemLayout.t3; omega)
        (by unfold H4MemLayout.t4; omega) (by unfold H4MemLayout.vNum; omega) (by unfold H4MemLayout.vDen; omega) _ _ _ _ _ _ _)
  · exact coreFrame_of_ge_bitrev hf6'
      (b2NextHOk_preserved hf6'.hnext (by rw [hs31]; dsimp only; omega)
        (by
          rw [hs31]; dsimp only
          exact hnotFin _ (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _))
      (fun a ha => by
        rw [hs31]; dsimp only
        refine hnotFin a ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _
        · unfold H4MemLayout.raL0 H4MemLayout.t2 at *; omega
        · unfold H4MemLayout.raL0 H4MemLayout.t3 at *; omega
        · unfold H4MemLayout.raL0 H4MemLayout.t4 at *; omega
        · unfold H4MemLayout.raL0 H4MemLayout.vNum at *; omega
        · unfold H4MemLayout.raL0 H4MemLayout.vDen at *; omega)
      (fun a ha => by
        rw [hs31]; dsimp only
        refine hnotFin a ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _
        · unfold H4MemLayout.bitrevT0 H4MemLayout.t2 at *; omega
        · unfold H4MemLayout.bitrevT0 H4MemLayout.t3 at *; omega
        · unfold H4MemLayout.bitrevT0 H4MemLayout.t4 at *; omega
        · unfold H4MemLayout.bitrevT0 H4MemLayout.vNum at *; omega
        · unfold H4MemLayout.bitrevT0 H4MemLayout.vDen at *; omega)
  · intro a ha; rw [hs31]; dsimp only
    rw [hnotFin a ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.1
      ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1]
    exact hkeep6_s a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1
      ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- `4`-ary GKR gate check + 2 challenge samples + `foldQuad` (`b + 54 .. b + 116` → `b + 117`). -/
theorem phase2b_gate4Ary {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch0 : V7Challenger} {oct : Array GoldilocksExt5}
    {lamV eqV clV : GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hoctSz : oct.size = 8)
    (hst : s.st = pcs.phase2b + 54)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice oct)))) s)
    (hoct : MemHasExt5Array s.mem H4MemLayout.gkrCh oct)
    (hlam : s.mem H4MemLayout.lam = lamV)
    (heqV : s.mem H4MemLayout.t0 = eqV)
    (hcl : s.mem H4MemLayout.claim = clV)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
    let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
    eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lamV) = clV ∧
    ∃ (ch1 ch2 : V7Challenger) (b0 b1 : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 117 ∧
      (ChStuckOnTape tape ∨
        (sampleChallengeExt5With blake2bWhirOracle (observeExt5SliceWith blake2bWhirOracle ch0 oct) = some (ch1, b0) ∧
         sampleChallengeExt5With blake2bWhirOracle ch1 = some (ch2, b1))) ∧
      s'.mem H4MemLayout.t1 = b0 ∧ s'.mem H4MemLayout.t2 = b1 ∧
      s'.mem H4MemLayout.vNum = foldQuad n0 n1 n2 n3 b0 b1 ∧
      s'.mem H4MemLayout.vDen = foldQuad d0 d1 d2 d3 b0 b1 ∧
      ChMemInv ch2 .empty s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧
        a ≠ H4MemLayout.vNum ∧ a ≠ H4MemLayout.vDen ∧
        a ≠ H4MemLayout.t1 ∧ a ≠ H4MemLayout.t2 ∧ a ≠ H4MemLayout.t3 ∧
        a ≠ H4MemLayout.t4 ∧ a ≠ H4MemLayout.t5 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨hgateEq, f1, s1, hf1, hstep1, hst1, hkept1, hr1⟩ :=
    phase2b_gate4Ary_check h2b hoctSz hst hoct hlam heqV hcl hrun
  obtain ⟨ch1, ch2, b0, b1, f2, s2, hf2, hstep2, hst2, hsamp, ht1, ht2, hvN, hvD, hch2, hf2', hkept2, hr2⟩ :=
    phase2b_gate4Ary_fold hs h2b hpcs hoctSz hst1
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by omega)
          (hkept1 _ ⟨by decide, by decide, by decide, by decide, by decide⟩))
        (fun a ha => hkept1 a ⟨by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.t2 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.t3 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.t4 at *; omega,
          by unfold H4MemLayout.raL0 H4MemLayout.t5 at *; omega⟩)
        (fun a ha => hkept1 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t2 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t3 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t4 at *; omega,
          by unfold H4MemLayout.bitrevT0 H4MemLayout.t5 at *; omega⟩))
      (chMemInv_mem_congr_core hch (by omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha
        exact hkept1 a ⟨by unfold H4MemLayout.t1; omega, by unfold H4MemLayout.t2; omega,
          by unfold H4MemLayout.t3; omega, by unfold H4MemLayout.t4; omega, by unfold H4MemLayout.t5; omega⟩))
      (fun j hj => by
        rw [hkept1 _ ⟨by unfold H4MemLayout.gkrCh H4MemLayout.t1; omega,
          by unfold H4MemLayout.gkrCh H4MemLayout.t2; omega, by unfold H4MemLayout.gkrCh H4MemLayout.t3; omega,
          by unfold H4MemLayout.gkrCh H4MemLayout.t4; omega, by unfold H4MemLayout.gkrCh H4MemLayout.t5; omega⟩,
          hoct j hj])
      hr1
  refine ⟨hgateEq, ch1, ch2, b0, b1, f2, s2, by omega, by omega, hst2, hsamp, ht1, ht2, hvN, hvD, hch2, hf2', ?_, hr2⟩
  intro a ha
  rw [hkept2 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩]
  exact hkept1 a ⟨ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Binary GKR gate check + 1 challenge sample + `foldPair` (`b + 136 .. b + 160` → `b + 117`). -/
theorem phase2b_gate2Ary {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch0 : V7Challenger} {quad : Array GoldilocksExt5}
    {lamV eqV clV : GoldilocksExt5} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (h2b : Phase2bSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hquadSz : quad.size = 4)
    (hst : s.st = pcs.phase2b + 136)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice quad)))) s)
    (hquad : MemHasExt5Array s.mem H4MemLayout.gkrCh quad)
    (hlam : s.mem H4MemLayout.lam = lamV)
    (heqV : s.mem H4MemLayout.t0 = eqV)
    (hcl : s.mem H4MemLayout.claim = clV)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let (n0, n1, d0, d1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
    eqV.mul (gate2Ary n0 n1 d0 d1 lamV) = clV ∧
    ∃ (ch1 : V7Challenger) (b0 : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2b + 117 ∧
      (ChStuckOnTape tape ∨
        sampleChallengeExt5With blake2bWhirOracle (observeExt5SliceWith blake2bWhirOracle ch0 quad) = some (ch1, b0)) ∧
      s'.mem H4MemLayout.t1 = b0 ∧
      s'.mem H4MemLayout.vNum = foldPair b0 n0 n1 ∧
      s'.mem H4MemLayout.vDen = foldPair b0 d0 d1 ∧
      ChMemInv ch1 .empty s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧
        a ≠ H4MemLayout.vNum ∧ a ≠ H4MemLayout.vDen ∧ a ≠ H4MemLayout.t1 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase2b + 177 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hq : ∀ i < 4, s.mem (H4MemLayout.gkrCh + i) = quad[i]! := fun i hi => by
    rw [hquad i (by omega), getElem!_pos quad i (by omega)]
  -- `b+136..149` (offsets `6..19` of `hL4`): binary gate check + `assertE0`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst]; ps_at h2b.hL4, 6) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_mulMem_abs (by ps_at h2b.hL4, 7) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeE_abs (by ps_at h2b.hL4, 8) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by ps_at h2b.hL4, 9) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_mulMem_abs (by ps_at h2b.hL4, 10) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_addMem_abs (by ps_at h2b.hL4, 11) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_abs (by ps_at h2b.hL4, 12) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by ps_at h2b.hL4, 13) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_mulMem_abs (by ps_at h2b.hL4, 14) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_mulMem_abs (by ps_at h2b.hL4, 15) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_addMem_abs (by ps_at h2b.hL4, 16) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_mulMem_abs (by ps_at h2b.hL4, 17) (gl_lt_order_of_le_65536 (by decide)) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_subMem_abs (by ps_at h2b.hL4, 18) (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  obtain ⟨hassert, f14, hf14, hr14⟩ := elim_assertE0 (by ps_at h2b.hL4, 19) hr13
  dsimp only at hassert hr14
  simp only [mw_eq,
    mw_ne (by decide : H4MemLayout.gkrCh + 1 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.gkrCh + 2 + 1 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.lam ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.t0 ≠ H4MemLayout.t1),
    mw_ne (by decide : H4MemLayout.claim ≠ H4MemLayout.t1)] at hassert
  have hgateEq : eqV.mul (gate2Ary quad[0]! quad[1]! quad[2]! quad[3]! lamV) = clV := by
    have h0 : s.mem H4MemLayout.gkrCh = quad[0]! := by simpa using hq 0 (by omega)
    have h1 := hq 1 (by omega); have h2 := hq 2 (by omega)
    have h3 : s.mem (H4MemLayout.gkrCh + 2 + 1) = quad[3]! := hq 3 (by omega)
    rw [h0, h1, h2, h3, hlam, heqV, hcl, gate2Ary_fsm_eq] at hassert
    exact ext5_eq_of_sub_eq_zero hassert
  -- `b+150..160` (offsets `20..30` of `hL4`): sample `b0 -> t1`, `foldPair`
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeImm_abs (by ps_at h2b.hL4, 20) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨_, ch1, b0, f16, s16, hf16, hstep16, hst16, hsamp1, hret16, hch16, hf16', hkept16, hr16⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega)]))
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.t1; omega),
          mw_ne (by unfold H4MemLayout.t1; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr15
  have hpendApp : (ChPend.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice quad)))).apply ch0 =
      observeExt5SliceWith blake2bWhirOracle ch0 quad := by
    unfold ChPend.apply observeExt5SliceWith observeTaggedWith; dsimp only
    rw [rawDigToDigest_digestToRawDig]; rfl
  rw [hpendApp] at hsamp1
  obtain ⟨_, f17, hf17, hr17⟩ := elim_loadE_abs (by rw [hst16]; ps_at h2b.hL4, 21) (gl_lt_order_of_le_65536 (by decide)) hr16
  obtain ⟨_, f18, hf18, hr18⟩ := elim_storeE_abs (by ps_at h2b.hL4, 22) (gl_lt_order_of_le_65536 (by decide)) hr17
  dsimp only at hr18
  obtain ⟨f19, hf19, hr19⟩ := elim_setA0 (by ps_at h2b.hL4, 23) hr18
  dsimp only at hr19
  have ha0_0 : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  obtain ⟨_, f20, hf20, hr20⟩ := elim_loadY_abs (by ps_at h2b.hL4, 24) (gl_lt_order_of_le_65536 (by decide)) hr19
  dsimp only at hr20
  obtain ⟨_, f21, hf21, hr21⟩ := elim_loadE_abs (by ps_at h2b.hL4, 25) (gl_lt_order_of_le_65536 (by decide)) hr20
  dsimp only at hr21
  obtain ⟨_, f22, hf22, hr22⟩ := elim_foldPair (by ps_at h2b.hL4, 26) (by dsimp only; rw [ha0_0]; decide) hr21
  dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_storeE_abs (by ps_at h2b.hL4, 27) (gl_lt_order_of_le_65536 (by decide)) hr22
  dsimp only at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_loadE_abs (by ps_at h2b.hL4, 28) (gl_lt_order_of_le_65536 (by decide)) hr23
  dsimp only at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_foldPair (by ps_at h2b.hL4, 29) (by dsimp only; rw [ha0_0]; decide) hr24
  dsimp only at hr25
  obtain ⟨_, f26, hf26, hr26⟩ := elim_storeE_abs (by ps_at h2b.hL4, 30) (gl_lt_order_of_le_65536 (by decide)) hr25
  dsimp only at hr26
  obtain ⟨s26, hs26, hr26⟩ : ∃ s26, s26 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f26 s26 = some true := ⟨_, rfl, hr26⟩
  have hf14_lt : f14 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14; omega
  have hq16 : ∀ i < 4, s16.mem (H4MemLayout.gkrCh + i) = quad[i]! := fun i hi => by
    rw [hkept16 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.gkrCh; omega),
      by unfold H4MemLayout.gkrCh H4MemLayout.raL1; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.raL2; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.ret0; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.tmpSt; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.subI0; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.subI2; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.subT0; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.subT1; omega,
      by unfold H4MemLayout.gkrCh H4MemLayout.subT2; omega⟩]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.t1; omega),
      mw_ne (by unfold H4MemLayout.gkrCh H4MemLayout.t1; omega), hq i hi]
  refine ⟨hgateEq, ch1, b0, f26, s26,
    by clear * - hf14_lt hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25 hf26; omega,
    by rw [hs26]; clear * - hstep16; dsimp only at *; omega, by rw [hs26],
    (by rcases hsamp1 with h1 | hst; exact Or.inr h1; exact Or.inl hst),
    (by rw [hs26]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, hret16]),
    (by rw [hs26]; dsimp only; rw [mw_ne (by decide), mw_eq]
        simp only [ha0_0, Nat.add_zero, mw_eq,
          mw_ne (by decide : H4MemLayout.gkrCh ≠ H4MemLayout.t1),
          mw_ne (by decide : H4MemLayout.gkrCh + 1 ≠ H4MemLayout.t1)]
        rw [hret16, show s16.mem H4MemLayout.gkrCh = quad[0]! by simpa using hq16 0 (by omega), hq16 1 (by omega)]),
    (by rw [hs26]; dsimp only; rw [mw_eq]
        simp only [ha0_0, Nat.add_zero, mw_eq,
          mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.vNum),
          mw_ne (by decide : H4MemLayout.gkrCh + 2 ≠ H4MemLayout.t1),
          mw_ne (by decide : H4MemLayout.gkrCh + 2 + 1 ≠ H4MemLayout.vNum),
          mw_ne (by decide : H4MemLayout.gkrCh + 2 + 1 ≠ H4MemLayout.t1)]
        rw [hret16, hq16 2 (by omega), show s16.mem (H4MemLayout.gkrCh + 2 + 1) = quad[3]! from hq16 3 (by omega)]),
    chMemInv_mem_congr_core hch16 (by rw [hs26]; dsimp only; omega) (fun a ha => by
      have hcb := chCoreAddr_bounds ha; rw [hs26]; dsimp only
      rw [mw_ne (by unfold H4MemLayout.vDen; omega), mw_ne (by unfold H4MemLayout.vNum; omega),
        mw_ne (by unfold H4MemLayout.t1; omega)]),
    coreFrame_of_ge_bitrev hf16'
      (b2NextHOk_preserved hf16'.hnext (by rw [hs26]; dsimp only; omega)
        (by rw [hs26]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
      (fun a ha => by rw [hs26]; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.vDen at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.vNum at *; omega),
        mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.t1 at *; omega)])
      (fun a ha => by rw [hs26]; dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.vDen at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.vNum at *; omega),
        mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.t1 at *; omega)]),
    fun a ha => by
      rw [hs26]; dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.2.2.1,
        hkept16 a ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2⟩]
      dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.2.2.1],
    hr26⟩


end Phase2b

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
