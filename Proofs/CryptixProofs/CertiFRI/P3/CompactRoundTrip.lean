import Cryptix.CertiFRI.P3.Compact
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-!
# The round trip of the transparent compact codec

`decodeCompactV6 sh` reads back what `encodeCompactV6` writes, for every proof whose lengths are
those the layout `sh` fixes (`CompactFits sh p`):

* the cap height is `0`, the bitmap has one bit per circuit of the layout and one is set;
* one log trace height below `256` and one lookup sum per active circuit;
* the opened rounds have the shapes of the layout (`RoundFits`), and there is no fixed-trace round
  when the layout has no commitment to fixed traces;
* fewer than `256` folding rounds, the log-arities pass `CompactShape.aritiesOk` from the log
  height of the largest trace's extension, one commitment and one grinding witness per round, a
  final polynomial of `2 ^ logFinalPolyLen` coefficients;
* one input opening per input commitment of the layout, each with `numQueries` rows of the
  layout's matrix widths, and `numQueries` sibling groups of `2 ^ a - 1` values in a round of
  log-arity `a`; every Merkle multi-proof has fewer than `2 ^ 32` digests.

`decodeCompactV6_encodeCompactV6` is the round trip. The proof goes through `Inverts`
(`P3/WireRoundTrip.lean`), with `Array.mapM` over the layout read through `List.mapM`
(`Decoder` is a lawful monad).
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

variable {α β σ : Type}

/-! ## `Decoder` is a lawful monad -/

theorem decoder_bind_apply (p : Decoder α) (f : α → Decoder β) (bs : List UInt8) :
    (p >>= f) bs = (match p bs with
      | some (a, rest) => f a rest
      | none => none) := rfl

instance : LawfulMonad Decoder := LawfulMonad.mk' Decoder
  (id_map := fun x => by
    funext bs
    show (match x bs with
      | some (a, rest) => some (id a, rest)
      | none => none) = x bs
    rcases x bs with _ | ⟨a, rest⟩ <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext bs
    show (match (match x bs with
        | some (a, rest) => f a rest
        | none => none) with
      | some (b, rest) => g b rest
      | none => none) =
      (match x bs with
        | some (a, rest) => (f a >>= g) rest
        | none => none)
    rcases x bs with _ | ⟨a, rest⟩ <;> rfl)

theorem map_apply (g : α → β) (p : Decoder α) (bs : List UInt8) :
    (g <$> p) bs = (match p bs with
      | some (a, rest) => some (g a, rest)
      | none => none) := rfl

/-! ## Sequences of decoders over a layout -/

/-- Reading, for each entry of a layout list, the value its decoder reads back. -/
theorem listMapM_enc (f : σ → Decoder α) (enc : α → List UInt8) :
    ∀ (xs : List σ) (ys : List α), xs.length = ys.length →
      (∀ p ∈ xs.zip ys, ∀ rest, f p.1 (enc p.2 ++ rest) = some (p.2, rest)) →
      ∀ rest, xs.mapM f (ys.flatMap enc ++ rest) = some (ys, rest)
  | [], [], _, _, rest => rfl
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)
  | x :: xs, y :: ys, h, hf, rest => by
    have hl : xs.length = ys.length := by simpa using h
    have hx : ∀ rest, f x (enc y ++ rest) = some (y, rest) := hf (x, y) (by simp)
    have ih := listMapM_enc f enc xs ys hl
      (fun p hp => hf p (by simp [List.zip_cons_cons, hp])) rest
    rw [List.mapM_cons, List.flatMap_cons, List.append_assoc, decoder_bind_apply, hx]
    dsimp only
    rw [decoder_bind_apply, ih]
    rfl

/-- `listMapM_enc` for an array of values. -/
theorem arrayMapM_enc (f : σ → Decoder α) (enc : α → List UInt8) (xs : List σ) (ys : Array α)
    (hl : xs.length = ys.size)
    (hf : ∀ p ∈ xs.zip ys.toList, ∀ rest, f p.1 (enc p.2 ++ rest) = some (p.2, rest))
    (rest : List UInt8) :
    xs.toArray.mapM f (encMany enc ys ++ rest) = some (ys, rest) := by
  rw [Array.mapM_eq_mapM_toList, map_apply, List.toList_toArray, encMany,
    listMapM_enc f enc xs ys.toList (by simpa using hl) hf rest]


/-- Reading, for each value of an array, the decoder its image under `g` picks. -/
theorem listMapM_map_enc (f : σ → Decoder α) (g : α → σ) (enc : α → List UInt8) :
    ∀ ys : List α, (∀ y ∈ ys, ∀ rest, f (g y) (enc y ++ rest) = some (y, rest)) →
      ∀ rest, (ys.map g).mapM f (ys.flatMap enc ++ rest) = some (ys, rest)
  | [], _, rest => rfl
  | y :: ys, hf, rest => by
    have ih := listMapM_map_enc f g enc ys (fun y' hy => hf y' (List.mem_cons_of_mem _ hy)) rest
    rw [List.map_cons, List.mapM_cons, List.flatMap_cons, List.append_assoc, decoder_bind_apply,
      hf y List.mem_cons_self]
    dsimp only
    rw [decoder_bind_apply, ih]
    rfl

theorem arrayMapM_map_enc (f : σ → Decoder α) (g : α → σ) (enc : α → List UInt8) (ys : Array α)
    (hf : ∀ y ∈ ys, ∀ rest, f (g y) (enc y ++ rest) = some (y, rest)) (rest : List UInt8) :
    (ys.map g).mapM f (encMany enc ys ++ rest) = some (ys, rest) := by
  rw [Array.mapM_eq_mapM_toList, map_apply, Array.toList_map, encMany,
    listMapM_map_enc f g enc ys.toList (fun y hy => hf y (Array.mem_toList_iff.mp hy)) rest]

/-- `many p n` reads back `n` encoded values. -/
theorem many_inverts {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) (n : Nat) :
    Inverts (many p n) (encMany enc) (fun xs => xs.size = n ∧ ∀ x ∈ xs, ok x) :=
  fun _ h rest => many_encMany hp h.2 h.1.symm rest

/-- Reading a value a decoder reads back, then continuing. -/
theorem bind_read {p : Decoder α} {e : List UInt8} {x : α}
    (h : ∀ rest, p (e ++ rest) = some (x, rest)) (f : α → Decoder β) (rest : List UInt8) :
    (p >>= f) (e ++ rest) = f x rest := by
  rw [decoder_bind_apply, h rest]

/-! ## Opened rounds -/

/-- An opened round has the shapes `shapes`: one matrix per shape `(points, width)`, with
`points` rows of `width` values each. -/
def RoundFits (shapes : List (Nat × Nat)) (r : Array (Array (Array GoldilocksExt3))) : Prop :=
  shapes.length = r.size ∧
    ∀ p ∈ shapes.zip r.toList, p.2.size = p.1.1 ∧ ∀ row ∈ p.2, row.size = p.1.2

theorem oodRound_enc {shapes : List (Nat × Nat)} {r : Array (Array (Array GoldilocksExt3))}
    (h : RoundFits shapes r) (rest : List UInt8) :
    oodRound shapes (encRound r ++ rest) = some (r, rest) := by
  unfold oodRound encRound
  refine arrayMapM_enc _ _ shapes r h.1 (fun p hp rest => ?_) rest
  obtain ⟨hpts, hrow⟩ := h.2 p hp
  exact many_inverts (many_inverts ext3_inverts p.1.2) p.1.1 p.2
    ⟨hpts, fun row hr => ⟨hrow row hr, fun _ _ => trivial⟩⟩ rest

/-! ## Merkle multi-proofs -/

theorem prunedHashes_inverts :
    Inverts prunedHashes encPrunedHashes (fun p => p.siblingHashes.size < 4294967296) := by
  intro p h rest
  simp only [prunedHashes, encPrunedHashes, List.append_assoc, bind_enc u32_inverts h,
    bind_many digest_inverts (fun _ _ => trivial) rfl]
  rfl

/-! ## The activation bitmap -/

/-- The value of a list of bits, the first the least significant. -/
def bitsVal : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

theorem bitsVal_lt : ∀ bs : List Bool, bitsVal bs < 2 ^ bs.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have := bitsVal_lt bs
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem testBit_bitsVal : ∀ (bs : List Bool) (i : Nat), (bitsVal bs).testBit i = bs.getD i false
  | [], i => by simp [bitsVal]
  | b :: bs, 0 => by
    cases b <;> simp [bitsVal, Nat.testBit_zero, Nat.add_mul_mod_self_left]
  | b :: bs, i + 1 => by
    rw [List.getD_cons_succ, ← testBit_bitsVal bs i, bitsVal, Nat.testBit_succ]
    congr 1
    cases b <;> simp <;> omega

theorem sum_zipIdx_pow (bs : List Bool) (k : Nat) :
    ((bs.zipIdx k).map fun (b, i) => if b then 2 ^ i else 0).sum = 2 ^ k * bitsVal bs := by
  induction bs generalizing k with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), bitsVal, Nat.pow_succ]
    cases b <;> simp [Nat.mul_add, Nat.mul_assoc]

theorem encActiveByte_eq (bs : List Bool) : encActiveByte bs = UInt8.ofNat (bitsVal bs) := by
  have hs : ((bs.zipIdx.map fun (b, i) => if b then 2 ^ i else 0).sum) = bitsVal bs := by
    simpa using sum_zipIdx_pow bs 0
  unfold encActiveByte
  rw [hs]

theorem activeByte_enc {bs : List Bool} {used : Nat} (hl : bs.length = used) (h8 : used ≤ 8)
    (rest : List UInt8) :
    activeByte used ([encActiveByte bs] ++ rest) = some (bs.toArray, rest) := by
  have hlt8 : bitsVal bs < 256 :=
    Nat.lt_of_lt_of_le (bitsVal_lt bs)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : bs.length ≤ 8)) (by decide))
  have hu : u8 ([encActiveByte bs] ++ rest) = some (bitsVal bs, rest) := by
    rw [encActiveByte_eq]
    exact u8_inverts _ hlt8 rest
  have hlt : decide (bitsVal bs < 2 ^ used) = true := by
    rw [← hl]; exact decide_eq_true (bitsVal_lt bs)
  unfold activeByte
  rw [decoder_bind_apply, hu]
  show (ensure (decide (bitsVal bs < 2 ^ used)) >>= fun _ =>
    pure ((Array.range used).map fun i => (bitsVal bs).testBit i)) rest = _
  rw [hlt, decoder_bind_apply]
  show some ((Array.range used).map (fun i => (bitsVal bs).testBit i), rest) = _
  congr 2
  apply Array.ext
  · simp [hl]
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_range, List.getElem_toArray,
      testBit_bitsVal]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- The chunks of eight bits of a list, `m` of them. -/
def chunks8 (l : List Bool) (m : Nat) : List (List Bool) :=
  (List.range m).map fun j => (l.drop (8 * j)).take 8

theorem flatten_chunks8 : ∀ (m : Nat) (l : List Bool), l.length ≤ 8 * m →
    (chunks8 l m).flatten = l
  | 0, l, h => by simp [chunks8]; exact List.eq_nil_of_length_eq_zero (by omega)
  | m + 1, l, h => by
    have ih := flatten_chunks8 m (l.drop 8) (by simp; omega)
    have hc : chunks8 l (m + 1) = l.take 8 :: chunks8 (l.drop 8) m := by
      simp only [chunks8, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
        List.drop_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp, List.drop_drop]
      congr 2
      omega
    rw [hc, List.flatten_cons, ih, List.take_append_drop]

theorem length_chunk (l : List Bool) (j : Nat) :
    ((l.drop (8 * j)).take 8).length = min 8 (l.length - 8 * j) := by
  simp

theorem foldl_append_arrays (gs : List (Array Bool)) (acc : Array Bool) :
    gs.foldl (· ++ ·) acc = acc ++ (gs.map Array.toList).flatten.toArray := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.flatten_cons]
    apply Array.ext'
    simp

theorem flatMap_singleton_eq_map {β γ : Type} (g : β → γ) (l : List β) :
    l.flatMap (fun a => [g a]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zip_map_self {β γ : Type} (l : List β) (F : β → γ) :
    l.zip (l.map F) = l.map fun j => (j, F j) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem activeBits_enc {active : Array Bool} {n : Nat} (hn : active.size = n)
    (rest : List UInt8) :
    activeBits n (encActive active ++ rest) = some (active, rest) := by
  subst hn
  have hm : active.toList.length ≤ 8 * ((active.size + 7) / 8) := by
    simp only [Array.length_toList]; omega
  have hgroups : ∀ rest',
      (Array.range ((active.size + 7) / 8)).mapM
        (fun j => activeByte (min 8 (active.size - 8 * j))) (encActive active ++ rest') =
        some (((chunks8 active.toList ((active.size + 7) / 8)).map List.toArray).toArray,
          rest') := by
    intro rest'
    have hr : Array.range ((active.size + 7) / 8) =
        (List.range ((active.size + 7) / 8)).toArray := by
      simp
    have he : encActive active = encMany (fun g : Array Bool => [encActiveByte g.toList])
        ((chunks8 active.toList ((active.size + 7) / 8)).map List.toArray).toArray := by
      simp [encActive, encMany, chunks8, List.flatMap_map, flatMap_singleton_eq_map]
    rw [hr, he]
    refine arrayMapM_enc _ _ _ _ (by simp [chunks8]) (fun p hp rest'' => ?_) rest'
    simp only [chunks8, List.map_map] at hp
    rw [zip_map_self, List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj' := List.mem_range.mp hj
    exact activeByte_enc (by simp) (by omega) rest''
  unfold activeBits
  rw [decoder_bind_apply, hgroups]
  show some ((((chunks8 active.toList ((active.size + 7) / 8)).map List.toArray).toArray.foldl
    (· ++ ·) #[]), rest) = _
  rw [← Array.foldl_toList, List.toList_toArray, foldl_append_arrays, List.map_map]
  have hid : (Array.toList ∘ List.toArray : List Bool → List Bool) = id := by
    funext l; rfl
  rw [hid, List.map_id, flatten_chunks8 _ _ hm]
  simp

/-! ## The whole proof -/

/-- **A proof has the lengths the compact layout `sh` fixes.** -/
structure CompactFits (sh : CompactShape) (p : ShardProof) : Prop where
  cap : sh.capHeight = 0
  active : p.active.size = sh.circuits.size
  act : (activeIndices p.active).isEmpty = false
  logDegrees_size : p.logDegrees.size = (activeIndices p.active).length
  logDegrees_lt : ∀ k ∈ p.logDegrees, k < 256
  accs : p.intermediateAccumulators.size = (activeIndices p.active).length
  stage1 : RoundFits (sh.stage1Shapes (activeIndices p.active)) p.stage1Opened
  stage2 : RoundFits (sh.stage2Shapes (activeIndices p.active)) p.stage2Opened
  quotient : RoundFits (sh.quotientShapes (activeIndices p.active)) p.quotientOpened
  preprocessed : if sh.hasPreprocessedCommit then
      RoundFits (sh.preprocessedShapes p.active) p.preprocessedOpened
    else p.preprocessedOpened = #[]
  rounds : p.openingProof.commitPhaseOpenings.size < 256
  arity_lt : ∀ s ∈ p.openingProof.commitPhaseOpenings, s.logArity < 256
  arities : sh.aritiesOk (p.logDegrees.foldl max 0 + sh.ldeShift + sh.logBlowup)
    (p.openingProof.commitPhaseOpenings.toList.map (·.logArity)) = true
  commits : p.openingProof.commitPhaseCommits.size = p.openingProof.commitPhaseOpenings.size
  pows : p.openingProof.commitPowWitnesses.size = p.openingProof.commitPhaseOpenings.size
  finalPoly : p.openingProof.finalPoly.size = 2 ^ sh.logFinalPolyLen
  inputs_size : (sh.batchWidths p.active).length = p.openingProof.inputOpenings.size
  inputs : ∀ q ∈ (sh.batchWidths p.active).zip p.openingProof.inputOpenings.toList,
    q.2.openedValues.size = sh.numQueries ∧
      (∀ rows ∈ q.2.openedValues, q.1.length = rows.size ∧
        ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) ∧
      q.2.openingProof.siblingHashes.size < 4294967296
  steps : ∀ s ∈ p.openingProof.commitPhaseOpenings,
    s.siblingValues.size = sh.numQueries ∧
      (∀ v ∈ s.siblingValues, v.size = 2 ^ s.logArity - 1) ∧
      s.openingProof.siblingHashes.size < 4294967296


theorem bind_ensure_true (f : Unit → Decoder β) (bs : List UInt8) :
    (ensure true >>= f) bs = f () bs := rfl

theorem encRound_empty : encRound #[] = [] := rfl

theorem encMany_logArity (steps : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    encMany (fun s => encU8 s.logArity) steps = encMany encU8 (steps.map (·.logArity)) := by
  simp [encMany, List.flatMap_map]

theorem compactProof_enc {sh : CompactShape} {p : ShardProof} (h : CompactFits sh p)
    (rest : List UInt8) :
    compactProof sh prunedHashes prunedHashes
      (encCompactProof encPrunedHashes encPrunedHashes p ++ rest) = some (p, rest) := by
  obtain ⟨active, stage1Commit, stage2Commit, quotientCommit, accs, logDegrees, quotientOpened,
    preprocessedOpened, stage1Opened, stage2Opened, f⟩ := p
  obtain ⟨commits, pows, inputs, steps, finalPoly, queryPow⟩ := f
  have hIn : ∀ rest',
      (sh.batchWidths active).toArray.mapM (m := Decoder) (fun ws => do
        let openedValues ← many (ws.toArray.mapM fun w => many felt w) sh.numQueries
        let openingProof ← prunedHashes
        pure ({ openedValues, openingProof } : BatchOpening Goldilocks (PrunedPaths Digest)))
        (encMany (fun o => encMany (encMany (encMany encFelt)) o.openedValues ++
          encPrunedHashes o.openingProof) inputs ++ rest') = some (inputs, rest') := by
    intro rest'
    refine arrayMapM_enc _ _ _ inputs h.inputs_size (fun q hq rest'' => ?_) rest'
    obtain ⟨hnq, hrows, hpr⟩ := h.inputs q hq
    have hrow : Inverts (q.1.toArray.mapM fun w => many felt w) (encMany (encMany encFelt))
        (fun rows => q.1.length = rows.size ∧ ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) :=
      fun rows hr rest3 => arrayMapM_enc _ _ q.1 rows hr.1
        (fun wr hwr rest4 => many_encMany felt_inverts (fun _ _ => trivial) (hr.2 wr hwr).symm
          rest4) rest3
    rw [List.append_assoc, decoder_bind_apply,
      many_inverts hrow sh.numQueries q.2.openedValues ⟨hnq, hrows⟩]
    dsimp only
    rw [decoder_bind_apply, prunedHashes_inverts _ hpr]
    rfl
  have hSt : ∀ rest',
      (steps.map (·.logArity)).mapM (m := Decoder) (fun la => do
        let siblingValues ← many (many ext3 (2 ^ la - 1)) sh.numQueries
        let openingProof ← prunedHashes
        pure ({ logArity := la, siblingValues, openingProof } :
          CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))
        (encMany (fun s => encMany (encMany encExt3) s.siblingValues ++
          encPrunedHashes s.openingProof) steps ++ rest') = some (steps, rest') := by
    intro rest'
    refine arrayMapM_map_enc _ _ _ steps (fun s hs rest'' => ?_) rest'
    obtain ⟨hnq, hsib, hpr⟩ := h.steps s hs
    rw [List.append_assoc, decoder_bind_apply,
      many_inverts (many_inverts ext3_inverts _) sh.numQueries s.siblingValues
        ⟨hnq, fun v hv => ⟨hsib v hv, fun _ _ => trivial⟩⟩]
    dsimp only
    rw [decoder_bind_apply, prunedHashes_inverts _ hpr]
    rfl
  have hcap : (sh.capHeight == 0) = true := by simpa using h.cap
  have hact : (!(activeIndices active).isEmpty) = true := by simpa using h.act
  have har' : sh.aritiesOk (logDegrees.foldl max 0 + sh.ldeShift + sh.logBlowup)
      (steps.map (·.logArity)).toList = true := by
    simpa [Array.toList_map] using h.arities
  have hpp := h.preprocessed
  unfold compactProof encCompactProof
  cases hpc : sh.hasPreprocessedCommit
  · simp only [hpc, Bool.false_eq_true, ↓reduceIte] at hpp
    subst hpp
    simp only [List.append_assoc, encMany_logArity, Bool.false_eq_true, ↓reduceIte,
      encRound_empty, List.nil_append, pure_bind,
      bind_enc u8_inverts (show compactVersion < 256 by decide),
      show (compactVersion == compactVersion) = true from beq_self_eq_true _, bind_ensure_true,
      hcap, bind_read (activeBits_enc h.active), hact,
      bind_many u8_inverts h.logDegrees_lt h.logDegrees_size.symm,
      bind_many ext3_inverts (fun _ _ => trivial) h.accs.symm,
      bind_enc digest_inverts trivial,
      bind_read (oodRound_enc h.stage1), bind_read (oodRound_enc h.stage2),
      bind_read (oodRound_enc h.quotient),
      bind_enc u8_inverts h.rounds,
      bind_many u8_inverts (fun a ha => by
        obtain ⟨s, hs, rfl⟩ := Array.mem_map.mp ha
        exact h.arity_lt s hs) Array.size_map.symm,
      har', bind_many digest_inverts (fun _ _ => trivial) h.commits.symm,
      bind_many felt_inverts (fun _ _ => trivial) h.pows.symm,
      bind_enc felt_inverts trivial,
      bind_many ext3_inverts (fun _ _ => trivial) h.finalPoly.symm,
      bind_read hIn, bind_read hSt]
    rfl
  · simp only [hpc, ↓reduceIte] at hpp
    simp only [List.append_assoc, encMany_logArity, ↓reduceIte,
      bind_enc u8_inverts (show compactVersion < 256 by decide),
      show (compactVersion == compactVersion) = true from beq_self_eq_true _, bind_ensure_true,
      hcap, bind_read (activeBits_enc h.active), hact,
      bind_many u8_inverts h.logDegrees_lt h.logDegrees_size.symm,
      bind_many ext3_inverts (fun _ _ => trivial) h.accs.symm,
      bind_enc digest_inverts trivial,
      bind_read (oodRound_enc h.stage1), bind_read (oodRound_enc h.stage2),
      bind_read (oodRound_enc h.quotient), bind_read (oodRound_enc hpp),
      bind_enc u8_inverts h.rounds,
      bind_many u8_inverts (fun a ha => by
        obtain ⟨s, hs, rfl⟩ := Array.mem_map.mp ha
        exact h.arity_lt s hs) Array.size_map.symm,
      har', bind_many digest_inverts (fun _ _ => trivial) h.commits.symm,
      bind_many felt_inverts (fun _ _ => trivial) h.pows.symm,
      bind_enc felt_inverts trivial,
      bind_many ext3_inverts (fun _ _ => trivial) h.finalPoly.symm,
      bind_read hIn, bind_read hSt]
    rfl

/-- **The compact decoder reads back the compact encoder** for every proof with the lengths of
the layout. -/
theorem decodeCompactV6_encodeCompactV6 {sh : CompactShape} {p : ShardProof}
    (h : CompactFits sh p) : decodeCompactV6 sh (encodeCompactV6 p) = some p := by
  have hr : run (compactProof sh prunedHashes prunedHashes) (encodeCompactV6 p) = some p :=
    run_mk (by simpa using compactProof_enc h [])
  unfold decodeCompactV6 decodeCompactWith
  rw [hr]
  simp [encodeCompactV6]

end Cryptix.CertiFRI.P3.Wire
