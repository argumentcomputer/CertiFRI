import CryptixProofs.CertiFRI.Exec.Stark.Link
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookups
import Cryptix.CertiFRI.Stark.Pinned

/-!
# The opening at the pinning point explains the pinned values

Under stage-1 pinning (`Cryptix/CertiFRI/Stark/Pinned.lean`) the opening proof of a shard opens the main
matrix and the fixed matrix of every active circuit at three points: `ζ`, the successor of `ζ`,
and the pinning point `z₀`, whose values were fixed before the lookup challenges. This file shows
what that third point buys, in the Johnson regime.

If the opening claims of the shard do not fail, every height has one agreement set on which every
claimed column decodes to one polynomial (`exists_decoder_of_not_claimsFail`, `decodeOnSet_eq`).
The decoded columns of an active circuit form a tuple of its Johnson ball whose values at `ζ` and
its successor are the opened rows, and whose `pre` and `main` columns take at `z₀` the values the
verifier absorbed before `β`. So the Johnson-ball member that the constraint argument produces is
the one the pinned values select.

## Contents

* `fixedShapesPinned`, `starkShapePinned`: the shape of the pinned opening claims: the main matrix
  and the fixed matrix of an active circuit have three points, everything else as `starkShape`.
  `forget_starkShapePinned`: up to the number of points, the two shapes are the same, so the first
  domain, the widths and the heights are those of `starkShape`.
* `claimShape_openingClaimsPinned`, `widthsUniform_openingClaimsPinned`: the claims of a shard
  that passes the shape check and whose pinned values have the layout of its bitmap.
* `pinningPointOk_model`: a point accepted by `pinningPointOk` lies off the coset of every active
  circuit.
* `pinVals`, `PinOk`: the pinned values in the model, and the condition that a tuple takes them
  at `z₀` on its `pre` and `main` coordinates.
* `claimsFail_of_zetaFailJPinned`: **if a shard passes its pinned checks while, for some active
  circuit, every Johnson-ball tuple that takes the pinned values at `z₀` fails the check at `ζ`,
  its pinned opening claims fail.**
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

/-! ## The shape of the pinned claims -/

section ShapePinned

variable {F D : Type}

/-- The shapes of the fixed traces under pinning: one per circuit that has one, opened at three
points for an active circuit and at one for an inactive one. -/
def fixedShapesPinned (sys : System F D) (act : List ℕ) (logDegrees : Array ℕ) :
    List MatrixShape :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else
      match act.idxOf? ci with
      | some pos =>
        some ⟨logDegrees.getD pos 0, (sys.circuits.getD ci default).preprocessedWidth, 3⟩
      | none =>
        some ⟨Nat.log2 (sys.circuits.getD ci default).preprocessedHeight,
          (sys.circuits.getD ci default).preprocessedWidth, 1⟩

/-- **The shape of the pinned opening claims of a proof**: that of `starkShape`, with the main
traces and the fixed traces of the active circuits opened at three points. -/
def starkShapePinned (sys : System F D) (d : ℕ) (active : Array Bool) (logDegrees : Array ℕ) :
    ClaimShape :=
  [traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).mainWidth) 3,
    traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).stage2Width) 2,
    traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).quotientDegree * d) 1]
    ++ match sys.preprocessedCommit with
      | some _ => [fixedShapesPinned sys (activeIndices active) logDegrees]
      | none => []

/-- A matrix shape without its number of points. -/
def shapeForget (m : MatrixShape) : ℕ × ℕ := (m.logDegree, m.width)

/-- **The pinned shape is `starkShape` up to the number of points.** -/
theorem forget_starkShapePinned (sys : System F D) (d : ℕ) (active : Array Bool)
    (logDegrees : Array ℕ) :
    (starkShapePinned sys d active logDegrees).map (·.map shapeForget) =
      (starkShape sys d active logDegrees).map (·.map shapeForget) := by
  have htr : ∀ (w : ℕ → ℕ) (n n' : ℕ),
      (traceShapes (activeIndices active) logDegrees w n).map shapeForget =
        (traceShapes (activeIndices active) logDegrees w n').map shapeForget := by
    intro w n n'
    simp [traceShapes, shapeForget]
  have hfix : (fixedShapesPinned sys (activeIndices active) logDegrees).map shapeForget =
      (fixedShapes sys (activeIndices active) logDegrees).map shapeForget := by
    rw [fixedShapesPinned, fixedShapes, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr rfl fun ci _ => ?_
    split
    · rfl
    · cases (activeIndices active).idxOf? ci <;> rfl
  simp only [starkShapePinned, starkShape, List.map_append, List.map_cons, List.map_nil]
  rw [htr _ 3 2]
  cases sys.preprocessedCommit with
  | none => rfl
  | some _ => simp only [List.map_cons, List.map_nil, hfix]

/-- The first domain of the pinned shape is that of `starkShape`. -/
theorem logMaxHeight_starkShapePinned (sys : System F D) (d lb : ℕ) (active : Array Bool)
    (logDegrees : Array ℕ) :
    logMaxHeight lb (starkShapePinned sys d active logDegrees) =
      logMaxHeight lb (starkShape sys d active logDegrees) := by
  have h := congrArg (fun s : List (List (ℕ × ℕ)) => (s.flatten.map fun m => m.1 + lb))
    (forget_starkShapePinned sys d active logDegrees)
  simp only [← List.map_flatten, List.map_map] at h
  unfold logMaxHeight
  rw [show (fun m : MatrixShape => m.logDegree + lb) =
    (fun m : ℕ × ℕ => m.1 + lb) ∘ shapeForget from rfl, ← List.map_map, ← List.map_map]
  exact congrArg (List.foldr max 0) (by simpa only [List.map_map] using h)

/-- Every matrix of the pinned shape has the height and the width of a matrix of `starkShape`. -/
theorem exists_mem_starkShape_of_mem_pinned {sys : System F D} {d : ℕ} {active : Array Bool}
    {logDegrees : Array ℕ} {m : MatrixShape}
    (hm : m ∈ (starkShapePinned sys d active logDegrees).flatten) :
    ∃ m' ∈ (starkShape sys d active logDegrees).flatten,
      m'.logDegree = m.logDegree ∧ m'.width = m.width := by
  have hmem : shapeForget m ∈ ((starkShapePinned sys d active logDegrees).map
      (·.map shapeForget)).flatten := by
    rw [← List.map_flatten]
    exact List.mem_map_of_mem hm
  rw [forget_starkShapePinned, ← List.map_flatten] at hmem
  obtain ⟨m', hm', he⟩ := List.mem_map.mp hmem
  exact ⟨m', hm', congrArg Prod.fst he, congrArg Prod.snd he⟩

end ShapePinned

/-! ## Arrays -/

section Arrays

variable {EF : Type}

theorem rowsOk_push {rows : Array (Array EF)} {r : Array EF} {n w : ℕ}
    (h : rowsOk rows n w = true) (hr : r.size = w) : rowsOk (rows.push r) (n + 1) w = true := by
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h ⊢
  refine ⟨by rw [Array.size_push, h.1], fun x hx => ?_⟩
  rcases Array.mem_push.mp hx with hx | rfl
  · exact h.2 x hx
  · simpa using hr

theorem getD_push_of_lt {α : Type} {rows : Array α} {r d : α} {p : ℕ} (hp : p < rows.size) :
    (rows.push r).getD p d = rows.getD p d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hp,
    Array.getElem?_eq_getElem hp]

theorem getD_push_size {α : Type} {rows : Array α} {r d : α} :
    (rows.push r).getD rows.size d = r := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]

theorem getD_push_of_eq {α : Type} {rows : Array α} {r d : α} {p : ℕ} (hp : rows.size = p) :
    (rows.push r).getD p d = r := by
  subst hp; exact getD_push_size

theorem getD_map_of_lt {α β : Type} (f : α → β) (a : Array α) {i : ℕ} (hi : i < a.size)
    (d : α) (e : β) : (a.map f).getD i e = f (a.getD i d) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hi]
  rfl

theorem getD_ofFn {β : Type} {n : ℕ} (g : Fin n → β) {i : ℕ} (hi : i < n) (e : β) :
    (Array.ofFn g).getD i e = g ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi]
  rfl

theorem getD_extract {α : Type} {a : Array α} {s e j : ℕ} {d : α} (he : e ≤ a.size)
    (hj : j < e - s) : (a.extract s e).getD j d = a.getD (s + j) d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  have hj' : j < min e a.size - s := by rw [min_eq_left he]; exact hj
  simp [hj']


/-- An entry of an array of mapped arrays, with the empty array as default. -/
private theorem getD_map_mapP {α β : Type} (φ : α → β) (ms : Array (Array α)) (i : ℕ) :
    (ms.map fun row => row.map φ).getD i #[] = (ms.getD i #[]).map φ := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases ms[i]? with
  | none => exact Array.map_empty.symm
  | some a => rfl
end Arrays

/-! ## The pinned claims of a proof -/

section ClaimsPinned

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The pinned values of an active circuit have its pinned width. -/
theorem size_pins_of_shardPinsOk {sys : System F D} {active : Array Bool}
    {pins : Array (Array EF)} (h : shardPinsOk sys active pins = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices active).zipIdx) :
    (pins.getD pos #[]).size = pinnedWidth sys ci := by
  simp only [shardPinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 _ hp

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- Under `FixedOk`, the pinned fixed width of a circuit is its fixed width. -/
theorem pinnedFixedWidth_eq {sys : System F D} (hfixed : sys.FixedOk) (ci : ℕ) :
    pinnedFixedWidth sys ci = (sys.circuits.getD ci default).preprocessedWidth := by
  unfold pinnedFixedWidth
  split
  · rfl
  · next h => exact (hfixed ci (by simpa using h)).symm

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The fixed values among the pinned values of an active circuit have its fixed width. -/
theorem size_fixedPins {sys : System F D} (hfixed : sys.FixedOk) {active : Array Bool}
    {pins : Array (Array EF)} (h : shardPinsOk sys active pins = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices active).zipIdx) :
    ((pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci)).size =
      (sys.circuits.getD ci default).preprocessedWidth := by
  rw [Array.size_extract, size_pins_of_shardPinsOk h hp, pinnedWidth, pinnedFixedWidth_eq hfixed]
  omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- The main values among the pinned values of an active circuit have its main width. -/
theorem size_mainPins {sys : System F D} {active : Array Bool}
    {pins : Array (Array EF)} (h : shardPinsOk sys active pins = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices active).zipIdx) :
    ((pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size).size =
      (sys.circuits.getD ci default).mainWidth := by
  rw [Array.size_extract, size_pins_of_shardPinsOk h hp, pinnedWidth]
  omega

variable {IP CP : Type}

/-- **The pinned claims about the traces of an active circuit.** At the position of an active
circuit, the first three commitments of the pinned opening claims are those to the main traces,
the lookup traces and the quotients: the main trace at `ζ`, its successor and `z0`, with the
circuit's main values at `z0` as third row; the lookup trace at `ζ` and its successor; the quotient
at `ζ`. -/
theorem openingClaimsPinned_traces (sys : System F D) (proof : Proof F EF D IP CP)
    (ζ z0 : EF) (pins : Array (Array EF)) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) :
    (∃ ms, (openingClaimsPinned sys proof ζ z0 pins)[0]? = some ⟨proof.stage1Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ, z0]
          ((proof.stage1Opened.getD pos #[]).push
            ((pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size)))) ∧
      (∃ ms, (openingClaimsPinned sys proof ζ z0 pins)[1]? = some ⟨proof.stage2Commit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ]
          (proof.stage2Opened.getD pos #[]))) ∧
      ∃ ms, (openingClaimsPinned sys proof ζ z0 pins)[2]? = some ⟨proof.quotientCommit, ms⟩ ∧
        ms[pos]? = some (matrixOpening (proof.logDegrees.getD pos 0) [ζ]
          (proof.quotientOpened.getD pos #[])) :=
  ⟨⟨_, (Array.getElem?_append_left (show 0 < 3 by omega)).trans rfl, getElem?_map_zipIdx _ hp⟩,
    ⟨_, (Array.getElem?_append_left (show 1 < 3 by omega)).trans rfl, getElem?_map_zipIdx _ hp⟩,
    ⟨_, (Array.getElem?_append_left (show 2 < 3 by omega)).trans rfl, getElem?_map_zipIdx _ hp⟩⟩

/-- **The pinned claims about the fixed trace of an active circuit.** If the system has a
commitment to fixed traces and the active circuit `ci` has a fixed trace, the fourth commitment
of the pinned opening claims is that commitment, and its matrix at the position
`fixedRank sys ci` holds the rows opened on the fixed trace of `ci` at `ζ` and its successor, and
the circuit's fixed values at `z0`. -/
theorem openingClaimsPinned_fixed (sys : System F D) (proof : Proof F EF D IP CP)
    (ζ z0 : EF) (pins : Array (Array EF)) {root : D}
    (hroot : sys.preprocessedCommit = some root) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices proof.active).zipIdx) (hci : ci < sys.circuits.size)
    (hsome : sys.preprocessedIndices.getD ci none ≠ none) :
    ∃ ms, (openingClaimsPinned sys proof ζ z0 pins)[3]? = some ⟨root, ms⟩ ∧
      ms[fixedRank sys ci]? = some (matrixOpening (proof.logDegrees.getD pos 0)
        [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ, z0]
        ((preprocessedRows sys proof ci).push
          ((pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci)))) := by
  have hidx : (activeIndices proof.active).idxOf? ci = some pos :=
    idxOf?_of_mem_zipIdx (List.Nodup.filter _ List.nodup_range) hp
  have key : ∀ a b c d : CommitmentOpening EF D, (#[a, b, c] ++ #[d])[3]? = some d :=
    fun _ _ _ _ => rfl
  simp only [openingClaimsPinned, hroot]
  refine ⟨_, key _ _ _ _, ?_⟩
  · rw [List.getElem?_toArray]
    refine getElem?_filterMap_range _ _ (fun c => ?_) hci ?_
    · rcases sys.preprocessedIndices.getD c none with _ | slot
      · rfl
      · cases List.idxOf? c (activeIndices proof.active) <;> rfl
    · rw [ite_eq_right (by rw [Option.isNone_iff_eq_none]; exact hsome), hidx]

/-- **The opening points of the pinned claims.** Every opening point of a matrix of the pinned
claims is `ζ`, the successor of `ζ` on the trace domain of that matrix, or `z0`; and `z0` is only
an opening point of matrices of the height of an active circuit. -/
theorem point_of_mem_openingClaimsPinned (sys : System F D) (proof : Proof F EF D IP CP)
    (ζ z0 : EF) (pins : Array (Array EF)) {c : CommitmentOpening EF D}
    (hc : c ∈ openingClaimsPinned sys proof ζ z0 pins) {m : MatrixOpening EF}
    (hm : m ∈ c.matrices) {po : PointOpening EF} (hpo : po ∈ m.points) :
    po.point = ζ ∨ po.point = nextPoint (F := F) m.logDegree ζ ∨
      (po.point = z0 ∧ ∃ pos < (activeIndices proof.active).length,
        m.logDegree = proof.logDegrees.getD pos 0) := by
  have key : ∀ (k : ℕ) (pts : List EF) (rows : Array (Array EF)),
      (∀ x ∈ pts, x = ζ ∨ x = nextPoint (F := F) k ζ ∨
        (x = z0 ∧ ∃ pos < (activeIndices proof.active).length,
          k = proof.logDegrees.getD pos 0)) →
      po ∈ (matrixOpening k pts rows).points →
        po.point = ζ ∨ po.point = nextPoint (F := F) (matrixOpening k pts rows).logDegree ζ ∨
          (po.point = z0 ∧ ∃ pos < (activeIndices proof.active).length,
            (matrixOpening k pts rows).logDegree = proof.logDegrees.getD pos 0) :=
    fun k pts rows hpts h => hpts _ (point_mem_of_mem_matrixOpening h)
  have h3 : ∀ pos < (activeIndices proof.active).length, ∀ x ∈
      [ζ, nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ, z0],
      x = ζ ∨ x = nextPoint (F := F) (proof.logDegrees.getD pos 0) ζ ∨
        (x = z0 ∧ ∃ pos' < (activeIndices proof.active).length,
          proof.logDegrees.getD pos 0 = proof.logDegrees.getD pos' 0) := by
    intro pos hpos x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨rfl, pos, hpos, rfl⟩)
  have h2 : ∀ k : ℕ, ∀ x ∈ [ζ, nextPoint (F := F) k ζ],
      x = ζ ∨ x = nextPoint (F := F) k ζ ∨
        (x = z0 ∧ ∃ pos < (activeIndices proof.active).length,
          k = proof.logDegrees.getD pos 0) := by
    intro k x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have h1 : ∀ k : ℕ, ∀ x ∈ [ζ], x = ζ ∨ x = nextPoint (F := F) k ζ ∨
      (x = z0 ∧ ∃ pos < (activeIndices proof.active).length,
        k = proof.logDegrees.getD pos 0) := by
    intro k x hx
    exact Or.inl (by simpa using hx)
  have hlt : ∀ p ∈ (activeIndices proof.active).zipIdx,
      p.2 < (activeIndices proof.active).length := fun p hp =>
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
  simp only [openingClaimsPinned, Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨⟨ci, pos⟩, hp, rfl⟩ := hm
    exact key _ _ _ (h3 pos (hlt _ hp)) hpo
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    exact key _ _ _ (h2 _) hpo
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    exact key _ _ _ (h1 _) hpo
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, -, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact key _ _ _ (h3 pos (hlt _ (mem_zipIdx_of_idxOf? hidx))) hpo
        | none =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          exact key _ _ _ (h1 _) hpo
    · exact absurd hc (Array.not_mem_empty c)

/-- `claimShape_openingClaimsPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem claimShape_openingClaimsPinnedWith {qlog : Circuit F → ℕ}
    (sys : System F D) (proof : Proof F EF D IP CP)
    (h : shapeOkWith qlog sys proof = true) (hfixed : sys.FixedOk) (ζ z0 : EF)
    (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) :
    claimShape (openingClaimsPinned sys proof ζ z0 pins) =
      starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) proof.active
        proof.logDegrees := by
  have h1 : ((activeIndices proof.active).zipIdx.map fun (p : ℕ × ℕ) =>
        matrixOpening (proof.logDegrees.getD p.2 0)
          [ζ, nextPoint (F := F) (proof.logDegrees.getD p.2 0) ζ, z0]
          ((proof.stage1Opened.getD p.2 #[]).push
            ((pins.getD p.2 #[]).extract (pinnedFixedWidth sys p.1)
              (pins.getD p.2 #[]).size))).map
        (fun m => (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)) =
      traceShapes (activeIndices proof.active) proof.logDegrees
        (fun ci => (sys.circuits.getD ci default).mainWidth) 3 := by
    rw [List.map_map, traceShapes]
    refine List.map_congr_left fun p hp => ?_
    exact shape_matrixOpening _ (List.cons_ne_nil _ _)
      (rowsOk_push (rowsOk_of_shapeOkWith (qlog := qlog) h hp).1 (size_mainPins hpins hp))
  have h2 := map_shape_traces (activeIndices proof.active) proof.logDegrees proof.stage2Opened
    (fun k => [ζ, nextPoint (F := F) k ζ]) (fun ci => (sys.circuits.getD ci default).stage2Width)
    2 (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp => (rowsOk_of_shapeOkWith (qlog := qlog) h hp).2.1
  have h3 := map_shape_traces (activeIndices proof.active) proof.logDegrees proof.quotientOpened
    (fun _ => [ζ])
    (fun ci => (sys.circuits.getD ci default).quotientDegree *
      ExtensionOps.degree (F := F) (EF := EF)) 1
    (fun _ => ⟨List.cons_ne_nil _ _, rfl⟩) fun p hp => (rowsOk_of_shapeOkWith (qlog := qlog) h hp).2.2.1
  simp only [openingClaimsPinned, claimShape, starkShapePinned]
  cases sys.preprocessedCommit with
  | none =>
    simp only [Array.append_empty, List.append_nil, List.map_cons, List.map_nil]
    rw [← h1, ← h2, ← h3]
  | some c =>
    simp only [Array.toList_append, List.map_append, List.map_cons, List.map_nil]
    rw [← h1, ← h2, ← h3, List.map_filterMap, fixedShapesPinned]
    refine congrArg (fun x => _ ++ [x]) (List.filterMap_congr rfl fun ci hci => ?_)
    by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
    · rw [ite_eq_left hn, ite_eq_left hn]
      rfl
    · rw [ite_eq_right hn, ite_eq_right hn]
      rw [Bool.not_eq_true] at hn
      cases hidx : (activeIndices proof.active).idxOf? ci with
      | some pos =>
        have hp := mem_zipIdx_of_idxOf? hidx
        exact congrArg some (shape_matrixOpening _ (List.cons_ne_nil _ _)
          (rowsOk_push ((rowsOk_of_shapeOkWith (qlog := qlog) h hp).2.2.2 hn) (size_fixedPins hfixed hpins hp)))
      | none =>
        exact congrArg some (shape_matrixOpening _ (List.cons_ne_nil _ _)
          (rowsOk_fixed_of_shapeOkWith (qlog := qlog) h (List.mem_range.mp hci)
            (List.idxOf?_eq_none_iff.mp hidx) hn))

/-- **The pinned opening claims of a proof** that passes the shape check, with pinned values of
the layout of its bitmap, have the shape `starkShapePinned`. -/
theorem claimShape_openingClaimsPinned (sys : System F D) (proof : Proof F EF D IP CP)
    (h : shapeOk sys proof = true) (hfixed : sys.FixedOk) (ζ z0 : EF) (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) :
    claimShape (openingClaimsPinned sys proof ζ z0 pins) =
      starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) proof.active
        proof.logDegrees :=
  claimShape_openingClaimsPinnedWith (qlog := Stark.quotientLog) (sys := sys) (proof := proof)
    (h := h) (hfixed := hfixed) (ζ := ζ) (z0 := z0) (pins := pins) (hpins := hpins) ..

/-- `exists_rowsOk_of_mem_openingClaimsPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem exists_rowsOk_of_mem_openingClaimsPinnedWith {qlog : Circuit F → ℕ}
    {sys : System F D} {proof : Proof F EF D IP CP}
    (h : Stark.shapeOkWith qlog sys proof = true) (hfixed : sys.FixedOk) {ζ z0 : EF}
    {pins : Array (Array EF)} (hpins : shardPinsOk sys proof.active pins = true)
    {c : CommitmentOpening EF D} (hc : c ∈ openingClaimsPinned sys proof ζ z0 pins)
    {m : MatrixOpening EF} (hm : m ∈ c.matrices) :
    ∃ k points rows count w, m = matrixOpening k points rows ∧ rowsOk rows count w = true := by
  simp only [openingClaimsPinned, Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact ⟨_, _, _, _, _, rfl, rowsOk_push (rowsOk_of_shapeOkWith (qlog := qlog) h hp).1 (size_mainPins hpins hp)⟩
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact ⟨_, _, _, _, _, rfl, (rowsOk_of_shapeOkWith (qlog := qlog) h hp).2.1⟩
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact ⟨_, _, _, _, _, rfl, (rowsOk_of_shapeOkWith (qlog := qlog) h hp).2.2.1⟩
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, hci, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        rw [Bool.not_eq_true] at hn
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          have hp := mem_zipIdx_of_idxOf? hidx
          exact ⟨_, _, _, _, _, hm.symm,
            rowsOk_push ((rowsOk_of_shapeOkWith (qlog := qlog) h hp).2.2.2 hn) (size_fixedPins hfixed hpins hp)⟩
        | none =>
          rw [hidx, Option.some.injEq] at hm
          exact ⟨_, _, _, _, _, hm.symm,
            rowsOk_fixed_of_shapeOkWith (qlog := qlog) h hci (List.idxOf?_eq_none_iff.mp hidx) hn⟩
    · exact absurd hc (Array.not_mem_empty c)

/-- Every matrix of the pinned claims of a proof that passes the shape check, with pinned values
of the layout of its bitmap, is given by rows that pass `rowsOk`. -/
theorem exists_rowsOk_of_mem_openingClaimsPinned {sys : System F D} {proof : Proof F EF D IP CP}
    (h : Stark.shapeOk sys proof = true) (hfixed : sys.FixedOk) {ζ z0 : EF}
    {pins : Array (Array EF)} (hpins : shardPinsOk sys proof.active pins = true)
    {c : CommitmentOpening EF D} (hc : c ∈ openingClaimsPinned sys proof ζ z0 pins)
    {m : MatrixOpening EF} (hm : m ∈ c.matrices) :
    ∃ k points rows count w, m = matrixOpening k points rows ∧ rowsOk rows count w = true :=
  exists_rowsOk_of_mem_openingClaimsPinnedWith (qlog := Stark.quotientLog) (h := h)
    (hfixed := hfixed) (hpins := hpins) (hc := hc) (hm := hm) ..

/-- `widthsUniform_openingClaimsPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem widthsUniform_openingClaimsPinnedWith {qlog : Circuit F → ℕ}
    (sys : System F D) (proof : Proof F EF D IP CP)
    (h : shapeOkWith qlog sys proof = true) (hfixed : sys.FixedOk) (ζ z0 : EF)
    (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) :
    widthsUniform (openingClaimsPinned sys proof ζ z0 pins) = true := by
  rw [widthsUniform, Array.all_eq_true_iff_forall_mem]
  intro c hc
  rw [Array.all_eq_true_iff_forall_mem]
  intro m hm
  obtain ⟨k, points, rows, count, w, rfl, hrows⟩ :=
    exists_rowsOk_of_mem_openingClaimsPinnedWith (qlog := qlog) h hfixed hpins hc hm
  exact uniform_matrixOpening k points hrows

/-- The pinned claims of a proof that passes the shape check, with pinned values of the layout of
its bitmap, have as many values at every point of a matrix as at its first. -/
theorem widthsUniform_openingClaimsPinned (sys : System F D) (proof : Proof F EF D IP CP)
    (h : shapeOk sys proof = true) (hfixed : sys.FixedOk) (ζ z0 : EF) (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) :
    widthsUniform (openingClaimsPinned sys proof ζ z0 pins) = true :=
  widthsUniform_openingClaimsPinnedWith (qlog := Stark.quotientLog) (sys := sys) (proof := proof)
    (h := h) (hfixed := hfixed) (ζ := ζ) (z0 := z0) (pins := pins) (hpins := hpins) ..

end ClaimsPinned

/-! ## The pinned link -/

section LinkPinned

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
  {com : Compiled.Committed K D}

/-- **A point accepted by `pinningPointOk` is off the cosets of the active circuits**: it is not
zero, and for every active circuit whose coset exists in the field it is not a point of the coset
the circuit's columns are committed on. -/
theorem pinningPointOk_model {IP CP : Type} (M : StarkModel F EF K) (lb : ℕ)
    (proof : Proof F EF D IP CP) (z0 : EF) (h : pinningPointOk lb proof z0 = true) :
    M.ext.toModel z0 ≠ 0 ∧ ∀ pos < (activeIndices proof.active).length,
      proof.logDegrees.getD pos 0 + lb ≤ TwoAdicOps.twoAdicity (F := F) →
        M.ext.toModel z0 ∉ M.coset (proof.logDegrees.getD pos 0 + lb) := by
  rw [pinningPointOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  refine ⟨fun hz => ?_, fun pos hpos htwo hmem => ?_⟩
  · have hb : (z0 == 0) = true := (M.ext.beq_iff _ _).mpr (by rw [hz, M.ext.map_zero])
    rw [hb] at h0
    cases h0
  · have h1 := hall pos (List.mem_range.mpr hpos)
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h1
    set n := proof.logDegrees.getD pos 0 + lb
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have hprim : IsPrimitiveRoot (M.gen n) (2 ^ n) := M.generator n htwo
    have hun : M.ext.toModel
        (z0 * ExtensionOps.embed (TwoAdicOps.cosetShift (F := F))⁻¹) = M.gen n ^ i := by
      rw [M.ext.map_mul, M.embed, M.base.map_inv, ← hi]
      change M.shift * M.gen n ^ i * M.shift⁻¹ = _
      have hs : M.shift ≠ 0 := M.shift_ne
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    have hb : (fieldPowTwo (z0 * ExtensionOps.embed (TwoAdicOps.cosetShift (F := F))⁻¹) n == 1)
        = true := by
      refine (M.ext.beq_iff _ _).mpr ?_
      rw [toModel_fieldPowTwo, hun, M.ext.map_one, ← pow_mul, mul_comm, pow_mul,
        hprim.pow_eq_one, one_pow]
    rw [hb] at h1
    cases h1.2

/-- The pinned values of a shard, in the model: value `i` of the active circuit at position
`pos`, in the layout fixed columns then main columns. -/
noncomputable def pinVals (M : StarkModel F EF K) (pins : Array (Array EF)) (pos i : ℕ) : K :=
  M.ext.toModel ((pins.getD pos #[]).getD i 0)

variable (sys) in
/-- **A tuple takes the pinned values at `z`**: on the `pre` and `main` coordinates of the active
circuit `p`, its polynomials take at `z` the values `y p.2`. -/
def PinOk (z : K) (y : ℕ → ℕ → K) (p : ℕ × ℕ) (f : ℕ → K[X]) : Prop :=
  ∀ i < w1 (sys.circuits.getD p.1 default), (f i).eval z = y p.2 i

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- `PinOk` reads only the `pre` and `main` coordinates. -/
theorem okReads_pinOk (z : K) (y : ℕ → ℕ → K) : OkReads sys (PinOk sys z y) :=
  fun p f g hfg h i hi => by
    rw [← hfg i (lt_of_lt_of_le hi (w1_le_w12 _))]
    exact h i hi

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] in
/-- The dimensions of a batch of the pinned shape are those of `starkShape`. -/
theorem batchDims_starkShapePinned (d lb : ℕ) (active : Array Bool) (logDegrees : Array ℕ)
    (b : ℕ) :
    batchDims lb ((starkShapePinned sys d active logDegrees).getD b []) =
      batchDims lb ((starkShape sys d active logDegrees).getD b []) := by
  have h := congrArg (fun s : List (List (ℕ × ℕ)) => s.getD b [])
    (forget_starkShapePinned sys d active logDegrees)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  have key : ∀ mats : List MatrixShape, batchDims lb mats =
      ((mats.map shapeForget).map fun x => (⟨x.2, x.1 + lb⟩ : Dimensions)).toArray := by
    intro mats
    simp [batchDims, shapeForget]
  rw [key, key]
  simp only [List.getD_eq_getElem?_getD]
  congr 2
  cases h1 : (starkShapePinned sys d active logDegrees)[b]? <;>
    cases h2 : (starkShape sys d active logDegrees)[b]? <;> simp_all

/-- `claimsFail_of_zetaFailJPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem claimsFail_of_zetaFailJPinnedWith {qlog : Circuit F → ℕ}
    [Inhabited D] {IP CP : Type}
    (hfixed : sys.FixedOk) (proof : Proof F EF D IP CP)
    (hshape : shapeOkWith qlog sys proof = true) (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) (β γ acc0 α ζ z0 : EF)
    (hcheck : constraintsOk sys proof β γ acc0 α ζ = true) (hzeta : zetaOk proof ζ = true)
    (hz0 : pinningPointOk sys.fri.logBlowup proof z0 = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShapePinned sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hoff : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ZetaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com proof.active
      proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α) (M.ext.toModel ζ)) :
    PcsRbr.ClaimsFail
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
            (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
            (claimValues (openingClaimsPinned sys proof ζ z0 pins))))
        com) := by
  by_contra hnf
  set S := starkShapePinned sys M.extData.d proof.active proof.logDegrees with hS
  set claims := openingClaimsPinned sys proof ζ z0 pins with hclaims
  have hsh : claimShape claims = S := by
    rw [hclaims, hS, (claimShape_openingClaimsPinnedWith (qlog := qlog)) sys proof hshape hfixed ζ z0 pins hpins,
      M.degree_eq]
  have huni : widthsUniform claims = true :=
    widthsUniform_openingClaimsPinnedWith (qlog := qlog) sys proof hshape hfixed ζ z0 pins hpins
  have htwoS : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) := by
    rw [← logMaxHeight_starkShapePinned]; exact htwo
  -- No opening point lies in the coset of a column it is claimed for.
  have hpoint : ∀ r ∈ claimRefs sys.fri.logBlowup S,
      M.ext.toModel ((claimPoints claims).getD r.pointIdx 0) ∉ M.coset r.logHeight := by
    intro r hr
    rw [← hsh] at hr
    obtain ⟨c, hc, m, hm, po, hpo, hh, hpt⟩ :=
      exists_point_of_mem_claimRefs sys.fri.logBlowup claims hr 0
    have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈ S.flatten := by
      rw [← hsh]
      exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    obtain ⟨m', hm', hdeg', -⟩ := exists_mem_starkShape_of_mem_pinned hmem
    have hoff' := hoff _ hm'
    rw [hdeg'] at hoff'
    rw [hpt, hh]
    rcases point_of_mem_openingClaimsPinned sys proof ζ z0 pins hc hm hpo with h | h | ⟨h, pos,
      hpos, hk⟩
    · rw [h]
      exact hoff'.1
    · rw [h, nextPoint, M.ext.map_mul, M.embed]
      exact hoff'.2
    · rw [h, hk]
      refine (pinningPointOk_model M sys.fri.logBlowup proof z0 hz0).2 pos hpos ?_
      rw [← hk]
      exact (Cryptix.CertiFRI.Exec.le_logMaxHeight hmem).trans htwo
  -- One agreement set per height explains every claim, through one decoder per height.
  have hsz : (claimPoints claims).size = (pointRefs sys.fri.logBlowup S).length := by
    rw [← hsh]; exact size_claimPoints _ _
  have hdec := exists_decoder_of_not_claimsFail (M := M) (com := com) sys.fri _ htwo hθρ _ _ _
    hsz hfinal hpoint hnf
  rcases hdec with ⟨Bsel, hdec⟩
  rcases hdec with ⟨Pf, hdec⟩
  have hPf := hdec.1
  have hagree := hdec.2
  clear hdec
  have heval : ∀ r ∈ claimRefs sys.fri.logBlowup (claimShape claims),
      (Pf ((claims.map (·.commitment)).getD r.batch default)
          (batchDims sys.fri.logBlowup ((claimShape claims).getD r.batch []))
          r.matrix r.col r.logHeight).eval
          (M.ext.toModel ((claimPoints claims).getD r.pointIdx 0)) =
        M.ext.toModel ((claimValues claims).getD r.valueIdx 0) := by
    rw [hsh]
    exact fun r hr => (hagree r hr).2.2.2
  have hdims : ∀ b, batchDims sys.fri.logBlowup ((claimShape claims).getD b []) =
      batchDims sys.fri.logBlowup
        ((starkShape sys M.extData.d proof.active proof.logDegrees).getD b []) := fun b => by
    rw [hsh, hS, batchDims_starkShapePinned]
  -- The circuit that fails for every pinned tuple of its Johnson ball.
  obtain ⟨⟨ci, pos⟩, hp, hall⟩ := hfail
  obtain ⟨hci, hnoCommit, hrows1, hrows2, hrowsPre, hrowsQ⟩ := shapeOk_activeWith (qlog := qlog) hshape hp
  obtain ⟨⟨ms0, hb0, hm0⟩, ⟨ms1, hb1, hm1⟩, ms2, hb2, hm2⟩ :=
    openingClaimsPinned_traces sys proof ζ z0 pins hp
  set c := sys.circuits.getD ci default with hc
  set k := proof.logDegrees.getD pos 0 with hk
  have hrows1' := rowsOk_push hrows1 (size_mainPins hpins hp)
  have hpos : pos < (activeIndices proof.active).length :=
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
  have hktwo : k + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwoS
  have hprim := M.generator k ((Nat.le_add_right _ _).trans hktwo)
  have hnext : M.ext.toModel (nextPoint (F := F) k ζ) = M.ext.toModel ζ * M.gen k := by
    rw [nextPoint, M.ext.map_mul, M.embed]
    rfl
  have hqw : c.quotientDegree * ExtensionOps.degree (F := F) (EF := EF) = qwOf M c := by
    rw [qwOf, M.degree_eq]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin (w12 c + qwOf M c) → K[X], ∀ i, w₀ i =
      decodeOnSet (Bsel (logMaxHeight sys.fri.logBlowup S - (k + sys.fri.logBlowup)))
        (2 ^ k)
        (circWord M sys com proof.active proof.logDegrees proof.stage1Commit
          proof.stage2Commit proof.quotientCommit (ci, pos) i) :=
    ⟨fun i => decodeOnSet (Bsel (logMaxHeight sys.fri.logBlowup S - (k + sys.fri.logBlowup)))
        (2 ^ k)
        (circWord M sys com proof.active proof.logDegrees proof.stage1Commit
          proof.stage2Commit proof.quotientCommit (ci, pos) i), fun _ => rfl⟩
  have hPfk : ∀ root dims mi col, Pf root dims mi col (k + sys.fri.logBlowup) =
      decodeOnSet (Bsel (logMaxHeight sys.fri.logBlowup S - (k + sys.fri.logBlowup)))
        (2 ^ k) (M.colWord com root dims mi col (k + sys.fri.logBlowup)) := by
    intro root dims mi col
    rw [hPf, Nat.add_sub_cancel]
  -- The fixed trace of the circuit, if it has one.
  have hfix : ∀ hsome : sys.preprocessedIndices.getD ci none ≠ none, ∃ root ms3,
      sys.preprocessedCommit = some root ∧ claims[3]? = some ⟨root, ms3⟩ ∧
      ms3[fixedRank sys ci]? = some (matrixOpening k
        [ζ, nextPoint (F := F) k ζ, z0]
        ((preprocessedRows sys proof ci).push
          ((pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci)))) ∧
      rowsOk ((preprocessedRows sys proof ci).push
          ((pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci))) 3
        c.preprocessedWidth = true := by
    intro hsome
    obtain ⟨root, hroot⟩ : ∃ root, sys.preprocessedCommit = some root := by
      cases hpc : sys.preprocessedCommit with
      | none => exact absurd (hnoCommit hpc) hsome
      | some root => exact ⟨root, rfl⟩
    obtain ⟨ms3, hb3, hm3⟩ := openingClaimsPinned_fixed sys proof ζ z0 pins hroot hp hci hsome
    exact ⟨root, ms3, hroot, hb3, hm3,
      rowsOk_push (hrowsPre hsome) (size_fixedPins hfixed hpins hp)⟩
  -- Every column of the circuit is named by a claim at the height of the circuit.
  have hcolClaim : ∀ i : Fin (w12 c + qwOf M c),
      ∃ r ∈ claimRefs sys.fri.logBlowup S,
      r.logHeight = k + sys.fri.logBlowup ∧
      circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
          proof.quotientCommit (ci, pos) i =
        M.colWord com ((claims.map (·.commitment)).getD r.batch default)
          (batchDims sys.fri.logBlowup (S.getD r.batch []))
          r.matrix r.col r.logHeight := by
    intro ⟨i, hi⟩
    by_cases h1 : i < c.preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn
        have hw : c.preprocessedWidth = 0 := hfixed ci (by rw [hn]; rfl)
        omega
      obtain ⟨root, ms3, hroot, hb3, hm3, hrows3⟩ := hfix hsome
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb3
        hm3 (p := 0) (x := ζ) rfl hrows3 h1
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      show circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (ci, pos) i = _
      rw [circWord_pre_eq M hroot h1, hcom, hrb, hrm, hrc, hrh, ← hsh, hdims]
    by_cases h2 : i < c.preprocessedWidth + c.mainWidth
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb0
        hm0 (p := 0) (x := ζ) (j := i - c.preprocessedWidth) rfl hrows1' (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : i = c.preprocessedWidth + (i - c.preprocessedWidth) := by omega
      show circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (ci, pos) i = _
      have hjm : i - c.preprocessedWidth < (sys.circuits.getD ci default).mainWidth := by
        rw [← hc]; omega
      rw [hi', circWord_main_eq M hjm, hcom, hrb, hrm, hrc, hrh, ← hsh, hdims]
    by_cases h3 : i < w12 c
    · have h3' : i < c.preprocessedWidth + c.mainWidth + c.stage2Width := h3
      obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb1
        hm1 (p := 0) (x := ζ) (j := i - c.preprocessedWidth - c.mainWidth) rfl hrows2
        (by omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : i = c.preprocessedWidth + c.mainWidth +
          (i - c.preprocessedWidth - c.mainWidth) := by omega
      show circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (ci, pos) i = _
      have hjs : i - c.preprocessedWidth - c.mainWidth <
          (sys.circuits.getD ci default).stage2Width := by
        rw [← hc]; omega
      rw [hi', circWord_stage2_eq M hjs, hcom, hrb, hrm, hrc, hrh, ← hsh, hdims]
    · obtain ⟨r, hr, hrb, hrm, hrc, hrh, hcom⟩ := exists_claimRef_col sys.fri.logBlowup huni hb2
        hm2 (p := 0) (x := ζ) (j := i - w12 c) rfl hrowsQ (by rw [hqw]; omega)
      rw [hsh] at hr
      refine ⟨r, hr, hrh, ?_⟩
      have hi' : i = w12 c + (i - w12 c) := by omega
      show circWord M sys com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (ci, pos) i = _
      rw [hi', circWord_quot_eq M, hcom, hrb, hrm, hrc, hrh, ← hsh, hdims]
  -- The decoded tuple lies in the Johnson ball of the circuit.
  have hball : InBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ (ci, pos) w₀ := by
    refine ⟨fun i => by rw [hw₀]; exact degree_decodeOnSet_lt _ _ _, ?_⟩
    by_cases hex : Nonempty (Fin (w12 c + qwOf M c))
    · obtain ⟨i₀⟩ := hex
      obtain ⟨r₀, hr₀, hrh₀, -⟩ := hcolClaim i₀
      obtain ⟨hBD, hB, -, -⟩ := hagree r₀ hr₀
      rw [hrh₀] at hBD hB
      refine ⟨_, hBD, hB, fun x hx i => ?_⟩
      obtain ⟨r, hr, hrh, hword⟩ := hcolClaim i
      obtain ⟨-, -, hag, -⟩ := hagree r hr
      have hx' : x ∈ Bsel (logMaxHeight sys.fri.logBlowup S - r.logHeight) := by
        rw [hrh]; exact hx
      have hPfr : Pf ((claims.map (·.commitment)).getD r.batch default)
          (batchDims sys.fri.logBlowup (S.getD r.batch []))
          r.matrix r.col r.logHeight = w₀ i := by
        rw [hw₀, hword, hPf, hrh, Nat.add_sub_cancel]
      rw [← hPfr, congrFun hword x]
      exact hag x hx'
    · refine ⟨M.coset (k + sys.fri.logBlowup), subset_rfl, ?_,
        fun x _ i => absurd ⟨i⟩ hex⟩
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1
  -- The rows opened at `ζ` and its successor are the rows without the pinned row.
  have hpush : ∀ {rows : Array (Array EF)} {r : Array EF} {w : ℕ}, rowsOk rows 2 w = true →
      ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
        ((rows.push r).map fun row => row.map M.ext.toModel).getD p #[] =
          (rows.map fun row => row.map M.ext.toModel).getD p #[] := by
    intro rows r w hrows p x hx
    have hp2 : p < 2 := by
      rcases p with _ | _ | p
      · omega
      · omega
      · simp at hx
    have hsz2 : rows.size = 2 := by
      simp only [rowsOk, Bool.and_eq_true, beq_iff_eq] at hrows; exact hrows.1
    rw [Array.map_push, getD_push_of_lt (by rw [Array.size_map, hsz2]; exact hp2)]
  have hx3 : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      [ζ, nextPoint (F := F) k ζ, z0][p]? = some x := by
    intro p x hx
    rcases p with _ | _ | p
    · exact hx
    · exact hx
    · simp at hx
  -- The decoded columns explain the opened rows.
  have hmain : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.mainWidth) fun j =>
          ((colsOfTuple c (qwOf M c) w₀).main j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [← hpush hrows1 p x hx,
      opened_rowWith M sys.fri.logBlowup Pf huni heval hb0 hm0 (hx3 p x hx) hrows1', hdims]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.mainWidth := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_main _ _ _ hj (by unfold w12; omega), hw₀, hPfk]
    dsimp only
    rw [circWord_main_eq M hj]
  have hs2 : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((proof.stage2Opened.getD pos #[]).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.stage2Width) fun j =>
          ((colsOfTuple c (qwOf M c) w₀).stage2 j.val).eval (M.ext.toModel x) := by
    intro p x hx
    rw [opened_rowWith M sys.fri.logBlowup Pf huni heval hb1 hm1 hx hrows2, hdims]
    refine Array.ext (by simp) fun j h₁ _ => ?_
    have hj : j < c.stage2Width := by simpa using h₁
    rw [Array.getElem_ofFn, Array.getElem_ofFn,
      colsOfTuple_stage2 _ _ _ hj (by unfold w12; omega), hw₀, hPfk]
    dsimp only
    rw [circWord_stage2_eq M hj]
  have hpre : ∀ (p : ℕ) (x : EF), [ζ, nextPoint (F := F) k ζ][p]? = some x →
      ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).getD p #[] =
        Array.ofFn (n := c.preprocessedWidth) fun j =>
          ((colsOfTuple c (qwOf M c) w₀).pre j.val).eval (M.ext.toModel x) := by
    intro p x hx
    by_cases hnone : sys.preprocessedIndices.getD ci none = none
    · have hw : c.preprocessedWidth = 0 := hfixed ci (by rw [hnone]; rfl)
      have hrows : preprocessedRows sys proof ci = #[] := by rw [preprocessedRows, hnone]
      rw [hrows, Array.map_empty, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
        Option.getD_none]
      exact Array.ext (by rw [Array.size_ofFn, hw]; rfl) fun i h₁ _ =>
        absurd h₁ (Nat.not_lt_zero i)
    · obtain ⟨root, ms3, hroot, hb3, hm3, hrows3⟩ := hfix hnone
      rw [← hpush (hrowsPre hnone) p x hx,
        opened_rowWith M sys.fri.logBlowup Pf huni heval hb3 hm3 (hx3 p x hx) hrows3, hdims]
      refine Array.ext (by simp) fun j h₁ _ => ?_
      have hj : j < c.preprocessedWidth := by simpa using h₁
      rw [Array.getElem_ofFn, Array.getElem_ofFn,
        colsOfTuple_pre _ _ _ hj (by unfold w12; omega), hw₀, hPfk]
      dsimp only
      rw [circWord_pre_eq M hroot hj]
  have hquot : ∀ i < c.quotientDegree * M.extData.d,
      (((proof.quotientOpened.getD pos #[]).getD 0 #[]).map M.ext.toModel).getD i 0 =
        ((colsOfTuple c (qwOf M c) w₀).quotient i).eval (M.ext.toModel ζ) := by
    intro i hi
    have h := opened_rowWith M sys.fri.logBlowup Pf huni heval hb2 hm2 (p := 0) (x := ζ)
      (w := c.quotientDegree * M.extData.d) rfl (by rw [M.degree_eq]; exact hrowsQ)
    rw [getD_map_mapP] at h
    rw [h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some,
      hdims, colsOfTuple_quotient _ _ _ (show i < qwOf M c from hi)
        (by have : i < qwOf M c := hi; omega), hw₀, hPfk]
    dsimp only
    rw [circWord_quot_eq M]
  -- The decoded tuple takes the pinned values at `z0`.
  have hpinok : PinOk sys (M.ext.toModel z0) (pinVals M pins) (ci, pos) (tupleAt w₀) := by
    intro i hi
    have hi1 : i < c.preprocessedWidth + c.mainWidth := hi
    have hsz : (pins.getD pos #[]).size = c.preprocessedWidth + c.mainWidth := by
      rw [size_pins_of_shardPinsOk hpins hp, pinnedWidth, pinnedFixedWidth_eq hfixed]
    have hpfw : pinnedFixedWidth sys ci = c.preprocessedWidth := pinnedFixedWidth_eq hfixed ci
    have hw12 : c.preprocessedWidth + c.mainWidth ≤ w12 c := w1_le_w12 c
    have hiw : i < w12 c + qwOf M c := by omega
    rw [show tupleAt w₀ i = w₀ ⟨i, hiw⟩ by simp [tupleAt, hiw], hw₀]
    dsimp only
    by_cases h1 : i < c.preprocessedWidth
    · have hsome : sys.preprocessedIndices.getD ci none ≠ none := by
        intro hn
        have hw : c.preprocessedWidth = 0 := hfixed ci (by rw [hn]; rfl)
        omega
      obtain ⟨root, ms3, hroot, hb3, hm3, hrows3⟩ := hfix hsome
      have h := opened_rowWith M sys.fri.logBlowup Pf huni heval hb3 hm3 (p := 2) (x := z0) rfl
        hrows3
      have hpsz : ((preprocessedRows sys proof ci).map fun row => row.map M.ext.toModel).size =
          2 := by
        have := hrowsPre hsome
        simp only [rowsOk, Bool.and_eq_true, beq_iff_eq] at this
        rw [Array.size_map]; exact this.1
      rw [Array.map_push, getD_push_of_eq hpsz, hdims] at h
      have hv := congrArg (fun a : Array K => a.getD i 0) h
      have hfs := size_fixedPins hfixed hpins hp
      rw [getD_map_of_lt _ _ (by rw [hfs]; exact h1) 0, getD_ofFn _ h1] at hv
      dsimp only at hv
      rw [circWord_pre_eq M hroot h1, ← hPfk, ← hv, pinVals, hpfw,
        getD_extract (by omega) (by omega), Nat.zero_add]
    · obtain ⟨j, rfl⟩ : ∃ j, i = c.preprocessedWidth + j := ⟨i - c.preprocessedWidth, by omega⟩
      have hj : j < c.mainWidth := by omega
      have h := opened_rowWith M sys.fri.logBlowup Pf huni heval hb0 hm0 (p := 2) (x := z0) rfl
        hrows1'
      have hpsz : ((proof.stage1Opened.getD pos #[]).map fun row => row.map M.ext.toModel).size =
          2 := by
        have := hrows1
        simp only [rowsOk, Bool.and_eq_true, beq_iff_eq] at this
        rw [Array.size_map]; exact this.1
      rw [Array.map_push, getD_push_of_eq hpsz, hdims] at h
      have hv := congrArg (fun a : Array K => a.getD j 0) h
      have hms := size_mainPins hpins hp
      rw [getD_map_of_lt _ _ (by rw [hms]; exact hj) 0, getD_ofFn _ hj] at hv
      dsimp only at hv
      rw [circWord_main_eq M hj, ← hPfk, ← hv, pinVals, hpfw,
        getD_extract (by omega) (by omega)]
  -- The executable check is the check on the decoded tuple.
  have hcirc := (circuitOk_iff M _ _ _ _ _ _ _ _ _ _ _ _).mp
    (List.all_eq_true.mp hcheck (ci, pos) hp)
  have key := (circuitCheck_iff_eval M.base.toModel M.extData c
    hprim.pow_eq_one (hprim.ne_zero (pow_ne_zero _ two_ne_zero)) _ _ _ _ _
    ((zetaOk_model M proof ζ hzeta).2 pos hpos)
    (colsOfTuple c (qwOf M c) w₀)
    (hpre 0 ζ rfl) (by have h := hpre 1 _ rfl; rwa [hnext] at h) (hmain 0 ζ rfl)
    (by have h := hmain 1 _ rfl; rwa [hnext] at h) (hs2 0 ζ rfl)
    (by have h := hs2 1 _ rfl; rwa [hnext] at h) hquot).mp hcirc
  have hpub : shardPublics M (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) pos =
      M.extData.publics (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (if pos = 0 then acc0 else proof.intermediateAccumulators.getD (pos - 1) 0))
        (M.ext.toModel (proof.intermediateAccumulators.getD pos 0)) := by
    rw [shardPublics, accIn, accOut, toModel_getD_array_map, toModel_getD_array_map,
      apply_ite M.ext.toModel]
  have hz := hall w₀ hball hpinok
  unfold CircZFail at hz
  dsimp only at hz
  rw [hpub] at hz
  exact hz key

/-- **The pinned link (Johnson regime).** Let a proof pass the shape check and the executable
constraint checks for `β, γ, acc0, α, ζ`, with `ζ` usable, `z0` accepted by `pinningPointOk`, the
pinned values `pins` of the layout of its bitmap, the first domain existing in the field, no column
shorter than the final height, `ζ` off the cosets of the proof, and the agreement `θ` above the
rate. If some active circuit fails the check at `ζ` for every tuple of its Johnson ball that takes
the pinned values at `z0` (`ZetaFailJW` with `PinOk`), then the pinned opening claims fail.

The claims at each height share one agreement set, on which every column decodes to one
polynomial. The decoded columns of the failing circuit form a tuple of its Johnson ball whose
values at `ζ` and its successor are the opened rows, which pass the executable check, and whose
`pre` and `main` columns take at `z0` the claimed values at `z0`, which are the pinned values: a
contradiction. -/
theorem claimsFail_of_zetaFailJPinned [Inhabited D] {IP CP : Type}
    (hfixed : sys.FixedOk) (proof : Proof F EF D IP CP)
    (hshape : shapeOk sys proof = true) (pins : Array (Array EF))
    (hpins : shardPinsOk sys proof.active pins = true) (β γ acc0 α ζ z0 : EF)
    (hcheck : constraintsOk sys proof β γ acc0 α ζ = true) (hzeta : zetaOk proof ζ = true)
    (hz0 : pinningPointOk sys.fri.logBlowup proof z0 = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (hfinal : ∀ m ∈ (starkShapePinned sys M.extData.d proof.active proof.logDegrees).flatten,
      sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hoff : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel ζ))
    (hfail : ZetaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ com proof.active
      proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel α) (M.ext.toModel ζ)) :
    PcsRbr.ClaimsFail
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).ldt
      (modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).shift θ
      ((modelParams M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).claims
        (view M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (firstMessage ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
            (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
            (claimValues (openingClaimsPinned sys proof ζ z0 pins))))
        com) :=
  claimsFail_of_zetaFailJPinnedWith (qlog := Stark.quotientLog) (hfixed := hfixed) (proof := proof)
    (hshape := hshape) (pins := pins) (hpins := hpins) (β := β) (γ := γ) (acc0 := acc0) (α := α)
    (ζ := ζ) (z0 := z0) (hcheck := hcheck) (hzeta := hzeta) (hz0 := hz0) (htwo := htwo)
    (hfinal := hfinal) (hθρ := hθρ) (hθ1 := hθ1) (hoff := hoff) (hfail := hfail) ..

end LinkPinned

end Cryptix.CertiFRI.Exec.Stark
