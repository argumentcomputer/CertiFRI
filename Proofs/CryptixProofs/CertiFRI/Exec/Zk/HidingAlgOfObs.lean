import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfMemo

/-!
# Empty observations of the concrete honest engine and layout

The claimed values of the opening claims are empty or not according to the sizes of the opened
values alone (`claimValSizes_openingClaimsZk`), and the honest opened values and those of a
laid-out view have the sizes of the zeros `zeroRef` at every challenge, when the opened fixed
traces have sizes that do not depend on the challenges (`PreFixed`; `sizes_honest`,
`sizes_lay`). The final polynomials are both given by their first `D` coefficients. The size of
the tensor schedule is that of `zeroRef` (`tensorSize0`), the same for every content.

* `obsEmptyEq_algOf`: `ObsEmptyEq` for two algebraic parts on the layout with opened values of
  the same sizes and final polynomials empty together;
* `obsEmptyEq_honest_lay`: **`ObsEmptyEq`** between the honest engine and any layout;
* `claimShapeEq_honest_lay`, `dimsLe_honest`, `memoShape_honest`, `dimsLe_lay`,
  `memoShape_lay`: the shape conditions of the memoized hybrid, from the same sizes.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The sizes of the claimed values -/

section ValSizes

variable {EF D : Type}

/-- The numbers of claimed values, batch by batch, matrix by matrix, point by point. -/
def claimValSizes (claims : Array (CommitmentOpening EF D)) : List (List (List ℕ)) :=
  claims.toList.map fun c => c.matrices.toList.map fun m =>
    m.points.toList.map fun p => p.values.size

theorem length_claimValues (claims : Array (CommitmentOpening EF D)) :
    (claimValues claims).toList.length =
      ((claimValSizes claims).map fun l => (l.map List.sum).sum).sum := by
  simp [claimValues, claimValSizes, List.length_flatMap, Function.comp_def]

/-- **The claimed values are empty according to their sizes alone.** -/
theorem claimValues_nil_iff {c c' : Array (CommitmentOpening EF D)}
    (h : claimValSizes c = claimValSizes c') :
    (claimValues c).toList = [] ↔ (claimValues c').toList = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, length_claimValues,
    length_claimValues, h]

theorem map_zip_snd {α β γ : Type} (f : β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map (fun p => f p.2) = (l₂.map f).take l₁.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l₁, _ :: l₂ => by simp [map_zip_snd f l₁ l₂]

/-- The sizes of the values of a matrix opened at `npts` points with rows of the sizes `sz`. -/
def openedValSizes (npts : ℕ) (sz : Array ℕ) : List ℕ := sz.toList.take npts

theorem valSizes_matrixOpening (k : ℕ) (pts : List EF) (rows : Array (Array EF)) :
    (matrixOpening k pts rows).points.toList.map (fun p => p.values.size) =
      openedValSizes pts.length (rows.map Array.size) := by
  simp only [matrixOpening, List.toList_toArray, List.map_map, Function.comp_def, openedValSizes,
    Array.toList_map]
  exact map_zip_snd Array.size pts rows.toList

end ValSizes

section Claims

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- **The sizes of the claimed values are fixed by the activation bitmap, the log trace heights
and the sizes of the opened values.** -/
theorem claimValSizes_openingClaimsZk (sys : System F D)
    (p p' : Proof F EF D InputProof CommitProof) (z z' : EF)
    (ha : p.active = p'.active) (hl : p.logDegrees = p'.logDegrees)
    (h1 : p.stage1Opened.map (·.map Array.size) = p'.stage1Opened.map (·.map Array.size))
    (h2 : p.stage2Opened.map (·.map Array.size) = p'.stage2Opened.map (·.map Array.size))
    (h3 : p.quotientOpened.map (·.map Array.size) = p'.quotientOpened.map (·.map Array.size))
    (h4 : p.preprocessedOpened.map (·.map Array.size) =
      p'.preprocessedOpened.map (·.map Array.size)) :
    claimValSizes (openingClaimsZk sys p z) = claimValSizes (openingClaimsZk sys p' z') := by
  have hs1 : ∀ i, (p.stage1Opened.getD i #[]).map Array.size =
      (p'.stage1Opened.getD i #[]).map Array.size := fun i => by
    rw [map_size_getD, map_size_getD, h1]
  have hs2 : ∀ i, (p.stage2Opened.getD i #[]).map Array.size =
      (p'.stage2Opened.getD i #[]).map Array.size := fun i => by
    rw [map_size_getD, map_size_getD, h2]
  have hs3 : ∀ i, (p.quotientOpened.getD i #[]).map Array.size =
      (p'.quotientOpened.getD i #[]).map Array.size := fun i => by
    rw [map_size_getD, map_size_getD, h3]
  have hpre : ∀ ci, (preprocessedRows sys p ci).map Array.size =
      (preprocessedRows sys p' ci).map Array.size := by
    intro ci
    unfold preprocessedRows
    cases sys.preprocessedIndices.getD ci none with
    | none => rfl
    | some slot => rw [map_size_getD, map_size_getD, h4]
  by_cases hm : usesAccMask (activeIndices p'.active).length <;>
  rcases hc : sys.preprocessedCommit with _ | c <;>
  simp only [claimValSizes, openingClaimsZk, minLogTraceHeight, maxLogTraceHeight, ha, hl, hm,
    hc, ↓reduceIte, Bool.false_eq_true, Array.toList_append, List.map_append, List.map_cons,
    List.map_nil, List.append_nil, List.map_map, Function.comp_def, valSizes_matrixOpening,
    hs1, hs2, hs3, List.length_cons, List.length_nil, List.map_filterMap] <;>
  (congr 1
   congr 1
   congr 1
   funext x
   split_ifs <;> (try cases List.idxOf? x (activeIndices p'.active)) <;>
     simp [valSizes_matrixOpening, hpre])

end Claims

/-! ## Algebraic parts on the layout -/

section AlgOf

/-- **`ObsEmptyEq` on the layout**, when the opened values have the same sizes at every pair of
challenges and the final polynomials are empty together. -/
theorem obsEmptyEq_algOf (pk : ProvingKey) (W : AlgWidths) (V V' : AlgValues)
    (hop : ∀ ch ch', openedSizes (V.opened ch) = openedSizes (V'.opened ch'))
    (hfin : ∀ ch sched betas, (V.finalPoly ch sched betas).toList = [] ↔
      (V'.finalPoly ch sched betas).toList = []) :
    ObsEmptyEq pk (algOf pk.pub W V) (algOf pk.pub W V') := by
  refine ⟨fun sr => claimValues_nil_iff ?_, hfin⟩
  have h := hop sr.ch sr.ch
  exact claimValSizes_openingClaimsZk pk.pub.sys _ _ _ _ rfl rfl (congrArg (·.2.2.1) h)
    (congrArg (·.2.2.2) h) (congrArg (·.1) h) (congrArg (·.2.1) h)

/-- Algebraic content with the opened values `op` and nothing else. -/
def openedVals (op : StarkChal → Opened) : AlgValues where
  stage1 _ _ := #[]
  stage2 _ _ _ _ := #[]
  accs _ _ := #[]
  quotient _ _ _ _ _ := #[]
  opened := op
  friRound _ _ _ _ _ := #[]
  finalPoly _ _ _ := #[]

/-- The size of the tensor schedule of opened values of the sizes of `op₀`. -/
def tensorSize0 (pk : ProvingKey) (op₀ : Opened) : ℕ :=
  tensorSizeOf pk ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ (openedVals fun _ => op₀)

variable (pk : ProvingKey) (W : AlgWidths) (op₀ : Opened)

theorem claimShape_of_sizes {op op' : Opened} (h : openedSizes op = openedSizes op')
    (sr sr' : StarkRun) :
    claimShape (claimsOfRun pk.pub sr op) = claimShape (claimsOfRun pk.pub sr' op') :=
  claimShape_openingClaimsZk pk.pub.sys _ _ _ _ rfl rfl (congrArg (·.2.2.1) h)
    (congrArg (·.2.2.2) h) (congrArg (·.1) h) (congrArg (·.2.1) h)

theorem claimValues_of_sizes {op op' : Opened} (h : openedSizes op = openedSizes op')
    (sr sr' : StarkRun) :
    (claimValues (claimsOfRun pk.pub sr op)).toList = [] ↔
      (claimValues (claimsOfRun pk.pub sr' op')).toList = [] :=
  claimValues_nil_iff (claimValSizes_openingClaimsZk pk.pub.sys _ _ _ _ rfl rfl
    (congrArg (·.2.2.1) h) (congrArg (·.2.2.2) h) (congrArg (·.1) h) (congrArg (·.2.1) h))

variable {V V' : AlgValues}

/-- Opened values of the sizes of `op₀` have fixed sizes. -/
theorem hop_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀) :
    ∀ ch ch', openedSizes (V.opened ch) = openedSizes (V.opened ch') :=
  fun ch ch' => (hV ch).trans (hV ch').symm

theorem tensorSizeOf_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀) :
    tensorSizeOf pk W V = tensorSize0 pk op₀ := by
  unfold tensorSize0 tensorSizeOf
  rw [show claimShape (friClaims pk (algOf pk.pub W V) refRun) =
      claimShape (friClaims pk (algOf pk.pub ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
        (openedVals fun _ => op₀)) refRun) from claimShape_of_sizes pk (hV _) _ _]

/-- **The shape condition `sh` of `MemoShape`** for opened values of the sizes of `op₀`, from
the claims of `op₀` at the reference run. -/
theorem hsh_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀)
    (h0 : 2 ≤ tensorNumChallenges (maxWidth (claimShape (claimsOfRun pk.pub refRun op₀))) ∧
      (claimValues (claimsOfRun pk.pub refRun op₀)).toList ≠ []) :
    ∀ st : StarkRun,
      2 ≤ tensorNumChallenges (maxWidth (claimShape (friClaims pk (algOf pk.pub W V) st))) ∧
        (claimValues (friClaims pk (algOf pk.pub W V) st)).toList ≠ [] := fun st =>
  ⟨by
    rw [show claimShape (friClaims pk (algOf pk.pub W V) st) =
      claimShape (claimsOfRun pk.pub refRun op₀) from claimShape_of_sizes pk (hV _) _ _]
    exact h0.1,
   fun he => h0.2 ((claimValues_of_sizes pk (hV st.ch) st refRun).mp he)⟩

/-- **`ObsEmptyEq` on the layout** for opened values of the sizes of `op₀` on both sides. -/
theorem obsEmptyEq_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀)
    (hV' : ∀ ch, openedSizes (V'.opened ch) = openedSizes op₀)
    (hfin : ∀ ch sched betas, (V.finalPoly ch sched betas).toList = [] ↔
      (V'.finalPoly ch sched betas).toList = []) :
    ObsEmptyEq pk (algOf pk.pub W V) (algOf pk.pub W V') :=
  obsEmptyEq_algOf pk W V V' (fun ch ch' => (hV ch).trans (hV' ch').symm) hfin

/-- **`ClaimShapeEq` and `SameDimsK` on the layout** for opened values of the sizes of `op₀` on
both sides. -/
theorem claimShapeEq_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀)
    (hV' : ∀ ch, openedSizes (V'.opened ch) = openedSizes op₀) :
    ClaimShapeEq pk (algOf pk.pub W V) (algOf pk.pub W V') ∧
      SameDimsK pk (algOf pk.pub W V) (algOf pk.pub W V') :=
  ⟨claimShapeEq_algOf pk W V V' fun ch => (hV ch).trans (hV' ch).symm,
    sameDimsK_algOf pk W V V'⟩

/-- **`DimsLe` on the layout** for opened values of the sizes of `op₀`. -/
theorem dimsLe_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    DimsLe pk (algOf pk.pub W V) (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSize0 pk op₀) := by
  rw [← tensorSizeOf_of_sizes pk W op₀ hV]
  exact dimsLe_algOf pk W V hfixed (hop_of_sizes op₀ hV)

/-- **`MemoShape` on the layout** for opened values of the sizes of `op₀`, with the salt table of
the first domain. -/
theorem memoShape_of_sizes (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape (claimsOfRun pk.pub refRun op₀))) ∧
      (claimValues (claimsOfRun pk.pub refRun op₀)).toList ≠ []) :
    MemoShape pk (algOf pk.pub W V) (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk op₀) := by
  rw [← tensorSizeOf_of_sizes pk W op₀ hV]
  exact memoShape_algOf pk W V h0 h1 h2 hfixed (hop_of_sizes op₀ hV)
    (hsh_of_sizes pk W op₀ hV hsh)

end AlgOf

/-! ## The sizes of the honest and the laid-out opened values -/

section Sizes

variable {n w S P R WR : ℕ}

/-- A row of `k` zeros. -/
def zeroRow (k : ℕ) : Array Ext := Array.replicate k GoldilocksExt3.zero

/-- **Opened values of zeros** of the sizes of the layout's columns, with the fixed traces
`pre`. -/
def zeroOpened (n S P WR : ℕ) (cl : Fin n → ColLayout w) (pre : Array (Array (Array Ext))) :
    Opened where
  stage1 := Array.ofFn fun c => #[zeroRow (cl c).main.length, zeroRow (cl c).main.length]
  stage2 := (Array.ofFn fun c =>
      #[zeroRow (cl c).stage2.length, zeroRow (cl c).stage2.length]) ++
    (if 1 < n then #[#[zeroRow (P * 3)]] else #[])
  quotient := (Array.ofFn fun (_ : Fin n) => #[zeroRow (S * 3)]) ++ #[#[zeroRow WR]]
  preprocessed := pre

theorem length_flat3 {m : ℕ} {α : Type} (f : Fin m → Fin 3 → α) : (flat3 f).length = m * 3 := by
  simp [flat3, List.length_flatMap]

theorem size_evalsAt (z : Fp3Model) (fs : List GoldilocksField[X]) :
    (evalsAt z fs).size = fs.length := by
  simp [evalsAt]

variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))

/-- The honest opened values have the sizes of the layout's columns. -/
theorem openedSizes_honestOpened (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
    (ch : StarkChal) :
    openedSizes (honestOpened C₀ numAt cl pre cls wt r ch) =
      openedSizes (zeroOpened n S P WR cl (pre ch)) := by
  unfold openedSizes honestOpened zeroOpened
  simp only [Array.map_append, Array.map_ofFn]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only
  · congr 1
    · congr 1
      funext c
      simp [zeroRow, size_evalsAt, slicePolys, length_flat3]
    · simp [zeroRow, size_evalsAt, randPolys]
  · congr 1
    funext c
    simp [zeroRow, size_evalsAt, mainPolys]
  · congr 1
    · congr 1
      funext c
      simp [zeroRow, size_evalsAt, lookPolys]
    · split <;> simp [zeroRow, size_evalsAt, maskPolys, length_flat3]

/-- The opened values of a laid-out view have the sizes of the layout's columns. -/
theorem openedSizes_viewVals {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (chs : StarkChal) :
    openedSizes ((viewVals cl logMax hgt pre v fri fin).opened chs) =
      openedSizes (zeroOpened n S P WR cl (pre chs)) := by
  unfold openedSizes viewVals zeroOpened
  simp only [Array.map_append, Array.map_ofFn]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only
  · congr 1
    · congr 1
      funext c
      simp [zeroRow, length_flat3]
    · simp [zeroRow]
  · congr 1
    funext c
    simp [zeroRow]
  · congr 1
    · congr 1
      funext c
      simp [zeroRow]
    · split <;> simp [zeroRow, length_flat3]

/-- The opened fixed traces have sizes that do not depend on the challenges. -/
def PreFixed (pre : StarkChal → Array (Array (Array Ext))) : Prop :=
  ∀ ch, (pre ch).map (·.map Array.size) = (pre refRun.ch).map (·.map Array.size)

theorem openedSizes_zeroOpened (hpre : PreFixed pre) (ch : StarkChal) :
    openedSizes (zeroOpened n S P WR cl (pre ch)) =
      openedSizes (zeroOpened n S P WR cl (pre refRun.ch)) := by
  unfold openedSizes
  rw [show (zeroOpened n S P WR cl (pre ch)).preprocessed = pre ch from rfl,
    show (zeroOpened n S P WR cl (pre refRun.ch)).preprocessed = pre refRun.ch from rfl, hpre ch]
  rfl

end Sizes

/-! ## The concrete engine and layout -/

section Concrete

variable {n w S P R WR kOpen mw mo nR : ℕ}
variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (claimsOf : WitBG n w P → ByteZk.Claims)

/-- The reference opened values: zeros of the sizes of the layout's columns. -/
abbrev zeroRef : Opened := zeroOpened n S P WR cl (pre refRun.ch)

/-- The honest opened values have the reference sizes. -/
theorem sizes_honest (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR) (ch : StarkChal) :
    openedSizes ((honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
      (claimsOf wt) wt r
      (honestFri (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
      (honestFin (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r)).opened ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  (openedSizes_honestOpened C₀ numAt cl pre (claimsOf wt) wt r ch).trans
    (openedSizes_zeroOpened cl pre hpre ch)

/-- The opened values of a laid-out view have the reference sizes. -/
theorem sizes_lay (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead)
    (ch : StarkChal) :
    openedSizes ((viewVals cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre v
      (layFri pk.pub v.2.2) (layFin D v.2.2)).opened ch) =
      openedSizes (zeroRef (S := S) (P := P) (WR := WR) cl pre) :=
  (openedSizes_viewVals cl pre _ _ v _ _ ch).trans (openedSizes_zeroOpened cl pre hpre ch)

theorem finalPoly_nil_iff_honest (wt : WitBG n w P) (r : Rand C₀ WR) (ch : StarkChal)
    (sched : TensorSchedule Ext) (betas : Array Ext) :
    (honestFin (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
        (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r ch sched
        betas).toList = [] ↔ D = 0 := by
  simp [honestFin]

theorem finalPoly_nil_iff_lay (b : FriRead) (ch : StarkChal) (sched : TensorSchedule Ext)
    (betas : Array Ext) : (layFin D b ch sched betas).toList = [] ↔ D = 0 := by
  simp [layFin]

/-- **`ObsEmptyEq` between the honest engine and any layout.** -/
theorem obsEmptyEq_honest_lay (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (algLay pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_of_sizes pk W _ (sizes_honest pk C₀ numAt cl pre L sc D claimsOf hpre wt r)
    (sizes_lay pk C₀ numAt cl pre L D hpre cls c v) fun ch sched betas =>
      (finalPoly_nil_iff_honest pk C₀ numAt L sc D claimsOf wt r ch sched betas).trans
        (finalPoly_nil_iff_lay D v.2.2 ch sched betas).symm

/-- **`ClaimShapeEq` and `SameDimsK` between the honest engine and any layout.** -/
theorem claimShapeEq_honest_lay (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk
        (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
          claimsOf wt r)
        (algLay pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk
        (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
          claimsOf wt r)
        (algLay pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_of_sizes pk W _ (sizes_honest pk C₀ numAt cl pre L sc D claimsOf hpre wt r)
    (sizes_lay pk C₀ numAt cl pre L D hpre cls c v)

/-- **`DimsLe` of the honest engine.** -/
theorem dimsLe_honest (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) :
    DimsLe pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  dimsLe_of_sizes pk W _ (sizes_honest pk C₀ numAt cl pre L sc D claimsOf hpre wt r) hfixed

/-- **`DimsLe` of any layout.** -/
theorem dimsLe_lay (hpre : PreFixed pre)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    DimsLe pk (algLay pk C₀ numAt cl pre L W D cls c v)
      (pubLogMaxHeight pk.pub) (pubSchedule pk.pub).length
      (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  dimsLe_of_sizes pk W _ (sizes_lay pk C₀ numAt cl pre L D hpre cls c v) hfixed

/-- **`MemoShape` of the honest engine**, with the salt table of the first domain. -/
theorem memoShape_honest (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ [])
    (wt : WitBG n w P) (r : Rand C₀ WR) :
    MemoShape pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  memoShape_of_sizes pk W _ (sizes_honest pk C₀ numAt cl pre L sc D claimsOf hpre wt r) h0 h1 h2
    hfixed hsh

/-- **`MemoShape` of any layout**, with the salt table of the first domain. -/
theorem memoShape_lay (hpre : PreFixed pre)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ [])
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (hsh : 2 ≤ tensorNumChallenges (maxWidth (claimShape
        (claimsOfRun pk.pub refRun (zeroRef (S := S) (P := P) (WR := WR) cl pre)))) ∧
      (claimValues (claimsOfRun pk.pub refRun
        (zeroRef (S := S) (P := P) (WR := WR) cl pre))).toList ≠ [])
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    MemoShape pk (algLay pk C₀ numAt cl pre L W D cls c v)
      (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (pubSchedule pk.pub).length (tensorSize0 pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :=
  memoShape_of_sizes pk W _ (sizes_lay pk C₀ numAt cl pre L D hpre cls c v) h0 h1 h2 hfixed hsh

end Concrete

end Cryptix.CertiFRI.Zk.WholeProof
