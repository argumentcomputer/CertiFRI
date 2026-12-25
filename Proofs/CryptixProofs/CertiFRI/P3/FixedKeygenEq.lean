import CryptixProofs.CertiFRI.P3.FixedKeygenFast
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed

/-!
# The executable commitment to fixed traces is the modelled one

The soundness theorems for keys generated from fixed traces (`P3/ByteLinkPinnedFixed.lean`,
`P3/VerifyBytesPinnedKeyed.lean`) commit to the fixed traces `T` by
`Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T)`: the root of the base-field
preimages of the field-level low-degree extensions `fixedMats`, which are noncomputable. This file
proves that the executable root `FixedKeygen.fixedRootWith` (`Cryptix/CertiFRI/P3/FixedKeygen.lean`) is that
root, for every hasher.

## Main results

* `toModel_lagrangeEval`: the executable Lagrange formula reads, in `K`, as the value of
  `Lagrange.interpolate`.
* `toModel_fixedEntry`: an executable entry of a low-degree extension reads as the value of the
  interpolant `fixedInterp` at `M.cosetPoint`.
* `fixedMatsF_eq`: for a model whose base field embeds injectively, `fixedMatsF` is the list of the
  executable matrices.
* `root_map_toMatrix`: the executable tree has the root of `Merkle.root`.
* `fixedRootWith_eq` (**main result**): `FixedKeygen.fixedRootWith H sys T =
  Merkle.root H (fixedMatsF M sys T)`, for every `H`.
* `fixedRootWith_baseHasherOf`, `fixedRoot_eq`: for Goldilocks, under the byte-level hasher of any
  oracle `G`, and under the keyed BLAKE3 oracle `keyedDigest`, for which the executable root is
  `FixedKeygen.fixedRoot`.
* `run_keygenRoot`, `run_keygenBytes`, `keyedExperiment_root_eq_fixedRoot`: key generation
  against `keyedDigest` returns `FixedKeygen.fixedRoot sys T`, the generated key is
  `keyWith k₀ (FixedKeygen.fixedRoot sys T)`, and in the keyed experiment the generated root is
  `FixedKeygen.fixedRoot sys T` whenever the final log agrees with `keyedDigest`.

## Assumptions

`M.base.toModel` is injective (`starkModel_base_injective` for Goldilocks). Nothing is assumed of
the fixed traces or of the hasher.
-/

namespace Cryptix.CertiFRI.P3.FixedKeygenEq

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Merkle Polynomial

/-! ## Field-level values -/

section Model

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (M : StarkModel F EF K)

theorem toModel_npow (x : F) :
    ∀ n, M.base.toModel (FixedKeygen.npow x n) = M.base.toModel x ^ n
  | 0 => by rw [FixedKeygen.npow, M.base.map_one, pow_zero]
  | n + 1 => by rw [FixedKeygen.npow, M.base.map_mul, toModel_npow x n, pow_succ]

theorem toModel_sumTo (f : ℕ → F) :
    ∀ n, M.base.toModel (FixedKeygen.sumTo f n) = ∑ i ∈ Finset.range n, M.base.toModel (f i)
  | 0 => by rw [FixedKeygen.sumTo, M.base.map_zero, Finset.sum_range_zero]
  | n + 1 => by rw [FixedKeygen.sumTo, M.base.map_add, toModel_sumTo f n, Finset.sum_range_succ]

theorem toModel_prodTo (f : ℕ → F) :
    ∀ n, M.base.toModel (FixedKeygen.prodTo f n) = ∏ i ∈ Finset.range n, M.base.toModel (f i)
  | 0 => by rw [FixedKeygen.prodTo, M.base.map_one, Finset.prod_range_zero]
  | n + 1 => by
    rw [FixedKeygen.prodTo, M.base.map_mul, toModel_prodTo f n, Finset.prod_range_succ]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] in
/-- A product over `s` without `i` is the product over `s` with the factor of `i` replaced by
one. -/
theorem prod_erase_eq_prod_ite {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (f : ℕ → K) :
    ∏ k ∈ s.erase i, f k = ∏ k ∈ s, if k = i then 1 else f k := by
  rw [← Finset.prod_erase_mul s _ hi]
  simp only [↓reduceIte, mul_one]
  exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]

/-- **The executable Lagrange formula is the value of the Lagrange interpolant.** -/
theorem toModel_lagrangeEval (n : ℕ) (x v : ℕ → F) (z : F) :
    M.base.toModel (FixedKeygen.lagrangeEval n x v z) =
      (Lagrange.interpolate (Finset.range n) (fun i => M.base.toModel (x i))
        (fun i => M.base.toModel (v i))).eval (M.base.toModel z) := by
  rw [Lagrange.interpolate_apply, eval_finsetSum, FixedKeygen.lagrangeEval, toModel_sumTo]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [M.base.map_mul, toModel_prodTo, eval_mul, eval_C, Lagrange.basis, eval_prod,
    prod_erase_eq_prod_ite hi]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · exact M.base.map_one
  · rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, M.base.map_mul,
      M.base.map_inv, M.base.map_sub, M.base.map_sub]

/-- **An executable entry of a low-degree extension** is the value of the interpolant of its
column at the point of its row. -/
theorem toModel_fixedEntry (lb : ℕ) (T : FixedTrace F) (ci col j : ℕ) :
    M.base.toModel (FixedKeygen.fixedEntry lb T ci col j) =
      (fixedInterp M T ci col).eval (M.cosetPoint (fixedLog T ci + lb) j) := by
  have hl : FixedKeygen.fixedLog T ci = fixedLog T ci := rfl
  have hx : (fun i => M.base.toModel (FixedKeygen.tracePoint (F := F) (fixedLog T ci) i)) =
      fun r => M.gen (fixedLog T ci) ^ r := by
    funext r
    rw [FixedKeygen.tracePoint, toModel_npow]
    rfl
  have hz : M.base.toModel (FixedKeygen.cosetPoint (F := F) (fixedLog T ci + lb) j) =
      M.cosetPoint (fixedLog T ci + lb) j := by
    rw [FixedKeygen.cosetPoint, M.base.map_mul, toModel_npow]
    rfl
  rw [FixedKeygen.fixedEntry, toModel_lagrangeEval, hl, hx, hz]
  rfl

/-! ## Matrices -/

/-- An executable matrix as a matrix of the Merkle tree. -/
def toMatrix {T : Type} (m : FixedKeygen.RowsMatrix T) : Merkle.Matrix T :=
  ⟨m.logHeight, m.width, m.row⟩

/-- The extension by the Lagrange formula, entry by entry, is the field-level matrix. -/
theorem matrixMap_toMatrix_lagrangeMatrix (lb : ℕ) (T : FixedTrace F) (ci width : ℕ) :
    matrixMap M.base.toModel (toMatrix (FixedKeygen.lagrangeMatrix lb T ci width)) =
      fixedMatrix M lb T ci width := by
  unfold matrixMap toMatrix FixedKeygen.lagrangeMatrix fixedMatrix
  congr 1
  funext j
  rw [Array.map_ofFn]
  congr 1
  funext c
  exact toModel_fixedEntry M lb T ci c j

/-- **The extension by barycentric weights is the field-level matrix**, whatever the two-adic
structure. -/
theorem matrixMap_toMatrix_baryMatrix (lb : ℕ) (T : FixedTrace F) (ci width : ℕ) :
    matrixMap M.base.toModel (toMatrix (FixedKeygen.baryMatrix lb T ci width)) =
      fixedMatrix M lb T ci width := by
  unfold matrixMap toMatrix FixedKeygen.baryMatrix fixedMatrix
  congr 1
  funext j
  rw [Array.map_ofFn]
  congr 1
  funext c
  have hrev := Domain.reverseBitsLen_lt j (FixedKeygen.fixedLog T ci + lb)
  refine (FixedKeygenFast.toModel_baryEntry M.base _ _ _ _).trans ?_
  rw [fixedInterp, FixedKeygenFast.eval_interpolate_eq_lagrangeSum, M.base.map_mul,
    FixedKeygenFast.toModel_powers M.base _ hrev.le]
  refine FixedKeygenFast.lagrangeSum_congr (fun i hi => ?_) (fun i _ => rfl)
  exact FixedKeygenFast.toModel_powers M.base _ hi.le

/-- **The executable extension is the field-level matrix**: by the coset transform when the
extended domain exists in the field, by barycentric weights otherwise. -/
theorem matrixMap_toMatrix_fixedMatrix (lb : ℕ) (T : FixedTrace F) (ci width : ℕ) :
    matrixMap M.base.toModel (toMatrix (FixedKeygen.fixedMatrix lb T ci width)) =
      fixedMatrix M lb T ci width := by
  unfold FixedKeygen.fixedMatrix
  dsimp only
  split
  · rename_i hh
    unfold matrixMap toMatrix fixedMatrix
    congr 1
    funext j
    rw [Array.map_ofFn]
    congr 1
    funext c
    have hrev := Domain.reverseBitsLen_lt j (FixedKeygen.fixedLog T ci + lb)
    simp only [Function.comp_apply]
    rw [FixedKeygenFast.getD_ofFn _ c.isLt,
      FixedKeygenFast.toModel_cosetLde M.base _ _ _ _ _ _ (M.generator _ (by omega))
        (M.generator _ hh) hrev, fixedInterp]
    have hv : ∀ i ∈ Finset.range (2 ^ FixedKeygen.fixedLog T ci),
        M.base.toModel ((Array.ofFn (n := 2 ^ FixedKeygen.fixedLog T ci) fun r =>
          ((FixedKeygen.fixedRows T ci).getD r.val #[]).getD c.val 0).getD i 0) =
        fixedVal M T ci i c := fun i hi => by
      rw [FixedKeygenFast.getD_ofFn _ (Finset.mem_range.mp hi)]
      rfl
    rw [Lagrange.interpolate_eq_of_values_eq_on _ _ hv]
    rfl
  · exact matrixMap_toMatrix_baryMatrix M lb T ci width

omit [FieldOps F] [FieldOps EF] [ExtensionOps F EF] [TwoAdicOps F] [Field K] in
/-- Matrices whose entries agree under an injective map are equal. -/
theorem eq_of_matrixMap_eq {f : F → K} (hinj : Function.Injective f) {A B : Merkle.Matrix F}
    (h : matrixMap f A = matrixMap f B) : A = B := by
  obtain ⟨ha, wa, ra⟩ := A
  obtain ⟨hb, wb, rb⟩ := B
  simp only [matrixMap, Merkle.Matrix.mk.injEq] at h
  obtain ⟨rfl, rfl, hr⟩ := h
  congr
  funext j
  have := congrArg Array.toList (congrFun hr j)
  rw [Array.toList_map, Array.toList_map] at this
  exact Array.toList_inj.mp (List.map_injective_iff.mpr hinj this)

/-- **The fast extension is the Lagrange formula**, entry by entry, when the base field embeds
injectively. -/
theorem fixedMatrix_eq_lagrangeMatrix (hinj : Function.Injective M.base.toModel) (lb : ℕ)
    (T : FixedTrace F) (ci width : ℕ) :
    toMatrix (FixedKeygen.fixedMatrix lb T ci width) =
      toMatrix (FixedKeygen.lagrangeMatrix lb T ci width) :=
  eq_of_matrixMap_eq hinj ((matrixMap_toMatrix_fixedMatrix M lb T ci width).trans
    (matrixMap_toMatrix_lagrangeMatrix M lb T ci width).symm)

/-- **The barycentric extension is the Lagrange formula**, entry by entry, when the base field
embeds injectively. -/
theorem baryMatrix_eq_lagrangeMatrix (hinj : Function.Injective M.base.toModel) (lb : ℕ)
    (T : FixedTrace F) (ci width : ℕ) :
    toMatrix (FixedKeygen.baryMatrix lb T ci width) =
      toMatrix (FixedKeygen.lagrangeMatrix lb T ci width) :=
  eq_of_matrixMap_eq hinj ((matrixMap_toMatrix_baryMatrix M lb T ci width).trans
    (matrixMap_toMatrix_lagrangeMatrix M lb T ci width).symm)

/-- The field-level matrices of the fixed batch are the executable ones, read in `K`. -/
theorem fixedMats_eq {D : Type} (sys : System F D) (T : FixedTrace F) :
    fixedMats M sys T =
      (FixedKeygen.fixedMats sys T).map fun m => matrixMap M.base.toModel (toMatrix m) := by
  unfold fixedMats FixedKeygen.fixedMats
  rw [List.map_filterMap]
  refine List.filterMap_congr rfl fun ci _ => ?_
  split
  · rfl
  · exact congrArg some (matrixMap_toMatrix_fixedMatrix M _ T ci _).symm

/-- **The base-field matrices of the fixed batch are the executable ones**, when the base field
embeds injectively. -/
theorem fixedMatsF_eq (hinj : Function.Injective M.base.toModel) {D : Type} (sys : System F D)
    (T : FixedTrace F) :
    fixedMatsF M sys T = (FixedKeygen.fixedMats sys T).map toMatrix := by
  rw [fixedMatsF, fixedMats_eq, List.map_map]
  refine List.map_congr_left fun m _ => ?_
  show matrixMap (baseOf M) (matrixMap M.base.toModel (toMatrix m)) = toMatrix m
  exact matrixMap_matrixMap fun _ x _ =>
    hinj (@Function.invFun_eq F K ⟨0⟩ M.base.toModel (M.base.toModel x) ⟨x, rfl⟩)

end Model

/-! ## The tree -/

section Tree

variable {T D : Type}

theorem groupAt_map_toMatrix (ms : List (FixedKeygen.RowsMatrix T)) (h j : ℕ) :
    Merkle.Tree.groupAt (ms.map toMatrix) h j = FixedKeygen.Tree.groupAt ms h j := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [Merkle.Tree.groupAt, FixedKeygen.Tree.groupAt, List.map_cons,
      List.filter_cons] at ih ⊢
    split_ifs <;> simp_all [toMatrix]

theorem any_map_toMatrix (ms : List (FixedKeygen.RowsMatrix T)) (h : ℕ) :
    ((ms.map toMatrix).any fun M => M.logHeight = h) = ms.any fun M => M.logHeight = h := by
  rw [List.any_map]
  rfl

theorem nodeFrom_map_toMatrix (H : MerkleHasher T D) (ms : List (FixedKeygen.RowsMatrix T)) :
    ∀ dist h j, Merkle.Tree.nodeFrom H (ms.map toMatrix) dist h j =
      FixedKeygen.Tree.nodeFrom H ms dist h j
  | 0, h, j => by
    rw [Merkle.Tree.nodeFrom, FixedKeygen.Tree.nodeFrom, groupAt_map_toMatrix]
  | dist + 1, h, j => by
    rw [Merkle.Tree.nodeFrom, FixedKeygen.Tree.nodeFrom, nodeFrom_map_toMatrix H ms dist,
      nodeFrom_map_toMatrix H ms dist, Merkle.Tree.injectAt, FixedKeygen.Tree.injectAt,
      any_map_toMatrix, groupAt_map_toMatrix]

/-- **The executable tree has the root of the Merkle tree of the model.** -/
theorem root_map_toMatrix (H : MerkleHasher T D) (ms : List (FixedKeygen.RowsMatrix T)) :
    Merkle.root H (ms.map toMatrix) = FixedKeygen.root H ms := by
  have hd : (dimsOf (ms.map toMatrix)).toList = FixedKeygen.dims ms := by
    rw [toList_dimsOf, List.map_map]
    rfl
  rw [Merkle.root, Merkle.node, Nat.sub_zero, hd, nodeFrom_map_toMatrix]
  rfl

end Tree

/-! ## The root -/

/-- **The executable root of the fixed traces is the root of `fixedMatsF`**, under every hasher,
for a model whose base field embeds injectively. -/
theorem fixedRootWith_eq {F EF K D D' : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
    [ExtensionOps F EF] [Field K] (M : StarkModel F EF K)
    (hinj : Function.Injective M.base.toModel) (H : MerkleHasher F D') (sys : System F D)
    (T : FixedTrace F) :
    FixedKeygen.fixedRootWith H sys T = Merkle.root H (fixedMatsF M sys T) := by
  rw [fixedMatsF_eq M hinj, root_map_toMatrix]
  rfl

open GoldilocksExt3 ByteOracle ByteLink Encoding ByteLinkPinnedFixed Oracle OracleComp

/-- The base field of `starkModel` embeds injectively. -/
theorem starkModel_base_injective : Function.Injective starkModel.base.toModel :=
  fun a b h => of_decide_eq_true ((starkModel.base.beq_iff a b).mpr h)

/-- **The executable root under the byte-level hasher of any oracle `G`** is the commitment of
`fixedCheckOf`. -/
theorem fixedRootWith_baseHasherOf (G : DomainSep.KeyedInput → Digest)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    FixedKeygen.fixedRootWith (baseHasherOf .v6Batch G) sys T =
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) :=
  fixedRootWith_eq starkModel starkModel_base_injective _ sys T

/-- **Under keyed BLAKE3, the commitment of the soundness theorems is `FixedKeygen.fixedRoot`.** -/
theorem fixedRoot_eq (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    FixedKeygen.fixedRoot sys T =
      Merkle.root (baseHasherOf .v6Batch keyedDigest) (fixedMatsF starkModel sys T) := by
  rw [FixedKeygen.fixedRoot, ← baseHasherOf_keyedDigest]
  exact fixedRootWith_baseHasherOf keyedDigest sys T

/-- Key generation against keyed BLAKE3 returns `FixedKeygen.fixedRoot`. -/
theorem run_keygenRoot (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (keygenRoot sys T).run keyedDigest = FixedKeygen.fixedRoot sys T := by
  rw [keygenRoot, run_merkleRootComp, funHasher_byteIface, fixedRoot_eq]

/-- **The key generated against keyed BLAKE3** from the template `k₀` is
`keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem run_keygenBytes (k₀ : Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) :
    (keygenBytes k₀ sys T).run keyedDigest =
      Wire.encodeKey (keyWith k₀ (FixedKeygen.fixedRoot sys T)) := by
  rw [keygenBytes, run_bind, run_keygenRoot, run_pure]

/-- **In the keyed experiment, the generated root is `FixedKeygen.fixedRoot sys T`** whenever the
final log agrees with keyed BLAKE3: the key the adversary is given is
`keyWith k₀ (FixedKeygen.fixedRoot sys T)`. -/
theorem keyedExperiment_root_eq_fixedRoot {A Att : Type} (k₀ : Wire.Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    {verifyM : Att → OracleComp ByteAns Bool} {adv : ByteArray → OracleComp ByteAns A}
    {attempt : Digest × A → Att} {out : (Digest × A) × Bool} {l : Log ByteAns}
    (h : Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt) [] out l)
    (hG : ∀ x y, l.dlookup x = some y → keyedDigest x = y) :
    out.1.1 = FixedKeygen.fixedRoot sys T := by
  rw [fixedRoot_eq]
  exact (root_of_keyedExperiment k₀ sys T h keyedDigest hG).symm

end Cryptix.CertiFRI.P3.FixedKeygenEq
