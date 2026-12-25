import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLayout
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFloor

/-!
# The shape of the hiding circuit model, from the key

The batch model `HCircuit` of the hiding prover has, apart from its constraint numerators, a
shape fixed by the public data: the layers are the distinct log trace heights of the active
circuits, largest first; layer `h` has trace height `N h = 2 ^ logN h`, generator the Goldilocks
two-adic generator of that order, and each circuit has the denominator `X ^ N − 1` of its layer;
the boundary masks live on the last (smallest) layer; the basis is the coordinate basis of
`Fp3Model`. The numerators read the challenges of the record, so the model is one circuit per
record with the same shape (`HShape.circuit`).

* `hShapeOk_circuit`: the conditions `HShapeOk` hold for every numerator when every log trace
  height is between `2` and `32` (`HShape.Ok`) and there is a quotient slice;
* `keyShape`: the shape of the public data; `keyShape_logN_lay`: a circuit's layer has its log
  trace height; `keyShapeOk`: the runnable check of the heights, `keyShape_ok`;
* `two_le_of_floor`: the floor `6 ≤ 2 ^ k` of an accepted shape gives `2 ≤ k`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

/-! ## The shape and its circuits -/

section Shape

variable {n R : ℕ}

/-- The shape of a batch of `n` circuits on `R + 1` layers: the log trace height of each layer,
the layer of each circuit, the layer of the boundary masks. -/
structure HShape (n R : ℕ) where
  logN : Fin (R + 1) → ℕ
  lay : Fin n → Fin (R + 1)
  lm : Fin (R + 1)

/-- The Goldilocks two-adic generator of order `2 ^ k`. -/
noncomputable def twoAdicGen (k : ℕ) : GoldilocksField :=
  Goldilocks.toZMod (Goldilocks.twoAdicGenerator k)

/-- **The circuit of a shape with the numerators `Num`.** -/
noncomputable def HShape.circuit {w S P : ℕ} (sh : HShape n R)
    (Num : Fin n → (Fin P → Fp3Model) →
      MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin 3)) Fp3Model[X]) :
    HCircuit GoldilocksField Fp3Model 3 n w S P R where
  N h := 2 ^ sh.logN h
  g h := twoAdicGen (sh.logN h)
  lay := sh.lay
  lm := sh.lm
  Den c := X ^ (2 ^ sh.logN (sh.lay c)) - C 1
  Num := Num
  basis := fp3Basis

/-- Every log trace height is between `2` (so no power `g ^ j`, `1 ≤ j ≤ 3`, is one) and `32`
(the two-adicity of Goldilocks). -/
def HShape.Ok (sh : HShape n R) : Prop := ∀ h, 2 ≤ sh.logN h ∧ sh.logN h ≤ 32

/-- **`HShapeOk` for the circuit of a shape**, whatever the numerators. -/
theorem hShapeOk_circuit {w S P : ℕ} (sh : HShape n R) (hok : sh.Ok) (hS : 1 ≤ S)
    (Num : Fin n → (Fin P → Fp3Model) →
      MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin 3)) Fp3Model[X]) :
    HShapeOk (sh.circuit (S := S) Num) := by
  have hprim : ∀ h, IsPrimitiveRoot (twoAdicGen (sh.logN h)) (2 ^ sh.logN h) := fun h =>
    goldilocks_twoAdicGenerator_isPrimitiveRoot _ (hok h).2
  refine ⟨finrank_fp3Model_prime, fun c => ?_, hS, fun h => pow_pos (by norm_num) _,
    fun h => ?_, fun h => ?_, fun h => (hprim h).pow_eq_one⟩
  · exact monic_X_pow_sub_C 1 (pow_ne_zero _ (by norm_num))
  · exact twoAdic_ne_zero (Nat.one_le_two_pow) (hprim h).pow_eq_one
  · exact twoAdic_pow_ne_one_finrank (hok h).1 (hprim h).eq_orderOf.symm

end Shape

/-! ## The shape of the public data -/

section Key

theorem mem_foldr_insertDesc {y : ℕ} : ∀ {l : List ℕ}, y ∈ l.foldr insertDesc [] ↔ y ∈ l
  | [] => by simp
  | x :: l => by
    rw [List.foldr_cons, mem_insertDesc, mem_foldr_insertDesc, List.mem_cons]

/-- The log trace heights of the active circuits, by position. -/
def activeLogs (pub : SinglePublic) : List ℕ :=
  (List.range (activeIndices pub.active).length).map fun c => pub.logDegrees.getD c 0

/-- The layers: the distinct log trace heights of the active circuits, largest first. -/
def pubLayers (pub : SinglePublic) : List ℕ := (activeLogs pub).foldr insertDesc []

/-- **The shape of the public data.** -/
def keyShape (pub : SinglePublic) :
    HShape (activeIndices pub.active).length ((pubLayers pub).length - 1) where
  logN h := (pubLayers pub).getD h 0
  lay c := ⟨min ((pubLayers pub).idxOf (pub.logDegrees.getD c 0)) ((pubLayers pub).length - 1),
    by omega⟩
  lm := ⟨(pubLayers pub).length - 1, by omega⟩

theorem mem_pubLayers (pub : SinglePublic) (c : Fin (activeIndices pub.active).length) :
    pub.logDegrees.getD c 0 ∈ pubLayers pub := by
  unfold pubLayers activeLogs
  rw [mem_foldr_insertDesc]
  exact List.mem_map.mpr ⟨c, List.mem_range.mpr c.isLt, rfl⟩

/-- **A circuit's layer has its log trace height.** -/
theorem keyShape_logN_lay (pub : SinglePublic) (c : Fin (activeIndices pub.active).length) :
    (keyShape pub).logN ((keyShape pub).lay c) = pub.logDegrees.getD c 0 := by
  have hm := mem_pubLayers pub c
  have hlt : (pubLayers pub).idxOf (pub.logDegrees.getD c 0) < (pubLayers pub).length :=
    List.idxOf_lt_length_iff.mpr hm
  show (pubLayers pub).getD
    (min ((pubLayers pub).idxOf (pub.logDegrees.getD c 0)) ((pubLayers pub).length - 1)) 0 = _
  rw [min_eq_left (by omega), List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

/-- The runnable check of the layer heights: there is a layer, and every layer height is
between `2` and `32`. -/
def keyShapeOk (pub : SinglePublic) : Bool :=
  !(pubLayers pub).isEmpty && (pubLayers pub).all fun k => decide (2 ≤ k) && decide (k ≤ 32)

theorem keyShape_ok {pub : SinglePublic} (h : keyShapeOk pub = true) : (keyShape pub).Ok := by
  intro hl
  show 2 ≤ (pubLayers pub).getD hl 0 ∧ (pubLayers pub).getD hl 0 ≤ 32
  unfold keyShapeOk at h
  rw [Bool.and_eq_true] at h
  have hpos : 0 < (pubLayers pub).length := by
    have h1 := h.1
    revert h1
    generalize pubLayers pub = L
    cases L <;> simp
  have hlt : hl.val < (pubLayers pub).length := by
    have := hl.isLt
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  have := List.all_eq_true.mp h.2 _ (List.getElem_mem hlt)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

/-- The floor of an accepted shape, `6 ≤ 2 ^ k`, puts the log trace height at least `2`. -/
theorem two_le_of_floor {q k : ℕ} (h : q + 6 ≤ 2 ^ k) : 2 ≤ k := by
  by_contra hk
  interval_cases k <;> simp at h

end Key

end Cryptix.CertiFRI.Zk.WholeProof
