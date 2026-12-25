import CryptixProofs.CertiFRI.P3.ByteZkObligations
import Cryptix.CertiFRI.P3.WireZk

/-!
# The trace-height floor of hiding proofs and the opening counts of the model

A hiding key passes `ZkKey.check` only if its least log trace height is
`minZkLogDegree q 3 a = log₂ (nextPowerOfTwo (q · 2 ^ max a 1 + 6))` (`ZkKey.paramsOk`), and the
hiding verifier accepts the shape of a proof only if every active circuit has log trace height
at least that (`shapeOkZk`). So every trace height `N` of an accepted proof satisfies
`q · 2 ^ max a 1 + 6 ≤ N` (`two_pow_minZkLogDegree`, `floor_of_check_shape`).

## The counts of `HGood`

The model `HCircuit` is abstract: its layers, heights and decoded query points are tied to a
proof only by the reading `dec`. The lemmas below take that reading as hypotheses: the height of
every layer is the trace height of an active circuit, so above the floor; every layer and the
folded first layer carry at most `q` distinct points; the first round has arity at most
`2 ^ max a 1`.

* `hGood_count_of_floor`: `2 · [K : F] + |ptSetL h| ≤ N h` at every layer, since
  `|ptSetL h| ≤ 2 · |xs h|` (`card_ptSetL_le`) and `2 · q + 2d ≤ q · 2 ^ max a 1 + 2d`;
* `friGood_hD_of_floor`, `friGood_hEdeg_of_floor`: the counts of the first folding round of
  `FriGood`, `[K : F] + |xs 0| + 1 ≤ 2 N₀` and `A₀ · ([K : F] - 1 + |Pq 1|) + 1 < 2 N₀ - 1`;
* `friGood_hnW_of_align`: the degree count `(2 N' - 2) · A < 2 N₀ - 1` of a roll-in layer of
  height `N'` joining after a total arity `A` with `A · N' = N₀`; it is a property of the arity
  schedule, not of the floor.

## The mask count is not implied by the floor

`HGood.mask_count` asks `[K : F] + |MPts| + 1 ≤ 2 N_lm`, where `MPts` is the union of the
points of all layers that hold a circuit (`card_MPts_le`: at most `(R + 1) · q`).
`hGood_maskCount_of_layers`: it holds when the batch has at most `2 ^ (max a 1 + 1)` layers
(`16` at the presets). The floor does not bound the number of layers: an accepted batch may have
a layer at every log height from `9` to `26`, eighteen layers, and then the count needs
`18 · q + 4 ≤ 1024`, false at `q = 58` and `q = 62` (`CryptixTest/CertiFRI/Stark/V6ZkFloor.lean`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof.Floor

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

/-! ## The floor -/

/-- **The floor of the least log trace height**: `q · 2 ^ max a 1 + 2d ≤ 2 ^ minZkLogDegree`. -/
theorem two_pow_minZkLogDegree (q d a : ℕ) :
    q * 2 ^ max a 1 + 2 * d ≤ 2 ^ minZkLogDegree q d a := by
  unfold minZkLogDegree
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (q * 2 ^ max a 1 + 2 * d)
  rw [hk, Nat.log2_two_pow, ← hk]
  exact Nat.le_nextPowerOfTwo _

/-- An accepted hiding key fixes its least log trace height to `minZkLogDegree`. -/
theorem minLogDegree_of_check {k : ZkKey} (h : k.check = true) :
    k.minLogDegree = minZkLogDegree k.key.params.numQueries 3 k.key.params.maxLogArity := by
  unfold ZkKey.check ZkKey.paramsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- An accepted hiding shape has every active log trace height at least `minLogDegree`. -/
theorem minLogDegree_le_of_shapeOkZk {F EF D InputProof CommitProof : Type} [FieldOps F]
    [FieldOps EF] [ExtensionOps F EF] {hp : HidingParams} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk hp sys proof = true) :
    ∀ p ∈ (activeIndices proof.active).zipIdx, hp.minLogDegree ≤ proof.logDegrees.getD p.2 0 := by
  unfold shapeOkZk at h
  simp only [Bool.and_eq_true] at h
  have hx := h.1.1.2
  rw [List.all_eq_true] at hx
  intro p hp'
  have := hx p hp'
  obtain ⟨ci, pos⟩ := p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1.1

/-- **Every active trace height of an accepted proof is above the floor**: for a key that passes
`ZkKey.check` and a proof whose shape the hiding verifier accepts under the key's parameters,
`q · 2 ^ max a 1 + 6 ≤ 2 ^ k` for every active log trace height `k`. -/
theorem floor_of_check_shape {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF]
    [ExtensionOps F EF] {key : ZkKey} {sys : System F D}
    {proof : Proof F EF D InputProof CommitProof} (hk : key.check = true)
    (hs : shapeOkZk key.hidingParams sys proof = true) :
    ∀ p ∈ (activeIndices proof.active).zipIdx,
      key.key.params.numQueries * 2 ^ max key.key.params.maxLogArity 1 + 6 ≤
        2 ^ proof.logDegrees.getD p.2 0 := by
  intro p hp
  have h1 := minLogDegree_le_of_shapeOkZk hs p hp
  have h2 := two_pow_minZkLogDegree key.key.params.numQueries 3 key.key.params.maxLogArity
  have h3 : key.hidingParams.minLogDegree = key.minLogDegree := rfl
  rw [h3, minLogDegree_of_check hk] at h1
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) h1)

/-! ## The counts of the model -/

variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] {d n w S P R WR : ℕ}

theorem card_ptSetL_le {C : HCircuit F K d n w S P R} (ch : HChal C WR) (h : Fin (R + 1)) :
    (ptSetL ch h).card ≤ 2 * ch.mq h := by
  unfold ptSetL
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.univ) (f := ch.xs h)
  have h2 := Finset.card_image_le (s := Finset.univ) (f := fun ℓ => C.g h * ch.xs h ℓ)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

theorem card_MPts_le {C : HCircuit F K d n w S P R} (ch : HChal C WR) {q : ℕ}
    (hq : ∀ h, ch.mq h ≤ q) : (MPts ch).card ≤ (R + 1) * q := by
  have hsub : MPts ch ⊆ Finset.univ.biUnion fun h : Fin (R + 1) => Finset.univ.image (ch.xs h) := by
    intro x hx
    unfold MPts at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨C.lm, Finset.mem_univ _, hx⟩
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨C.lay c, Finset.mem_univ _, hc⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ h : Fin (R + 1), (Finset.univ.image (ch.xs h)).card ≤ ∑ _h : Fin (R + 1), q :=
        Finset.sum_le_sum fun h _ => (Finset.card_image_le.trans
          (by rw [Finset.card_univ, Fintype.card_fin]; exact hq h))
    _ = (R + 1) * q := by simp

/-- **The opening count of every layer** from the floor: a layer of height at least
`q · 2 ^ max a 1 + 2d` with at most `q` distinct points meets `HGood.count`. -/
theorem hGood_count_of_floor {C : HCircuit F K d n w S P R} (ch : HChal C WR)
    (h : Fin (R + 1)) {q a e : ℕ} (he : Module.finrank F K = e)
    (hN : q * 2 ^ max a 1 + 2 * e ≤ C.N h) (hq : ch.mq h ≤ q) :
    2 * Module.finrank F K + (ptSetL ch h).card ≤ C.N h := by
  have h1 := card_ptSetL_le ch h
  have h2 : 2 ≤ 2 ^ max a 1 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ max a 1 := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h3 : q * 2 ≤ q * 2 ^ max a 1 := Nat.mul_le_mul_left _ h2
  omega

/-- **The mask count with few layers**: with at most `2 ^ (max a 1 + 1)` layers of at most `q`
points each, and the mask layer above the floor, `HGood.mask_count` holds. -/
theorem hGood_maskCount_of_layers {C : HCircuit F K d n w S P R} (ch : HChal C WR) {q a e : ℕ}
    (he : Module.finrank F K = e) (he1 : 1 ≤ e) (hN : q * 2 ^ max a 1 + 2 * e ≤ C.N C.lm)
    (hq : ∀ h, ch.mq h ≤ q) (hR : R + 1 ≤ 2 * 2 ^ max a 1) :
    Module.finrank F K + (MPts ch).card + 1 ≤ 2 * C.N C.lm := by
  have h1 := card_MPts_le ch hq
  have h2 : (R + 1) * q ≤ 2 * 2 ^ max a 1 * q := Nat.mul_le_mul_right _ hR
  have h3 : 2 * 2 ^ max a 1 * q = 2 * (q * 2 ^ max a 1) := by ring
  omega

/-! ## The counts of the first folding round -/

/-- `FriGood.hD` from the floor, for `1 ≤ e`. -/
theorem friGood_hD_of_floor {N₀ q a e mq₀ : ℕ} (hN : q * 2 ^ max a 1 + 2 * e ≤ N₀)
    (he1 : 1 ≤ e) (hq : mq₀ ≤ q) : e + mq₀ + 1 ≤ 2 * N₀ := by
  have h2 : 1 ≤ 2 ^ max a 1 := Nat.one_le_two_pow
  have h3 : q ≤ q * 2 ^ max a 1 := Nat.le_mul_of_pos_right _ h2
  omega

/-- `FriGood.hEdeg` from the floor: a first round of arity `A₀ ≤ 2 ^ max a 1` with at most `q`
folded points, for `1 ≤ e ≤ q + 1`. -/
theorem friGood_hEdeg_of_floor {N₀ q a e A₀ p₁ : ℕ} (hN : q * 2 ^ max a 1 + 2 * e ≤ N₀)
    (hA : A₀ ≤ 2 ^ max a 1) (hp : p₁ ≤ q) (he1 : 1 ≤ e) (hqe : e ≤ q + 1) :
    A₀ * (e - 1 + p₁) + 1 < 2 * N₀ - 1 := by
  have h1 : A₀ * (e - 1 + p₁) ≤ 2 ^ max a 1 * (e - 1 + q) :=
    Nat.mul_le_mul hA (by omega)
  have h2 : 2 ^ max a 1 * (e - 1 + q) ≤ 2 ^ max a 1 * (2 * q) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 ^ max a 1 * (2 * q) = 2 * (q * 2 ^ max a 1) := by ring
  have h4 : 1 ≤ 2 ^ max a 1 := Nat.one_le_two_pow
  omega

/-- `FriGood.hnW` for a roll-in layer of height `N'` that joins after a total arity `A` with
`A · N' = N₀`. -/
theorem friGood_hnW_of_align {N₀ N' A : ℕ} (hN' : 1 ≤ N') (hA : A * N' = N₀) (hA1 : 1 ≤ A) :
    (2 * N' - 1 - 1) * A < 2 * N₀ - 1 := by
  have e : (2 * N' - 1 - 1) * A = 2 * N₀ - 2 * A := by
    rw [← hA, Nat.sub_sub, Nat.sub_mul]
    ring_nf
  have hN0 : 1 ≤ N₀ := by
    rw [← hA]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [e]
  omega

end Cryptix.CertiFRI.Zk.WholeProof.Floor
