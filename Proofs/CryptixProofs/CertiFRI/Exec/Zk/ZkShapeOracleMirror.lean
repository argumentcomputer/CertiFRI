import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyOkB
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay2
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfDummy
import Cryptix.CertiFRI.P3.ZkShapeOracle

/-!
# The model side of the shape oracle

The runnable record of the model, `Cryptix.CertiFRI.P3.ZkShapeOracle.modelRecOf`, reads the sizes the
model's definitions fix. This file ties its pieces to those definitions:

* the levels of the layers and the layer of a circuit are `keyLvl` and `keyShape` (`keyLvl_eq`,
  `layOf_eq`); the round codewords sit at `roundLogHeight` (`roundLogHeight_eq`); the input
  matrices at `hgtOf` (`hgtOf_eq`);
* the widest main and lookup trace is `keyW` (`keyW_eq`);
* the honest content publishes `P` sums and the dummy none (`size_honest_accs`,
  `size_dummy_accs`); an honest quotient row of a circuit holds `3 S` slice coordinates, the mask
  row `3 P` coordinates (`length_slicePolys`, `length_maskPolys`);
* the opened quotient rows of the layout have `3 S` values per circuit and `WR` for the
  randomizer, and the lookup group carries the mask exactly when there are two circuits
  (`zeroOpened_quotient`, `size_zeroOpened_stage2`);
* the roll-in of round `k` is layer `k + 1` for `k < R` and nothing after (`mrRescale_lt`,
  `mrRescale_ge`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof.ShapeOracle

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

section Pub

variable (pub : ByteZk.SinglePublic)

theorem keyLvl_eq (h : Fin ((pubLayers pub).length - 1 + 1)) :
    ZkShapeOracle.keyLvl pub.sys pub.active pub.logDegrees h = keyLvl pub h := rfl

theorem layOf_eq (c : Fin (activeIndices pub.active).length) :
    ZkConcreteChecks.layOf pub.active pub.logDegrees c = ((keyShape pub).lay c).val := rfl

theorem roundLogHeight_eq (i : ℕ) :
    ZkConcreteChecks.logMax pub.sys pub.active pub.logDegrees -
        cumLogArity (ZkConcreteChecks.sched pub.sys pub.active pub.logDegrees) (i + 1) =
      roundLogHeight pub i := rfl

theorem hgtOf_eq (b j : ℕ) :
    ZkConcreteChecks.hgt pub.sys pub.active pub.logDegrees b j = hgtOf pub b j := rfl

end Pub

section KeyW

theorem foldr_max_range_le {f : ℕ → ℕ} {m B : ℕ} (h : ∀ c < m, f c ≤ B) :
    ((List.range m).map f).foldr max 0 ≤ B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
    have h1 : f m ≤ B := h m (by omega)
    have h2 := ih fun c hc => h c (by omega)
    have key : ∀ (l : List ℕ) (a : ℕ), a ≤ B → l.foldr max 0 ≤ B → l.foldr max a ≤ B := by
      intro l
      induction l with
      | nil => intro a ha _; simpa using ha
      | cons x l ihl =>
        intro a ha hl
        simp only [List.foldr_cons] at hl ⊢
        exact max_le (le_trans (le_max_left _ _) hl) (ihl a ha (le_trans (le_max_right _ _) hl))
    exact key _ _ h1 h2

theorem le_foldr_max_range {f : ℕ → ℕ} {m c : ℕ} (hc : c < m) :
    f c ≤ ((List.range m).map f).foldr max 0 :=
  le_foldr_max (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)

/-- **The widest main and lookup trace** of the oracle is `keyW`. -/
theorem keyW_eq (pk : ProvingKey) :
    ZkShapeOracle.keyW pk.pub.sys pk.pub.active = keyW pk := by
  refine le_antisymm (foldr_max_range_le fun c hc => ?_) (Finset.sup_le fun c _ => ?_)
  · exact le_keyW pk ⟨c, hc⟩
  · exact le_foldr_max_range (f := fun c => (ZkConcreteChecks.circAt pk.pub.sys pk.pub.active
      c).mainWidth + (ZkConcreteChecks.circAt pk.pub.sys pk.pub.active c).stage2Width) c.isLt

end KeyW

section Content

variable {n w S P R WR : ℕ} (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w)

/-- **The honest content publishes `P` sums.** -/
theorem size_honest_accs (logMax : ℕ) (hgt : ℕ → ℕ → ℕ)
    (pre : StarkChal → Array (Array (Array Ext))) (cls : ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (β γ : Ext) :
    ((honestVals C₀ numAt cl logMax hgt pre cls wt r fri fin).accs β γ).size = P := by
  simp [honestVals]

/-- The dummy publishes no sum. -/
theorem size_dummy_accs (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ)
    (β γ : Ext) : ((dummyVals n S P WR cl pre W D).accs β γ).size = 0 := rfl

theorem length_slicePolys (Cn : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (t : Fin n → Fin w → GoldilocksField[X]) (A₀ : Fin P → Fp3Model) (x : XRand Cn)
    (c : Fin n) : (slicePolys Cn t A₀ x c).length = S * 3 :=
  length_flat3 _

theorem length_maskPolys (x : XRand C₀) : (maskPolys C₀ x).length = P * 3 :=
  length_flat3 _

/-- **The opened quotient rows of the layout**: `3 S` values per circuit, then `WR`. -/
theorem zeroOpened_quotient (pre : Array (Array (Array Ext))) :
    (zeroOpened n S P WR cl pre).quotient.map (·.map Array.size) =
      (Array.ofFn fun _ : Fin n => #[S * 3]) ++ #[#[WR]] := by
  simp [zeroOpened, zeroRow, Array.map_ofFn, Function.comp_def]

/-- The lookup group carries one more matrix, the mask, exactly when `1 < n`. -/
theorem size_zeroOpened_stage2 (pre : Array (Array (Array Ext))) :
    (zeroOpened n S P WR cl pre).stage2.size = n + (if 1 < n then 1 else 0) := by
  unfold zeroOpened
  split <;> simp

end Content

section Roll

variable {K : Type*} [Field K] {R : ℕ} (s : Fin R → K) (Wf : Fin R → K[X])

/-- **Round `k < R` rolls in layer `k + 1`.** -/
theorem mrRescale_lt (k : Fin R) :
    Zk.mrRescale s Wf (k.val + 1) = (Wf k).comp (C (s k) * X) := by
  simp [Zk.mrRescale]

/-- Nothing rolls in after round `R`. -/
theorem mrRescale_ge {i : ℕ} (hi : R + 1 ≤ i) : Zk.mrRescale s Wf i = 0 := by
  unfold Zk.mrRescale
  simp only [show ¬ (i - 1 < R) from by omega, ↓reduceDIte]

end Roll

end Cryptix.CertiFRI.Zk.WholeProof.ShapeOracle
