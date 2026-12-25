import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfDummy

/-!
# The published sums of the hiding proof: `n` sums, the last one public

The verifier of a hiding proof reads one published lookup sum per active circuit
(`shapeOkZk`: `intermediateAccumulators.size == n`), the sum leaving circuit `pos` at position
`pos`, and checks that the last one, the sum leaving the last circuit, is zero (`residual`). The
model publishes the `P = n - 1` masked sums `A`, the numerators reading the sum leaving the last
circuit as zero (`accAt A (n - 1) = 0` when `P = n - 1`). The published array is therefore
`A ++ [0]`: the last entry is the public constant the residual check fixes, so it carries
nothing about the witness, and the numerators read exactly the entries the verifier reads
(`accAt_pubLast`).

* `AlgValues.pubLast`, `HidingAlg.pubLast`: the published sums with the public last sum `0`
  appended; `algOf_pubLast`: the two commute;
* `honestValsN`, `viewValsN`, `dummyValsN` and the engines `algHonest2N`, `algHonest3N`,
  `algLay2N`, `algDummyN`;
* `size_accs_honestN`, `size_accs_viewN`, `size_accs_dummyN`: `n` sums when `P + 1 = n`;
  `residual_accs_honestN`, …: the last sum is `0`;
* `layReproducesP_pubLast`, `layReproduces2N`, `layReproduces3N`: appending the public sum on
  both sides keeps `LayReproducesP`;
* `intermediateAccumulators_of_algPart`: a proof whose algebraic part is that of the engine
  carries `P + 1` sums with residual `0`;
* the premises of the whole-proof theorem that do not read the published sums hold for the new
  engines as for the old (`obsEmptyEq_honest_lay3N`, `claimShapeEq_honest_lay3N`,
  `genOk_honest_lay3N`, `obsEmptyEq_dummyN_lay2N`, `hM_dummyN`, …); the challenger relation of
  the second message holds whatever the sums (`chalRel_obs_accs`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-! ## Appending the public last sum -/

section PubLast

/-- The published sums followed by the sum leaving the last circuit, `0`. -/
def AlgValues.pubLast (V : AlgValues) : AlgValues :=
  { V with accs := fun β γ => (V.accs β γ).push 0 }

/-- The published sums of an algebraic part followed by the public last sum `0`. -/
def _root_.Cryptix.CertiFRI.Zk.HidingProver.HidingAlg.pubLast (a : HidingAlg) : HidingAlg :=
  { a with accs := fun β γ => (a.accs β γ).push 0 }

theorem algOf_pubLast (pub : SinglePublic) (W : AlgWidths) (V : AlgValues) :
    algOf pub W V.pubLast = (algOf pub W V).pubLast := rfl

theorem size_push_zero (A : Array Ext) : (A.push 0).size = A.size + 1 := Array.size_push _

/-- The last published sum is the public `0`. -/
theorem back_push_zero (A : Array Ext) : (A.push 0).back?.getD 0 = 0 := by
  simp

/-- **The sums the numerators read are the entries the verifier reads.** With `P` masked sums,
entry `i` of `A ++ [0]` is `accAt A i` for every `i ≤ P`: the sum leaving circuit `i`. -/
theorem accAt_pubLast (A : Fin P → Fp3Model) (i : ℕ) (hi : i ≤ P) :
    ((List.ofFn A).toArray.push 0).getD i 0 = accAt A i := by
  unfold accAt
  rcases Nat.lt_or_ge i P with h | h
  · simp [Array.getD, h, Array.getElem_push]
    omega
  · have hiP : i = P := le_antisymm hi h
    subst hiP
    simp [Array.getD, Array.getElem_push]

theorem algPartAt_pubLast (pk : ProvingKey) (a : HidingAlg) (c : RunChal) :
    algPartAt pk a.pubLast c =
      { algPartAt pk a c with accs := (algPartAt pk a c).accs.push 0 } := rfl

end PubLast

/-! ## The engines with `n` published sums -/

section Defs

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])

/-- The honest content with the public last sum. -/
noncomputable def honestValsN (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : AlgValues :=
  (honestVals C₀ numAt cl logMax hgt pre cls wt r fri fin).pubLast

/-- The content of a view with the public last sum. -/
noncomputable def viewValsN {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : AlgValues :=
  (viewVals cl logMax hgt pre v fri fin).pubLast

/-- The dummy's content with `n` zero sums. -/
def dummyValsN (n S P WR : ℕ) (cl : Fin n → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : AlgValues :=
  { dummyVals n S P WR cl pre W D with accs := fun _ _ => Array.replicate n 0 }

/-- **The honest engine `algHonest2` with `n` published sums.** -/
noncomputable def algHonest2N (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) : HidingAlg :=
  (algHonest2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
    claimsOf wt r).pubLast

/-- **The honest engine `algHonest3` with `n` published sums.** -/
noncomputable def algHonest3N (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) : HidingAlg :=
  (algHonest3 pk C₀ numAt cl pre L W sc D fx claimsOf wt r).pubLast

/-- **The layout of a view with `n` published sums.** -/
noncomputable def algLay2N (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    HidingAlg :=
  (algLay2 pk C₀ numAt cl pre L W D cls c v).pubLast

/-- **The dummy with `n` zero sums.** -/
def algDummyN (n S P WR : ℕ) (cl : Fin n → ColLayout w)
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : HidingAlg :=
  algOf pk.pub W (dummyValsN n S P WR cl pre W D)

theorem algHonest2N_eq (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) :
    algHonest2N (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r =
      algOf pk.pub W (honestValsN C₀ numAt cl pre (pubLogMaxHeight pk.pub) (hgtOf pk.pub)
        (claimsOf wt) wt r
        (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
        (honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r)) := rfl

theorem algLay2N_eq (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    algLay2N pk C₀ numAt cl pre L W D cls c v =
      algOf pk.pub W (viewValsN cl pre (pubLogMaxHeight pk.pub) (hgtOf pk.pub) v
        (layFri pk.pub v.2.2) (layFin2 pk.pub D v.2.2)) := rfl

end Defs

/-! ## Sizes and the residual -/

section Sizes

variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))

/-- **The honest content publishes `P + 1` sums.** -/
theorem size_accs_honestN (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (β γ : Ext) :
    ((honestValsN C₀ numAt cl pre logMax hgt cls wt r fri fin).accs β γ).size = P + 1 := by
  simp [honestValsN, AlgValues.pubLast, honestVals]

/-- The last honest sum is `0`. -/
theorem residual_accs_honestN (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (β γ : Ext) :
    ((honestValsN C₀ numAt cl pre logMax hgt cls wt r fri fin).accs β γ).back?.getD 0 = 0 :=
  back_push_zero _

/-- **The content of a view publishes `P + 1` sums.** -/
theorem size_accs_viewN {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (x y : Ext) :
    ((viewValsN cl pre logMax hgt v fri fin).accs x y).size = P + 1 := by
  simp [viewValsN, AlgValues.pubLast, viewVals]

theorem residual_accs_viewN {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (x y : Ext) :
    ((viewValsN cl pre logMax hgt v fri fin).accs x y).back?.getD 0 = 0 :=
  back_push_zero _

/-- **The dummy publishes `n` sums**, the last `0`. -/
theorem size_accs_dummyN (W : AlgWidths) (D : ℕ) (x y : Ext) :
    ((dummyValsN n S P WR cl pre W D).accs x y).size = n := by
  simp [dummyValsN]

theorem residual_accs_dummyN (W : AlgWidths) (D : ℕ) (x y : Ext) :
    ((dummyValsN n S P WR cl pre W D).accs x y).back?.getD 0 = 0 := by
  cases n <;> simp [dummyValsN, Array.back?]

end Sizes

/-- **A proof whose algebraic part is that of an engine with the public last sum** carries the
engine's sums and the public `0`: `P + 1 = n` sums when the engine publishes `P`, and residual
`0`, the verifier's `intermediateAccumulators.size == n` and `residual proof == 0`. -/
theorem intermediateAccumulators_of_algPart (pk : ProvingKey) (a : HidingAlg) (c : RunChal)
    (p : Wire.ZkShardProof) (h : algPartOf p = algPartAt pk a.pubLast c) :
    p.intermediateAccumulators.size =
        (a.accs c.stark.beta c.stark.gamma).size + 1 ∧
      Stark.residual p = 0 := by
  have hA : p.intermediateAccumulators = (a.accs c.stark.beta c.stark.gamma).push 0 :=
    congrArg AlgPart.accs h
  refine ⟨by rw [hA, size_push_zero], ?_⟩
  unfold Stark.residual
  rw [hA, back_push_zero]

/-! ## `LayReproducesP` -/

section Reproduces

variable {Cf β : Type} (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (NumOf : Cf → Fin n → (Fin P → Fp3Model) → NPoly w P)

/-- **Appending the public sum on both sides keeps `LayReproducesP`.** -/
theorem layReproducesP_pubLast (pk : ProvingKey) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (cl : ByteZk.Claims) (wt : WitBG n w P)
    (h : LayReproducesP C₀ NumOf pk algOf toC dec V lay cl wt) :
    LayReproducesP C₀ NumOf pk (fun wt r => (algOf wt r).pubLast) toC dec V
      (fun cl c v => (lay cl c v).pubLast) cl wt := by
  intro c r
  rw [algPartAt_pubLast, algPartAt_pubLast, h c r]

end Reproduces

section Concrete

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L) (W : AlgWidths)
  (sc : Fin R → Fp3Model) (D : ℕ)
  (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Finset Fp3Model)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)

include hL in
/-- **`LayReproducesP` for `algHonest2N` and `algLay2N`.** -/
theorem layReproduces2N (hmain : MainFixed cl wt) :
    LayReproducesP C₀ (numOfRec numAt) pk
      (algHonest2N (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc
        D claimsOf)
      (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap2 pk sc Pq)
      (algLay2N pk C₀ numAt cl pre L W D) (claimsOf wt) wt :=
  layReproducesP_pubLast C₀ (numOfRec numAt) pk _ _ _ _ _ _ _
    (layReproduces2 pk C₀ numAt cl pre L hL W sc D Pq claimsOf wt hmain)

include hL in
/-- **`LayReproducesP` for `algHonest3N` and `algLay2N`.** -/
theorem layReproduces3N (hmain : MainFixed cl wt) :
    LayReproducesP C₀ (numOfRec numAt) pk
      (algHonest3N pk C₀ numAt cl pre L W sc D fx claimsOf)
      (toCRec pk) (decOf (WR := WR) C₀ numAt L) (viewMap3 pk sc Pq fx)
      (algLay2N pk C₀ numAt cl pre L W D) (claimsOf wt) wt :=
  layReproducesP_pubLast C₀ (numOfRec numAt) pk _ _ _ _ _ _ _
    (layReproduces3 pk C₀ numAt cl pre L hL W sc D Pq fx claimsOf wt hmain)

/-! The premises that do not read the published sums. -/

theorem obsEmptyEq_honest_lay3N (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk (algHonest3N pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
      (algLay2N pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_honest_lay3 pk C₀ numAt cl pre L W sc D fx claimsOf hpre wt r cls c v

theorem claimShapeEq_honest_lay3N (hpre : PreFixed pre) (wt : WitBG n w P) (r : Rand C₀ WR)
    (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk (algHonest3N pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
        (algLay2N pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk (algHonest3N pk C₀ numAt cl pre L W sc D fx claimsOf wt r)
        (algLay2N pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_honest_lay3 pk C₀ numAt cl pre L W sc D fx claimsOf hpre wt r cls c v

theorem genOk_honest_lay3N {nF : ℕ} (hnF : (pubSchedule pk.pub).length ≤ nF)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub)
    (wt : WitBG n w P) (r : Rand C₀ WR) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead)
    (c₀ : RunChal) (O₀ : Opened) :
    GenOk pk (algOf pk.pub W (honestVals C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
        (claimsOf wt) wt r (honestFri3 pk C₀ numAt L sc fx (claimsOf wt) wt r)
        (honestFin3 pk C₀ numAt L sc D fx (claimsOf wt) wt r)).pubLast)
      (algOf pk.pub W (viewVals cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre v
        (layFri pk.pub v.2.2) (layFin2 pk.pub D v.2.2)).pubLast)
      c₀ O₀ nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) :=
  genOk_algOf pk W _ _ c₀ O₀ hnF hfixed

theorem obsEmptyEq_dummyN_lay2N (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ObsEmptyEq pk (algDummyN pk n S P WR cl pre W D)
      (algLay2N pk C₀ numAt cl pre L W D cls c v) :=
  obsEmptyEq_dummy_lay2 pk C₀ numAt cl pre L W D hpre cls c v

theorem claimShapeEq_dummyN_lay2N (hpre : PreFixed pre) (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    ClaimShapeEq pk (algDummyN pk n S P WR cl pre W D)
        (algLay2N pk C₀ numAt cl pre L W D cls c v) ∧
      SameDimsK pk (algDummyN pk n S P WR cl pre W D)
        (algLay2N pk C₀ numAt cl pre L W D cls c v) :=
  claimShapeEq_dummy_lay2 pk C₀ numAt cl pre L W D hpre cls c v

/-- **The condition `hM`** on the STARK prefix of the dummy with `n` sums. -/
theorem hM_dummyN :
    ∀ salts cls, (preZO pk (algDummyN pk n S P WR cl pre W D) salts cls).QueryBound
      (3 * treeQ (pubLogMaxHeight pk.pub) + 3 * extQ) :=
  qb_preZO pk (maxLogHeight_layBatch_le _ _ _ _) (fun _ _ => maxLogHeight_layBatch_le _ _ _ _)
    (fun _ _ _ => maxLogHeight_layBatch_le _ _ _ _)

end Concrete

end Cryptix.CertiFRI.Zk.WholeProof
