import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfAccs
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfConcrete3Per

/-!
# The engines with `n` published sums, per-circuit widths

`HidingAlgOfAccs.lean` for the model `HCircuitPer`: the honest engines `algHonest2N`,
`algHonest3N` and the layout `algLay2N` append the public last sum `0` to the `P` published sums
of `algHonest2`, `algHonest3` and `algLay2`; the dummy `algDummyN` publishes `n` zero sums. The
contents with the public last sum `honestValsN`, `viewValsN` are those of
`HidingAlgOfValuesPer.lean`.

* `size_accs_*N`, `residual_accs_*N`: the number of published sums and the last one;
* `layReproduces2N`, `layReproduces3N`: **`LayReproducesP`** with the public last sum;
* the premises that do not read the published sums, from those without it.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}

/-! ## The engines with `n` published sums -/

section Defs

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])

/-- The dummy's content with `n` zero sums. -/
def dummyValsN (n : ℕ) (S : Fin n → ℕ) (P WR : ℕ) {w : Fin n → ℕ}
    (cl : (c : Fin n) → ColLayout (w c))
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
def algDummyN (n : ℕ) (S : Fin n → ℕ) (P WR : ℕ) {w : Fin n → ℕ}
    (cl : (c : Fin n) → ColLayout (w c))
    (pre : StarkChal → Array (Array (Array Ext))) (W : AlgWidths) (D : ℕ) : HidingAlg :=
  algOf pk.pub W (dummyValsN n S P WR cl pre W D)

theorem algHonest2N_eq (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) :
    algHonest2N (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r =
      algOf pk.pub W (honestValsN C₀ numAt cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre
        (claimsOf wt) wt r
        (honestFri2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc wt r)
        (honestFin2 (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (q := pk.pub.sys.fri.numQueries) pk.pub C₀ numAt (claimsOf wt) L sc D wt r)) := rfl

theorem algLay2N_eq (cls : ByteZk.Claims) (c : RunChal)
    (v : HView (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls c)) FriRead) :
    algLay2N pk C₀ numAt cl pre L W D cls c v =
      algOf pk.pub W (viewValsN cl (pubLogMaxHeight pk.pub) (hgtOf pk.pub) pre v
        (layFri pk.pub v.2.2) (layFin2 pk.pub D v.2.2)) := rfl

end Defs

/-! ## Sizes and the residual -/

section Sizes

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))

/-- **The honest content publishes `P + 1` sums.** -/
theorem size_accs_honestN (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (β γ : Ext) :
    ((honestValsN C₀ numAt cl logMax hgt pre cls wt r fri fin).accs β γ).size = P + 1 := by
  simp [honestValsN, AlgValues.pubLast, honestVals]

/-- The last honest sum is `0`. -/
theorem residual_accs_honestN (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) (cls : ByteZk.Claims)
    (wt : WitBG n w P) (r : Rand C₀ WR)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (β γ : Ext) :
    ((honestValsN C₀ numAt cl logMax hgt pre cls wt r fri fin).accs β γ).back?.getD 0 = 0 :=
  back_push_zero _

/-- **The content of a view publishes `P + 1` sums.** -/
theorem size_accs_viewN {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (x y : Ext) :
    ((viewValsN cl logMax hgt pre v fri fin).accs x y).size = P + 1 := by
  simp [viewValsN, AlgValues.pubLast, viewVals]

theorem residual_accs_viewN {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (x y : Ext) :
    ((viewValsN cl logMax hgt pre v fri fin).accs x y).back?.getD 0 = 0 :=
  back_push_zero _

/-- **The dummy publishes `n` sums**, the last `0`. -/
theorem size_accs_dummyN (W : AlgWidths) (D : ℕ) (x y : Ext) :
    ((dummyValsN n S P WR cl pre W D).accs x y).size = n := by
  simp [dummyValsN]

theorem residual_accs_dummyN (W : AlgWidths) (D : ℕ) (x y : Ext) :
    ((dummyValsN n S P WR cl pre W D).accs x y).back?.getD 0 = 0 := by
  cases n <;> simp [dummyValsN, Array.back?]

end Sizes

/-! ## `LayReproducesP` -/

section Reproduces

variable {Cf β : Type} (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (NumOf : Cf → NumFam n w P)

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

variable (pk : ProvingKey) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZkPer.Layout n w S P R) (hL : LevelsOk pk.pub C₀ L) (W : AlgWidths)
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

end Cryptix.CertiFRI.Zk.WholeProofPer
