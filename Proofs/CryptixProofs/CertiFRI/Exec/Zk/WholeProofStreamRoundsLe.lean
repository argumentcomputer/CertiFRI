import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamKeyT
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyOkB

/-!
# At least one folding round per layer, from the layers at rounds

The truncated-rounds model rolls layer `h` in at round `h`: layer `h`, of log trace height
`ℓ_h`, sits on the level `lg - (ℓ_h + 1 + b)` of the first domain (`lg` its log height, `b` the
log blowup), and that level is the one reached after `h` rounds, `cumLogArity sched h`
(`layersAtRoundsB`, the runnable check; `layersAtRoundsB_eq` is the expression evaluated on the
fixtures in `CryptixTest/CertiFRI/Stark/V6ZkRoundsT.lean`).

This gives `rOf pk ≤ |sched|` (`rOf_le_of_layersAtRounds`): the layer heights strictly decrease
(`pairwise_pubLayers`), so if `R > |sched|` the levels of layers `R - 1` and `R` are both the sum
of the schedule, the truncated differences `lg - (ℓ_{R-1} + 1 + b) = lg - (ℓ_R + 1 + b)` with
`ℓ_{R-1} > ℓ_R` force both to `0`, and a nonempty schedule of positive arities has a positive sum.

`nizk_hidingSingle_concreteL` is `nizk_hidingSingle_concreteT` with `layersAtRoundsB` in place of
`rOf pk ≤ |pubSchedule|`. A key whose layer heights skip a fold level fails `layersAtRoundsB`
and is outside the model.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The layers are strictly decreasing -/

theorem pairwise_insertDesc (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· > ·) → (Fri.insertDesc x l).Pairwise (· > ·)
  | [], _ => by simp [Fri.insertDesc]
  | y :: ys, h => by
    have hy := List.pairwise_cons.mp h
    unfold Fri.insertDesc
    split
    · next hxy =>
      refine List.Pairwise.cons (fun z hz => ?_) h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact (hy.1 z hz).trans hxy
    · split
      · exact h
      · next hxy hne =>
        have hne' : x ≠ y := fun e => hne (by simp [e])
        refine List.Pairwise.cons (fun z hz => ?_) (pairwise_insertDesc x hy.2)
        rcases Fri.mem_insertDesc.mp hz with rfl | hz
        · omega
        · exact hy.1 z hz

theorem pairwise_foldr_insertDesc :
    ∀ l : List ℕ, (l.foldr Fri.insertDesc []).Pairwise (· > ·)
  | [] => List.Pairwise.nil
  | x :: l => pairwise_insertDesc x (pairwise_foldr_insertDesc l)

/-- The layers strictly decrease. -/
theorem pairwise_pubLayers (pub : ByteZk.SinglePublic) : (pubLayers pub).Pairwise (· > ·) :=
  pairwise_foldr_insertDesc _

/-! ## The layers at rounds -/

/-- The level of layer `h` in the first domain. -/
def lvlOfLayer (pub : ByteZk.SinglePublic) (h : ℕ) : ℕ :=
  pubLogMaxHeight pub - ((pubLayers pub).getD h 0 + 1 + pub.sys.fri.logBlowup)

/-- **Layer `h` sits on the level reached after `h` rounds**, for every layer. -/
def layersAtRoundsB (pub : ByteZk.SinglePublic) : Bool :=
  (List.range (pubLayers pub).length).all fun h =>
    lvlOfLayer pub h == cumLogArity (pubSchedule pub) h

/-- `layersAtRoundsB` is the check on the key's bitmap and log trace heights. -/
theorem layersAtRoundsB_eq (pub : ByteZk.SinglePublic) :
    layersAtRoundsB pub =
      (List.range (ZkConcreteChecks.layers pub.active pub.logDegrees).length).all fun h =>
        ZkConcreteChecks.lvlAt pub.sys pub.active pub.logDegrees h ==
          cumLogArity (ZkConcreteChecks.sched pub.sys pub.active pub.logDegrees) h :=
  rfl

/-- **At least one folding round per layer past the first**, from the layers at rounds and a
nonempty schedule of positive arities. -/
theorem rOf_le_of_layersAtRounds (pk : ProvingKey) (hB : layersAtRoundsB pk.pub = true)
    (hr : 1 ≤ (pubSchedule pk.pub).length) (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) :
    rOf pk ≤ (pubSchedule pk.pub).length := by
  by_contra hlt
  have hRl : rOf pk < (pubLayers pk.pub).length := by unfold rOf at hlt ⊢; omega
  have hall := List.all_eq_true.mp hB
  have e1 := hall (rOf pk) (List.mem_range.mpr hRl)
  have e2 := hall (rOf pk - 1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at e1 e2
  have hc : ∀ j, (pubSchedule pk.pub).length ≤ j →
      cumLogArity (pubSchedule pk.pub) j = (pubSchedule pk.pub).sum := fun j hj => by
    unfold cumLogArity
    rw [List.take_of_length_le hj]
  rw [hc _ (by omega)] at e1 e2
  have hgt : (pubLayers pk.pub).getD (rOf pk) 0 < (pubLayers pk.pub).getD (rOf pk - 1) 0 := by
    rw [List.getD_eq_getElem _ _ hRl, List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp (pairwise_pubLayers pk.pub) _ _ (by omega) hRl
      (by omega)
  have hsum : 0 < (pubSchedule pk.pub).sum := by
    have hm := List.getElem_mem (l := pubSchedule pk.pub) (by omega : 0 < _)
    exact (hpos _ hm).trans_le (List.le_sum_of_mem hm)
  unfold lvlOfLayer at e1 e2
  omega

/-! ## The concrete theorem without the round count -/

variable {w S P WR kOpen mw mo nR : ℕ}

open Classical in
/-- **Zero knowledge of the hiding single proof at the concrete maps of the key, with the layers
at rounds**: `nizk_hidingSingle_concreteT` with `layersAtRoundsB` in place of the round count. -/
theorem nizk_hidingSingle_concreteL (pk : ProvingKey) (D : NumData (nOf pk) w)
    (Num₀ : NumFam (nOf pk) w P) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout (nOf pk) w S P (rOf pk)) (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (fuel nF B : ℕ)
    (hok : KeyOk (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (hlr : layersAtRoundsB pk.pub = true)
    (oR : Fin (2 ^ kOpen))
    (hgood : HGoodStreamT (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin
      Pq fuel nF B oR)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {hfix Q1 Q2 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG (nOf pk) w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProve (circK (S := S) (P := P) pk D) pk fuel
          (algHonest2 (WR := WR) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk
            (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W (recSc pk.pub (rOf pk))
            Dfin claimsOf)
          nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)) -
      simGame (concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          (keyShape pk.pub) Num₀ D claimsOf pk (lookupLoss D)) (keyedA1 ms A1) A2
        (wholeProofSim (circK (S := S) (P := P) pk D) (numOfRec (numAtOf D)) MaskFloor.rdAdj pk
          fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) (toCRec pk)
          (decOf (WR := WR) (circK (S := S) (P := P) pk D) (numAtOf D) L) (viewK pk Pq)
          (algLay2 pk (circK (S := S) (P := P) pk D) (numAtOf D) D.cl pre L W Dfin) nF
          (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub) B)|
      ≤ zkLoss (pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries (pubSchedule pk.pub).length
          (tsOf (S := S) (P := P) (WR := WR) pk D.cl pre)
          (c1Of (S := S) (P := P) (WR := WR) pk D.cl pre) kOpen fuel nF B hfix Q1 Q2
          (lookupLoss D) :=
  nizk_hidingSingle_concreteT pk D Num₀ pre L W Dfin Pq claimsOf fuel nF B hok
    (rOf_le_of_layersAtRounds pk hlr hok.rounds hok.arities) oR hgood ms hh A1 A2 hA1 hA2

end Cryptix.CertiFRI.Zk.WholeProof
