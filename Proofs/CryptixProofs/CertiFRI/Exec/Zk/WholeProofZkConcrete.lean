import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkFinalScaled
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFaithful2
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestLogup
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestDeg
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLevels

/-!
# Zero knowledge of the hiding single proof at the concrete maps

## The relation

`concreteRel` is `wholeRel` at the circuit of the key's shape, the numerators `numAtOf D` and the
record map `toCRec`, together with an honest witness `HonestRowsWit` (which carries `MainFixed`).
The witness built from the honest lookup trace satisfies it (`concreteRel_of_logupWit`).

## The good-record condition at the concrete decoding

The decoding `decRec` reads the randomizer coefficients `cR i` off the column weights of the
record. The record of run challenges whose tensor schedule has no column weights has `cR = 0`, so
the span condition of `HGoodM` fails there, while its algebraic sample, which does not read the
column weights, can be any sample. So the good-record condition of the whole-proof theorem
(every record whose algebraic sample is good is a good record) fails for the concrete maps,
whatever `toAlg` agrees with the scaled sample on the records of runs (`not_hgood_concrete`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Zk.HidingHeightsMask Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Polynomial

/-! ## The relation -/

section Rel

variable {n w S P R kOpen mw mo nR : ℕ}

/-- **The relation at the concrete maps**: `wholeRel` and an honest witness. -/
def concreteRel (sh : HShape n R) (Num₀ : NumFam n w P) (D : NumData n w)
    (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (εL : ℝ) :
    KStmt → WitBG n w P → Prop :=
  fun s wt =>
    wholeRel (sh.circuit (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk) εL s wt ∧
    HonestRowsWit D (accBG s.1) wt

/-- The loss of the honesty of the witness: one bad pair `(β, γ)` per lookup message and row. -/
noncomputable def lookupLoss (D : NumData n w) : ℝ :=
  (∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3

/-- **The witness of the honest lookup trace satisfies `concreteRel`.** -/
theorem concreteRel_of_logupWit (sh : HShape n R) (hok : sh.Ok) (D : NumData n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hS : 1 ≤ S) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt) (t0 : Fin n → Fin w → GoldilocksField[X])
    (hcl : claimsOf (logupWit (P := P) D t0 (accBG s.1)) = s.1)
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hnodup : ∀ c, (D.cl c).stage2.Nodup) (hdisj : ∀ c, ∀ i ∈ (D.cl c).stage2, i ∉ (D.cl c).main)
    (hPn : P + 1 = n)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hbal : ∀ b g, (∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0) →
      accBG s.1 b g + ∑ c ∈ Finset.range n, totAt (P := P) D t0 b g c = 0)
    (hdeg : ∀ b g α, NumDegOk (sh.circuit (S := S) (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) sh Num₀ D claimsOf pk
      (lookupLoss D) s (logupWit (P := P) D t0 (accBG s.1)) :=
  ⟨wholeRel_of_logupWit D sh hok hk hS Num₀ pk claimsOf s t0 hcl hcov htdeg hplain hfix hwid
      hnodup hdisj hPn hzero hbal hdeg,
    honestRowsWit_logupWit D t0 _ htdeg (fun c => by rw [hk c]; exact (hok _).2) hplain hfix
      hwid hnodup hdisj hPn hzero hbal⟩

end Rel

/-! ## The good-record condition fails at the concrete decoding -/

section NotGood

/-- For fewer than `p` opening challenges, some algebraic sample is neither `AlgBad` nor
`BetaBad`: the bad samples have density at most `3 / p² + (kOpen + 2) / p³ < 1`. -/
theorem exists_good_sample {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (hk : kOpen < Goldilocks.order) :
    ∃ s : DecodeZk.AlgSample kOpen, ¬ (DecodeZk.AlgBad oR s ∨ DecodeZk.BetaBad s) := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have h := DecodeZk.avg_algBad_betaBad_le oR
  have h1 : avg (fun s : DecodeZk.AlgSample kOpen =>
      DecodeZk.ind (DecodeZk.AlgBad oR s ∨ DecodeZk.BetaBad s)) = 1 := by
    have : (fun s : DecodeZk.AlgSample kOpen =>
        DecodeZk.ind (DecodeZk.AlgBad oR s ∨ DecodeZk.BetaBad s)) = fun _ => 1 := by
      funext s
      unfold DecodeZk.ind
      rw [ite_eq_left (hall s)]
    rw [this, avg_const]
  rw [h1] at h
  unfold ByteZk.algBad at h
  have hq : (16 : ℝ) ≤ (Goldilocks.order : ℝ) := by unfold Goldilocks.order; norm_num
  have hkq : (kOpen : ℝ) ≤ (Goldilocks.order : ℝ) := by exact_mod_cast hk.le
  have hpos : (0 : ℝ) < (Goldilocks.order : ℝ) := by linarith
  have key : 3 / (Goldilocks.order : ℝ) ^ 2 + kOpen / (Goldilocks.order : ℝ) ^ 3 +
      2 / (Goldilocks.order : ℝ) ^ 3 =
      (3 * Goldilocks.order + kOpen + 2) / (Goldilocks.order : ℝ) ^ 3 := by
    field_simp
  rw [key, le_div_iff₀ (by positivity), one_mul] at h
  have hlt : 3 * (Goldilocks.order : ℝ) + kOpen + 2 < (Goldilocks.order : ℝ) ^ 3 := by
    have hsq : 16 * (Goldilocks.order : ℝ) ≤ (Goldilocks.order : ℝ) * (Goldilocks.order : ℝ) :=
      mul_le_mul_of_nonneg_right hq hpos.le
    have hcb : (Goldilocks.order : ℝ) * (Goldilocks.order : ℝ) ≤ (Goldilocks.order : ℝ) ^ 3 := by
      rw [pow_succ, sq]
      exact le_mul_of_one_le_right (mul_nonneg hpos.le hpos.le) (by linarith only [hq])
    linarith only [hq, hkq, hsq, hcb]
  linarith only [h, hlt]

/-- Run challenges with the given algebraic sample and no column weights. -/
noncomputable def runOfSample {kOpen : ℕ} (s : DecodeZk.AlgSample kOpen) : RunChal :=
  ⟨⟨0, 0, 0, eOf s.1⟩,
    ⟨#[eOf s.2.1.1, eOf s.2.1.2], Array.ofFn fun b : Fin kOpen => eOf (s.2.2.1 b), #[], #[]⟩,
    #[eOf s.2.2.2], #[]⟩

theorem algSampleRC_runOfSample {kOpen : ℕ} (s : DecodeZk.AlgSample kOpen) :
    algSampleRC kOpen (runOfSample s) = s := by
  obtain ⟨z, ⟨r0, r1⟩, o, b⟩ := s
  simp only [algSampleRC, runOfSample, toModel_eOf]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_))
  · simp [Array.getD_eq_getD_getElem?, toModel_eOf]
  · simp [Array.getD_eq_getD_getElem?, toModel_eOf]
  · simp [Array.getD_eq_getD_getElem?, toModel_eOf]

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- The record of run challenges with no column weights decodes to zero randomizer
coefficients. -/
theorem cR_decOf_runOfSample (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZk.Layout n w S P R) (cls : ByteZk.Claims) (s : DecodeZk.AlgSample kOpen)
    (i : Fin WR) :
    (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls (runOfSample s))).cR i =
      0 := by
  simp [decOf, decRec, Rec.weight, toRec, runOfSample, GoldilocksExt3.toModel_zero]

/-- **The good-record condition fails at the concrete decoding**: for every `toAlg` equal on
the records of runs to the algebraic sample scaled by `u ≠ 0`, some record has a good algebraic
sample and is not a good record, whatever the FRI maps. -/
theorem not_hgood_concrete (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZk.Layout n w S P R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (rs : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) →
      List (ℕ × Fp3Model))
    (Q : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Set Fp3Model)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (sc : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → Fin R →
      Fp3Model)
    (oR : Fin (2 ^ kOpen)) (hk : kOpen < Goldilocks.order)
    (toAlg : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) →
      DecodeZk.AlgSample kOpen)
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toCRec pk cl c) = scaleβ u (algSampleRC kOpen c)) :
    ¬ ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ (numOfRec numAt) rd (decOf (WR := WR) C₀ numAt L) rs Q Pq sc x := by
  intro hg
  obtain ⟨s, hs⟩ := exists_good_sample oR hk
  have hx := hg (toCRec pk #[] (runOfSample (scaleβ u⁻¹ s))) (by
    rw [htoAlg, algSampleRC_runOfSample, scaleβ_scaleβ_inv hu]
    exact hs)
  have hspan := hx.1.span
  have hle : Submodule.span GoldilocksField (Set.range (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk #[]
        (runOfSample (scaleβ u⁻¹ s)))).cR) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [cR_decOf_runOfSample]
    exact Submodule.zero_mem _
  rw [hspan] at hle
  have h1 : (1 : Fp3Model) ∈ (⊥ : Submodule GoldilocksField Fp3Model) := hle Submodule.mem_top
  exact one_ne_zero ((Submodule.mem_bot GoldilocksField).mp h1)

end NotGood

end Cryptix.CertiFRI.Zk.WholeProof
