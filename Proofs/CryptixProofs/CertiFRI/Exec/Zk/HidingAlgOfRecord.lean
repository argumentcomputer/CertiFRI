import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfEval
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid
import CryptixProofs.CertiFRI.Theory.Domain.Bits

/-!
# The challenge record of a run and its decoding

The algebraic model reads the challenges of a run through a finite record (`Rec`): the
challenges `β`, `γ`, `α`, `ζ` and the lookup sum entering the first circuit (read off the claims),
the tensor batching weights up to the widest matrix and the most opening groups, the first folding
challenges, and the query indices reduced modulo the first domain. Arrays of a run are read at
fixed bounds (`getD`), the query indices padded to the number of queries, as the input and round
openings read them.

* `toRec cl c`: the record of the run challenges `c` under the claims `cl`;
* `toAlgRec`: the algebraic sample of a record, `toAlgRec_toRec`: it is `algSampleRC` of the run;
* `decRec L x`: the decoding of a record into the challenges of the model for any circuit: `ζ`,
  on each layer the distinct query points of its FRI level, every batching weight read at the
  opening group and column of the layout `L`;
* `ldePoint_mod`: the point of a query depends on its index modulo the first domain, and
  `exists_xs_decRec`: every padded query point of a level is one of the decoded points.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Zk.HidingProver

/-- The challenge record: `β`, `γ`, `α`, `ζ`, the entering lookup sum, the first two column
challenges, the opening challenges, the batching weights, the first folding challenge, the
folding challenges and the query indices. -/
structure Rec (kOpen mw mo nR q logMax : ℕ) where
  beta : Fp3Model
  gamma : Fp3Model
  alpha : Fp3Model
  zeta : Fp3Model
  acc0 : Fp3Model
  col0 : Fp3Model
  col1 : Fp3Model
  openCh : Fin kOpen → Fp3Model
  colW : Fin mw → Fp3Model
  openW : Fin mo → Fp3Model
  beta0 : Fp3Model
  betas : Fin nR → Fp3Model
  idx : Fin q → Fin (2 ^ logMax)
  deriving DecidableEq

variable {kOpen mw mo nR q logMax : ℕ}

/-- The record as a product. -/
def Rec.equivProd :
    Rec kOpen mw mo nR q logMax ≃
      (Fp3Model × Fp3Model × Fp3Model × Fp3Model × Fp3Model × Fp3Model × Fp3Model) ×
        (Fin kOpen → Fp3Model) × (Fin mw → Fp3Model) × (Fin mo → Fp3Model) × Fp3Model ×
          (Fin nR → Fp3Model) × (Fin q → Fin (2 ^ logMax)) where
  toFun x := ((x.beta, x.gamma, x.alpha, x.zeta, x.acc0, x.col0, x.col1), x.openCh, x.colW,
    x.openW, x.beta0, x.betas, x.idx)
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1,
    p.1.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype (Rec kOpen mw mo nR q logMax) :=
  Fintype.ofEquiv _ Rec.equivProd.symm

/-- **The record of the run challenges `c` under the claims `cl`.** -/
def toRec (kOpen mw mo nR q logMax : ℕ) (cl : ByteZk.Claims) (c : RunChal) :
    Rec kOpen mw mo nR q logMax where
  beta := GoldilocksExt3.toModel c.stark.beta
  gamma := GoldilocksExt3.toModel c.stark.gamma
  alpha := GoldilocksExt3.toModel c.stark.alpha
  zeta := GoldilocksExt3.toModel c.stark.zeta
  acc0 := GoldilocksExt3.toModel (claimsAccumulator c.stark.beta c.stark.gamma cl).2
  col0 := GoldilocksExt3.toModel (c.sched.colChallenges.getD 0 0)
  col1 := GoldilocksExt3.toModel (c.sched.colChallenges.getD 1 0)
  openCh b := GoldilocksExt3.toModel (c.sched.openChallenges.getD b 0)
  colW i := GoldilocksExt3.toModel (c.sched.colWeights.getD i 0)
  openW o := GoldilocksExt3.toModel (c.sched.openWeights.getD o 0)
  beta0 := GoldilocksExt3.toModel (c.betas.getD 0 0)
  betas i := GoldilocksExt3.toModel (c.betas.getD i 0)
  idx t := ⟨c.indices.getD t 0 % 2 ^ logMax, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The algebraic sample of a record. -/
def toAlgRec (x : Rec kOpen mw mo nR q logMax) : DecodeZk.AlgSample kOpen :=
  (x.zeta, (x.col0, x.col1), x.openCh, x.beta0)

theorem toAlgRec_toRec (cl : ByteZk.Claims) (c : RunChal) :
    toAlgRec (toRec kOpen mw mo nR q logMax cl c) = algSampleRC kOpen c :=
  rfl

/-- The batching weight of opening group `o` and column `col`, zero past the bounds. -/
def Rec.weight (x : Rec kOpen mw mo nR q logMax) (o col : ℕ) : Fp3Model :=
  (if h : o < mo then x.openW ⟨o, h⟩ else 0) * (if h : col < mw then x.colW ⟨col, h⟩ else 0)

/-- The distinct points at which the verifier reads FRI level `j`. -/
noncomputable def Rec.levelPts (x : Rec kOpen mw mo nR q logMax) (j : ℕ) :
    Finset GoldilocksField :=
  (List.ofFn fun t => DecodeZk.ldePoint logMax j (x.idx t).val).toFinset

/-- **The decoding of a record**, for any circuit of the model. -/
noncomputable def decRec {n w S P R : ℕ} {C : HCircuit GoldilocksField Fp3Model 3 n w S P R}
    (WR : ℕ) (L : DecodeZk.Layout n w S P R) (x : Rec kOpen mw mo nR q logMax) : HChal C WR where
  ζ := x.zeta
  mq h := (x.levelPts (L.lvl h)).card
  xs h ℓ := ((x.levelPts (L.lvl h)).equivFin.symm ℓ).1
  wZ ci := x.weight (L.oZ ci) (L.cZ ci)
  wZg ci := x.weight (L.oZg ci) (L.cZg ci)
  wS cs := x.weight (L.oS cs) (L.cS cs)
  wM pj := x.weight (L.oM pj) (L.cM pj)
  cR i := x.weight L.oR i

/-- **The point of a query depends on its index modulo the first domain.** -/
theorem ldePoint_mod (nLog j i : ℕ) :
    DecodeZk.ldePoint nLog j (i % 2 ^ nLog) = DecodeZk.ldePoint nLog j i := by
  have key : (i % 2 ^ nLog) >>> j % 2 ^ (nLog - j) = i >>> j % 2 ^ (nLog - j) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hk : k < nLog - j
    · have : j + k < nLog := by omega
      simp [hk, this]
    · simp [hk]
  have hr : reverseBitsLen ((i % 2 ^ nLog) >>> j) (nLog - j) =
      reverseBitsLen (i >>> j) (nLog - j) := by
    rw [← Domain.reverseBitsLen_mod, key, Domain.reverseBitsLen_mod]
  simp only [DecodeZk.ldePoint, Fri.domainPoint, hr]

/-- **Every padded query point of a level is a decoded point.** -/
theorem exists_xs_decRec {n w S P R : ℕ} {C : HCircuit GoldilocksField Fp3Model 3 n w S P R}
    (WR : ℕ) (L : DecodeZk.Layout n w S P R) (x : Rec kOpen mw mo nR q logMax)
    (h : Fin (R + 1)) (t : Fin q) :
    ∃ ℓ, (decRec (C := C) WR L x).xs h ℓ = DecodeZk.ldePoint logMax (L.lvl h) (x.idx t).val := by
  have hm : DecodeZk.ldePoint logMax (L.lvl h) (x.idx t).val ∈ x.levelPts (L.lvl h) :=
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨t, rfl⟩)
  exact ⟨(x.levelPts (L.lvl h)).equivFin ⟨_, hm⟩, by simp [decRec]⟩

/-- The point of the padded query `t` of the run, at a level, is a decoded point of the record. -/
theorem exists_xs_decRec_toRec {n w S P R : ℕ}
    {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} (WR : ℕ) (L : DecodeZk.Layout n w S P R)
    (cl : ByteZk.Claims) (c : RunChal) (h : Fin (R + 1)) (t : Fin q) :
    ∃ ℓ, (decRec (C := C) WR L (toRec kOpen mw mo nR q logMax cl c)).xs h ℓ =
      DecodeZk.ldePoint logMax (L.lvl h) (c.indices.getD t 0) := by
  obtain ⟨ℓ, hℓ⟩ := exists_xs_decRec (C := C) WR L (toRec kOpen mw mo nR q logMax cl c) h t
  exact ⟨ℓ, hℓ.trans (ldePoint_mod _ _ _)⟩

end Cryptix.CertiFRI.Zk.WholeProof
