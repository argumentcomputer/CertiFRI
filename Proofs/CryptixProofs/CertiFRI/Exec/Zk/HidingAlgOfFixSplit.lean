import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRollIns3

/-!
# Splitting the level match into the witness batches and the fixed batch

The level polynomial of round `j` is the sum over the opening groups of the level; it splits
into the groups of the first three batches (the columns of the witness, the masks, the slices and
the randomizer) and those of batch `3` (the fixed columns of the key) (`lvlPoly_split`). Level
`j` of the model with the public addition is level `j` of the model plus `F_j`, for
`j ≤ R` (`rollAt_addFix`). So `LevelMatch3` holds when the first part is level `j` of the model
and the second part is the public addition (`levelMatch3_of`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

variable {n w S P R WR kOpen mw mo nR q lg : ℕ}

/-- The part of the level polynomial over the opening groups whose batch satisfies `p`. -/
noncomputable def lvlPolyIf (p : ℕ → Prop) [DecidablePred p] (Pc : ℕ → ℕ → ℕ → GoldilocksField[X])
    (sched : TensorSchedule Ext) (pts : Array Ext) (ops : List OpeningRef) : Fp3Model[X] :=
  (ops.zipIdx.map fun oo => if p oo.1.batch then ∑ col ∈ Finset.range oo.1.width,
    C (DecodeZk.decWeight (tcOf sched) oo.2 col) *
      deepQuot (Pc oo.1.batch oo.1.matrix col)
        (GoldilocksExt3.toModel (pts.getD oo.1.pointIdx 0)) else 0).sum

/-- **The level polynomial is the part of the witness batches plus the part of the fixed
batch.** -/
theorem lvlPoly_split (Pc : ℕ → ℕ → ℕ → GoldilocksField[X]) (sched : TensorSchedule Ext)
    (pts : Array Ext) (ops : List OpeningRef) :
    lvlPoly Pc sched pts ops =
      lvlPolyIf (· ≠ 3) Pc sched pts ops + lvlPolyIf (· = 3) Pc sched pts ops := by
  unfold lvlPoly lvlPolyIf
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun oo _ => ?_
  by_cases h : oo.1.batch = 3
  · simp [h]
  · simp [h]

/-- **Level `j` with the public addition** is level `j` plus `F_j` for `j ≤ R`. -/
theorem rollAt_addFix (fx : Rec kOpen mw mo nR q lg → ℕ → Fp3Model[X])
    (x : Rec kOpen mw mo nR q lg) (p : Fp3Model[X] × (Fin R → Fp3Model[X])) (j : ℕ) :
    rollAt (addFix fx x p).2 (addFix fx x p).1 j =
      rollAt p.2 p.1 j + if j ≤ R then fx (noFri x) j else 0 := by
  unfold rollAt addFix
  by_cases h0 : j = 0
  · subst h0
    simp
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hR : j - 1 < R
    · rw [dite_eq_left hR, dite_eq_left hR, ite_eq_left (show j ≤ R by omega)]
      show p.2 ⟨j - 1, hR⟩ + fx (noFri x) (j - 1 + 1) = _
      congr 2
      omega
    · rw [dite_eq_right hR, dite_eq_right hR, ite_eq_right (show ¬ j ≤ R by omega), add_zero]

section Match

variable (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal)

/-- The opening groups of level `j` of the honest claims. -/
noncomputable abbrev hops (j : ℕ) : List OpeningRef :=
  levelOpenings pk.pub.sys.fri.logBlowup
    (claimShape (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c)) (pubLogMaxHeight pk.pub)
    (cumLogArity (pubSchedule pk.pub) j)

/-- **`LevelMatch3` from its two parts**: the part of the witness batches is level `j` of the
model, and the part of the fixed batch is the public addition `F_j` (zero past `R`). -/
theorem levelMatch3_of
    (hw : ∀ j ≤ (pubSchedule pk.pub).length,
      lvlPolyIf (· ≠ 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
          (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
          (hops pk C₀ numAt cl pre claimsOf wt r c j) =
        rollAt (topOf pk.pub C₀ numAt L wt r
            (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).2
          (topOf pk.pub C₀ numAt L wt r
            (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk (claimsOf wt) c)).1 j)
    (hf : ∀ j ≤ (pubSchedule pk.pub).length,
      lvlPolyIf (· = 3) (colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
          (claimPoints (hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
          (hops pk C₀ numAt cl pre claimsOf wt r c j) =
        if j ≤ R then fx (noFri (toCRec pk (claimsOf wt) c)) j else 0) :
    LevelMatch3 pk C₀ numAt cl pre L fx fp claimsOf wt r c := by
  intro j hj
  rw [lvlPoly_split, hw j hj, hf j hj]
  exact (rollAt_addFix fx _ _ j).symm

end Match

end Cryptix.CertiFRI.Zk.WholeProof
