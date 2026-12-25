import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFri

/-!
# Unshifted round points miss the decoded input points

The verifier folds the codeword of round `i` as values at the points of the subgroup of its
level, without the coset shift. Placing the honest round rows at these unshifted points
(`friPtU`, `recQU`) makes the query points of round `0` lie in the two-adic subgroup, while the
points at which the top polynomial's columns are opened (`decRec`'s `xs`, the decoded points
`ldePoint = 7 · d`) lie on the shifted coset, which meets no two-adic subgroup of order at most
`2 ^ 32` (`ldePoint_pow_ne_one`).

* `ldePoint_ne_domainPoint`: a decoded point is never an unshifted domain point;
* `not_mem_recQU_zero`: **the premise `hxQ` of the roll-in simulation fails** at the unshifted
  query points of round `0`, for every record and every decoded point.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver

variable {n w S P R WR kOpen mw mo nR q lg : ℕ}

/-- The unshifted point `k` of the codeword of round `i`: on level `cumLogArity i` of the
subgroup of the first domain. -/
noncomputable def friPtU (pub : SinglePublic) (i k : ℕ) : GoldilocksField :=
  Goldilocks.toZMod
    (Fri.domainPoint (F := Goldilocks) (pubLogMaxHeight pub) (cumLogArity (pubSchedule pub) i) k)

/-- The unshifted points of the codeword of round `i` at the rows the queries of a record
read. -/
def recQU (pub : SinglePublic) (x : Rec kOpen mw mo nR q lg) (i : ℕ) : Set Fp3Model :=
  {p | ∃ (t : Fin q) (s : ℕ), s < 2 ^ (pubSchedule pub).getD i 1 ∧
    p = algebraMap GoldilocksField Fp3Model
      (friPtU pub i (friRow pub i (x.idx t).val * 2 ^ (pubSchedule pub).getD i 1 + s))}

/-- An unshifted domain point is a `2 ^ 32`-th root of unity. -/
theorem domainPoint_pow_eq_one {m j k : ℕ} (hm : m ≤ 32) :
    Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) m j k) ^ 2 ^ 32 = 1 := by
  have hg := goldilocks_twoAdicGenerator_isPrimitiveRoot m hm
  have hdp : Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) m j k) =
      (Goldilocks.toZMod (Goldilocks.twoAdicGenerator m) ^ 2 ^ j) ^ reverseBitsLen k (m - j) :=
    (Exec.toModel_fieldPow goldilocks_refines _ _).trans
      (congrArg (· ^ _) (Exec.toModel_fieldPow goldilocks_refines _ _))
  rw [hdp, ← pow_mul, ← pow_mul]
  exact (hg.pow_eq_one_iff_dvd _).mpr
    (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hm) _) _)

/-- **A decoded point is never an unshifted domain point**: the first is `7 · d` with `d` a
two-adic root of unity, and `7` is not a `2 ^ 32`-th root of unity. -/
theorem ldePoint_ne_domainPoint {nLog j index m j' k : ℕ} (hn : nLog ≤ 32) (hm : m ≤ 32) :
    DecodeZk.ldePoint nLog j index ≠ Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) m j' k) :=
  fun h => DecodeZk.ldePoint_pow_ne_one (k := 32) hn le_rfl (by
    rw [h]
    exact domainPoint_pow_eq_one hm)

/-- **The premise `hxQ` fails at the unshifted round points**: no decoded point of a record, at
any level, is an unshifted query point of round `0`, when the first domain has at most `2 ^ 32`
points. -/
theorem not_mem_recQU_zero {C : HCircuit GoldilocksField Fp3Model 3 n w S P R}
    (pub : SinglePublic) (hn : pubLogMaxHeight pub ≤ 32) (L : DecodeZk.Layout n w S P R)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) (h : Fin (R + 1))
    (ℓ : Fin ((decRec (C := C) WR L x).mq h)) :
    algebraMap GoldilocksField Fp3Model ((decRec (C := C) WR L x).xs h ℓ) ∉ recQU pub x 0 := by
  rintro ⟨t, s, -, he⟩
  have hmem := ((x.levelPts (L.lvl h)).equivFin.symm ℓ).2
  unfold Rec.levelPts at hmem
  obtain ⟨t', ht'⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hmem)
  have hxs : (decRec (C := C) WR L x).xs h ℓ =
      DecodeZk.ldePoint (pubLogMaxHeight pub) (L.lvl h) (x.idx t').val := ht'.symm
  rw [hxs] at he
  exact ldePoint_ne_domainPoint hn hn ((algebraMap GoldilocksField Fp3Model).injective he)

end Cryptix.CertiFRI.Zk.WholeProof
