import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonStark
import CryptixProofs.CertiFRI.Exec.Stark.StateZk

/-!
# The hiding STARK state function over `GoldilocksExt3`, Endpoint 1 zero-knowledge profile

Concrete instance of `Exec/Stark/StateZk.lean` over `GoldilocksExt3` (`Fp3Model`,
`|K| = p ^ 3`) for `FriParams.ultraCompact400KBZk` (`logBlowup = 4`, 8-ary folding, 55 queries,
query proof of work `30`) at `θ = 37 / 128`, Johnson list bound `L = 10`:

* `roundErrJZk_le_128`: every round error of the hiding state function is at most
  `(3 / 4) / 2 ^ 128`, under explicit size hypotheses on `L * (constraintBound - 1)` and on
  `L * zetaBoundZk + cosetBoundZk`.
* `rbrSound_pcsTensorMultiJZk_ultraCompact400KBZk`: the opening protocol of every supported hiding
  shard, at the hiding claim shape, has round errors `(3 / 4) / 2 ^ 128`; this is the
  shape-generic multi-arity tensor PCS theorem at `hidingShape`.
* `prob_not_goodLogZk_ultraCompact400KBZk`: the probability that the log of an `N`-query
  computation is not good for the hiding state function is at most
  `N * (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`.

## The size hypotheses

The round of `ζ` costs `L * zetaBoundZk / |K| + cosetBoundZk / |K|`. With columns committed at
twice the trace height, `zetaBoundZk` is about twice `zetaBound` and `cosetBoundZk =
8 (C + 1) 2 ^ (maxLogDegree + 1 + logBlowup)` about twice `cosetBound`, so the hypothesis on the
round of `ζ` is `4 · 2 ^ 128 · (10 · zetaBoundZk + cosetBoundZk) ≤ 3 p ^ 3`, that is
`10 · zetaBoundZk + cosetBoundZk ≤ (3 / 4) p ^ 3 / 2 ^ 128 ≈ 2 ^ 63.6`. The constraint round is
unchanged: the circuits of the hiding check have the constraints of the circuits
(`constraintBound_hidingView`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section JohnsonErrZk

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- **Every round error of the hiding state function is at most `(3 / 4) / 2 ^ 128`** over
`GoldilocksExt3`, provided the Johnson list bound `L` times the constraint bound and the hiding
out-of-domain bound fit under `(3 / 4) · p ^ 3 / 2 ^ 128`. -/
theorem roundErrJZk_le_128 (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBoundZk sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJZk starkModel sys L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  unfold roundErrJZk
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * zetaBoundZk sys + cosetBoundZk sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h
    linarith
  · exact le_rfl

end JohnsonErrZk

section JohnsonPcsZk

variable {D : Type} [Inhabited D] [DecidableEq D]

omit [Inhabited D] [DecidableEq D] in
/-- **The opening protocol of every supported hiding shard of an
`FriParams.ultraCompact400KBZk` system (`θ = 37 / 128`)** has round errors `(3 / 4) / 2 ^ 128`:
the multi-arity tensor PCS theorem holds for every claim shape in the cap, and the hiding claim
shape is one. -/
theorem rbrSound_pcsTensorMultiJZk_ultraCompact400KBZk (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (hcap : 0 < sys.fri.maxLogArity)
    (prm : HidingParams) (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model)
    (hs : SupportedZk starkModel sys prm v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk starkModel sys prm)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk starkModel sys prm hs hcap) (37 / 128)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 128 := by
  refine rbrSound_pcsTensorMultiJZk_of_nonempty (hcap := hcap) (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hmax : logMaxHeight sys.fri.logBlowup (v.shapeZk starkModel sys prm) ≤ 32 := hs.two
  have hk := hs.cap
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_ultraCompact400KBZk_full _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hk

end JohnsonPcsZk

section JohnsonStarkZk

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- **Bad logs of the hiding state function, Endpoint 1 zero-knowledge profile.** For an
`FriParams.ultraCompact400KBZk` system over `GoldilocksExt3` (`θ = 37 / 128`, `L = 10`) whose
sizes satisfy `hC` and `hZ`, in any computation of `N` queries to the incremental-sponge oracle
the log fails `GoodLogSponge` for the hiding state function with probability at most
`N · (3 / 4) / 2 ^ 128 + 3 N ^ 2 / (2 |D|)`. -/
theorem prob_not_goodLogZk_ultraCompact400KBZk (s₀ : D) (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (prm : HidingParams)
    (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds) (r : ℕ)
    (hC : 4 * 2 ^ 128 * (10 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (10 * zetaBoundZk sys + cosetBoundZk sys) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {α : Type}
    {c : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) α}
    {N : ℕ} (hc : c.QueryBound N) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun _ l => ¬ GoodLogSponge
        (sdoomedTensorMultiJLZk starkModel sys prm hcap V (37 / 128) B) s₀ r l) c []
      ≤ N * ((3 / 4 : ℝ) / 2 ^ 128) + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) := by
  intro hcap
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact prob_not_goodLogTensorMultiSpongeJZk_le s₀ starkModel sys prm hcap (37 / 128) B V r
    (by positivity) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10)
    (by rw [hlb]; norm_num) hfslots (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorMultiJZk_ultraCompact400KBZk sys hfri hcap prm v hs)
    (roundErrJZk_le_128 sys 10 hC hZ) (by positivity) hc

end JohnsonStarkZk

end Cryptix.CertiFRI.P3.GoldilocksExt3
