import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputRows

/-!
# The folding rounds of the model, read off the run and off the view

The FRI part of the model (`friMap`, `multiRollView`) folds the top polynomial with the arities
of the key's schedule (`pubSchedule`) and the folding challenges of the record, rolling in the
reduced openings of the lower layers with the factors `β ^ (2 ^ a)`. The codeword of round `i`
holds, in row `rr`, the values of layer `i` at the points `friPt i (rr · 2 ^ a + s)`, `s < 2 ^ a`;
the view records the values of the layers on the sets `recQ x i` of the points of the queried
rows.

* `recRs`, `recCw`, `friPt`, `recQ`: the rounds, the roll-in factors, the points of the
  codewords and the queried points of a record;
* `mrLayer_congr_prefix`: layer `i` depends only on the rounds before `i`;
* `realW_congr`: the reduced openings depend on the decoded challenges only through `ζ` and the
  batching weights;
* `friPt_mod`: the point of a queried row depends on the query index modulo the first domain.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

variable {n w S P R WR kOpen mw mo nR q lg : ℕ}

/-! ## Rounds and points of a record -/

section Rounds

/-- Folding challenge `i` of a record, zero past the bound. -/
def recBeta (x : Rec kOpen mw mo nR q lg) (i : ℕ) : Fp3Model :=
  if h : i < nR then x.betas ⟨i, h⟩ else 0

/-- The rounds of the model: the arities `2 ^ a` of the key's schedule and the folding
challenges of the record. -/
def recRs (pub : SinglePublic) (x : Rec kOpen mw mo nR q lg) : List (ℕ × Fp3Model) :=
  (pubSchedule pub).zipIdx.map fun ai => (2 ^ ai.1, recBeta x ai.2)

/-- The roll-in factor of round `j`: `β_j ^ (2 ^ a_j)`. -/
noncomputable def recCw (pub : SinglePublic) (x : Rec kOpen mw mo nR q lg) (j : ℕ) : Fp3Model :=
  recBeta x j ^ (2 ^ (pubSchedule pub).getD j 1)

/-- The point `k` of the codeword of round `i`: on level `cumLogArity i` of the first domain,
shifted by the coset shift to the power `2 ^ cumLogArity i`. -/
noncomputable def friPt (pub : SinglePublic) (i k : ℕ) : GoldilocksField :=
  Goldilocks.toZMod TwoAdicOps.cosetShift ^ (2 ^ cumLogArity (pubSchedule pub) i) *
    Goldilocks.toZMod
      (Fri.domainPoint (F := Goldilocks) (pubLogMaxHeight pub) (cumLogArity (pubSchedule pub) i)
        k)

/-- The row of the codeword of round `i` that the query of index `idx` reads. -/
def friRow (pub : SinglePublic) (i idx : ℕ) : ℕ :=
  idx >>> cumLogArity (pubSchedule pub) (i + 1)

/-- The points of the codeword of round `i` at the rows the queries of a record read. -/
def recQ (pub : SinglePublic) (x : Rec kOpen mw mo nR q lg) (i : ℕ) : Set Fp3Model :=
  {p | ∃ (t : Fin q) (s : ℕ), s < 2 ^ (pubSchedule pub).getD i 1 ∧
    p = algebraMap GoldilocksField Fp3Model
      (friPt pub i (friRow pub i (x.idx t).val * 2 ^ (pubSchedule pub).getD i 1 + s))}

end Rounds

/-! ## Layers depend on the rounds before them -/

section Prefix

variable {K : Type*} [Field K]

theorem mrLayer_congr_prefix (rs rs' : List (ℕ × K)) (c c' : ℕ → K) (W : ℕ → K[X]) (G : K[X])
    (i : ℕ) (h : ∀ j < i, Zk.mrArity rs j = Zk.mrArity rs' j ∧ Zk.mrChal rs j = Zk.mrChal rs' j ∧
      c j = c' j) :
    Zk.mrLayer rs c W G i = Zk.mrLayer rs' c' W G i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := h i (by omega)
    rw [Zk.mrLayer_succ, Zk.mrLayer_succ, ih fun j hj => h j (by omega), h1, h2, h3]

end Prefix

/-! ## The reduced openings read only `ζ` and the weights -/

section Congr

theorem realW_congr {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} (ch ch' : HChal C WR)
    (hζ : ch.ζ = ch'.ζ) (hZ : ch.wZ = ch'.wZ) (hZg : ch.wZg = ch'.wZg) (hS : ch.wS = ch'.wS)
    (hM : ch.wM = ch'.wM) (t : Fin n → Fin w → GoldilocksField[X]) (A₀ : Fin P → Fp3Model)
    (x : XRand C) (h : Fin (R + 1)) :
    realW C ch t A₀ x h = realW C ch' t A₀ x h := by
  simp only [realW, witW, zg, hζ, hZ, hZg, hS, hM]

end Congr

/-! ## Points modulo the first domain -/

section Mod

theorem shiftRight_mod_two_pow (i n c : ℕ) :
    (i % 2 ^ n) >>> c = (i >>> c) % 2 ^ (n - c) := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < n - c
  · have : c + k < n := by omega
    simp [hk, this]
  · have : ¬ c + k < n := by omega
    simp [hk, this]

theorem mul_two_pow_add_mod (X k a s : ℕ) :
    ((X % 2 ^ k) * 2 ^ a + s) % 2 ^ (k + a) = (X * 2 ^ a + s) % 2 ^ (k + a) := by
  conv_rhs => rw [← Nat.mod_add_div X (2 ^ k)]
  rw [add_mul, add_assoc, add_comm ((2 ^ k * (X / 2 ^ k)) * 2 ^ a), ← add_assoc,
    show (2 ^ k * (X / 2 ^ k)) * 2 ^ a = (X / 2 ^ k) * 2 ^ (k + a) by rw [pow_add]; ring,
    Nat.add_mul_mod_self_right]

/-- The domain point of index `k` on level `j` reads `k` modulo `2 ^ (nLog - j)`. -/
theorem domainPoint_mod (nLog j k : ℕ) :
    Fri.domainPoint (F := Goldilocks) nLog j (k % 2 ^ (nLog - j)) =
      Fri.domainPoint (F := Goldilocks) nLog j k := by
  simp only [Fri.domainPoint, Domain.reverseBitsLen_mod]

theorem friIdx_mod (idx nLog c0 a s : ℕ) :
    ((idx % 2 ^ nLog) >>> (c0 + a) * 2 ^ a + s) % 2 ^ (nLog - c0) =
      ((idx >>> (c0 + a)) * 2 ^ a + s) % 2 ^ (nLog - c0) := by
  rw [shiftRight_mod_two_pow]
  by_cases h : a ≤ nLog - c0
  · have hm : nLog - c0 = (nLog - (c0 + a)) + a := by omega
    rw [hm, mul_two_pow_add_mod]
  · have hd : 2 ^ (nLog - c0) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hd _),
      Nat.add_mod (_ * 2 ^ a), Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hd _)]

/-- The cumulative log arity before round `i + 1`. -/
theorem cumLogArity_succ_getD {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    cumLogArity l (i + 1) = cumLogArity l i + l.getD i 1 := by
  rw [cumLogArity_succ l hi, List.getD_eq_getElem _ _ hi]

/-- **The point of a queried row reads the query index modulo the first domain.** -/
theorem friPt_mod (pub : SinglePublic) {i : ℕ} (hi : i < (pubSchedule pub).length)
    (idx s : ℕ) :
    friPt pub i (friRow pub i (idx % 2 ^ pubLogMaxHeight pub) *
        2 ^ (pubSchedule pub).getD i 1 + s) =
      friPt pub i (friRow pub i idx * 2 ^ (pubSchedule pub).getD i 1 + s) := by
  unfold friPt friRow
  rw [cumLogArity_succ_getD hi, ← domainPoint_mod _ _ (_ * _ + s), friIdx_mod,
    domainPoint_mod]

/-- **The points of the rows the run's padded queries read are queried points of the record.** -/
theorem mem_recQ_toRec (pub : SinglePublic) (cls : ByteZk.Claims) (c : RunChal) {i : ℕ}
    (hi : i < (pubSchedule pub).length) (t : Fin q) {s : ℕ}
    (hs : s < 2 ^ (pubSchedule pub).getD i 1) :
    algebraMap GoldilocksField Fp3Model
        (friPt pub i (friRow pub i (c.indices.getD t.val 0) * 2 ^ (pubSchedule pub).getD i 1 +
          s)) ∈ recQ pub (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c) i :=
  ⟨t, s, hs, by rw [← friPt_mod pub hi]; rfl⟩

theorem getD_betasBefore (a : Array Ext) {i j : ℕ} (hj : j < i) :
    (betasBefore a i).getD j 0 = a.getD j 0 := by
  simp only [betasBefore, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_take, hj, ↓reduceIte, Array.getElem?_toList]

end Mod

end Cryptix.CertiFRI.Zk.WholeProof
