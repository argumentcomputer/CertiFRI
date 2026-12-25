import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamGoodPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamRoundsLe
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainPer
import Cryptix.CertiFRI.P3.ZkStreamChecks

/-!
# The point sets of the roll-ins of a record

The good-record condition at the truncated rounds reads point sets `Pq x i`, one per roll-in
round `i`, through the conditions `qp`, `pq1`, `pqBase`, `pt` of `FriShapeOk`. The point set
`pqK pub x i` holds, for every query `t` of the record, the point of the codeword of round `i`
at the index `idx_t >> e_i`, where `e_i = a_0 + ⋯ + a_{i-1}` is the log arity folded before
round `i`:

  `pqK pub x i = {s ^ (2 ^ e_i) · ω_{lg - e_i} ^ rev (idx_t >> e_i)}`

with `s` the coset shift and `ω_{lg - e} = g_lg ^ (2 ^ e)` (`friPt`). Then

* `qp`: a queried point `y` of round `j` is `friPt j m` with
  `m >> (e_{j+1} - e_j) = idx >> e_{j+1}`,
  and `y ^ (2 ^ (e_i - e_j)) = friPt i (m >> (e_i - e_j))` (`friPt_pow`): squaring the domain
  point `ω ^ rev m` reads the reversal of `m` modulo the smaller domain, which is the reversal
  of `m >> d` (`reverseBitsLen_add_mod`); the segment product of the rounds `j, …, i - 1` is
  `2 ^ (e_i - e_j)` (`mrSeg_recRs2`);
* `pq1`, `pqBase`: at most `q` points, all in the base field;
* `pt`: the rescaling `s ^ (1 - 2 ^ e_{k+1})` sends the point of round `k + 1` to the decoded
  point `s · ω ^ rev (idx >> e_{k+1})` of level `e_{k+1}`, which is layer `k + 1`'s level when the
  layers sit at the rounds.

`floor_of_streamKeyB`, `nW_of_streamKeyB` read the floor and the roll-in degrees off the runnable
check `streamKeyB`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

/-! ## Squaring the points of a round -/

section Pow

/-- Reversing `b + d` bits of `x`, modulo `2 ^ b`, reverses `b` bits of `x >> d`. -/
theorem reverseBitsLen_add_mod (b : ℕ) :
    ∀ d x : ℕ, reverseBitsLen x (b + d) % 2 ^ b = reverseBitsLen (x >>> d) b % 2 ^ b
  | 0, x => by simp
  | d + 1, x => by
    rw [← add_assoc, Domain.reverseBitsLen_succ, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (Nat.le_add_right b d)) _),
      zero_add, Nat.mod_mod, reverseBitsLen_add_mod b d (x / 2)]
    congr 2
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      pow_succ']

theorem toZMod_domainPoint (m j k : ℕ) :
    Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) m j k) =
      (Goldilocks.toZMod (Goldilocks.twoAdicGenerator m) ^ 2 ^ j) ^ reverseBitsLen k (m - j) :=
  (Exec.toModel_fieldPow goldilocks_refines _ _).trans
    (congrArg (· ^ _) (Exec.toModel_fieldPow goldilocks_refines _ _))

/-- **Squaring a shifted domain point** `d` times moves it `d` levels down, at the index
shifted right by `d`. -/
theorem shiftPt_pow {lg ej ei : ℕ} (hlg : lg ≤ 32) (h : ej ≤ ei) (m : ℕ) :
    (Goldilocks.toZMod TwoAdicOps.cosetShift ^ 2 ^ ej *
        Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) lg ej m)) ^ 2 ^ (ei - ej) =
      Goldilocks.toZMod TwoAdicOps.cosetShift ^ 2 ^ ei *
        Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) lg ei (m >>> (ei - ej))) := by
  have hg := goldilocks_twoAdicGenerator_isPrimitiveRoot lg hlg
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h, toZMod_domainPoint,
    toZMod_domainPoint, ← pow_mul, ← pow_mul, ← pow_mul,
    show 2 ^ ej * (reverseBitsLen m (lg - ej) * 2 ^ (ei - ej)) =
      2 ^ ei * reverseBitsLen m (lg - ej) by
        rw [mul_comm (reverseBitsLen _ _), ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]]
  congr 1
  have hr : reverseBitsLen m (lg - ej) ≡ reverseBitsLen (m >>> (ei - ej)) (lg - ei)
      [MOD 2 ^ (lg - ei)] := by
    by_cases hle : ei ≤ lg
    · have he : lg - ej = (lg - ei) + (ei - ej) := by omega
      rw [he]
      exact reverseBitsLen_add_mod _ _ _
    · rw [show lg - ei = 0 by omega, pow_zero]
      exact Nat.modEq_one
  have h1 := Nat.ModEq.mul_left' (2 ^ ei) hr
  rw [← pow_add] at h1
  have hmod : 2 ^ ei * reverseBitsLen m (lg - ej) % 2 ^ lg =
      2 ^ ei * reverseBitsLen (m >>> (ei - ej)) (lg - ei) % 2 ^ lg :=
    Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega)) h1
  rw [← pow_mod_orderOf, ← hg.eq_orderOf, hmod, hg.eq_orderOf, pow_mod_orderOf]

theorem cumLogArity_mono (l : List ℕ) {j i : ℕ} (h : j ≤ i) :
    cumLogArity l j ≤ cumLogArity l i := by
  unfold cumLogArity
  have := List.sum_take_add_sum_drop (l.take i) j
  rw [List.take_take, min_eq_left h] at this
  omega

/-- **The point of round `j` to the segment product is the point of round `i`.** -/
theorem friPt_pow (pub : ByteZk.SinglePublic) (hlg : pubLogMaxHeight pub ≤ 32) {j i : ℕ}
    (h : j ≤ i) (m : ℕ) :
    friPt pub j m ^ 2 ^ (cumLogArity (pubSchedule pub) i - cumLogArity (pubSchedule pub) j) =
      friPt pub i
        (m >>> (cumLogArity (pubSchedule pub) i - cumLogArity (pubSchedule pub) j)) :=
  shiftPt_pow hlg (cumLogArity_mono _ h) m

variable {kOpen mw mo nR q lg : ℕ}

/-- **The segment product of the rounds `j, …, i - 1` is `2 ^ (e_i - e_j)`.** -/
theorem mrSeg_recRs2 (pub : ByteZk.SinglePublic) (x : Rec kOpen mw mo nR q lg) {j : ℕ} :
    ∀ i, j ≤ i → i ≤ (pubSchedule pub).length →
      mrSeg (recRs2 pub x) j i =
        2 ^ (cumLogArity (pubSchedule pub) i - cumLogArity (pubSchedule pub) j) := by
  intro i hji
  induction i, hji using Nat.le_induction with
  | base => intro _; simp [mrSeg]
  | succ i hji ih =>
    intro hi
    have hA : mrArity (recRs2 pub x) i = 2 ^ (pubSchedule pub).getD i 1 := by
      unfold mrArity
      simp only [recRs2_getD, (by omega : i < (pubSchedule pub).length), ↓reduceIte]
    unfold mrSeg at ih ⊢
    rw [Finset.prod_Ico_succ_top hji, ih (by omega), hA, ← pow_add,
      cumLogArity_succ_getD (by omega : i < (pubSchedule pub).length)]
    have := cumLogArity_mono (pubSchedule pub) hji
    congr 1
    omega

end Pow

/-! ## The point sets -/

section Pq

variable {kOpen mw mo nR q : ℕ}

/-- **The point sets of the roll-ins**: for every query, the point of the codeword of round `i`
at the query index shifted right by the log arity folded before round `i`. -/
noncomputable def pqK (pub : ByteZk.SinglePublic) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
    (i : ℕ) : Finset Fp3Model :=
  Finset.univ.image fun t : Fin q => algebraMap GoldilocksField Fp3Model
    (friPt pub i ((x.idx t).val >>> cumLogArity (pubSchedule pub) i))

theorem card_pqK_le (pub : ByteZk.SinglePublic)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) (i : ℕ) : (pqK pub x i).card ≤ q :=
  Finset.card_image_le.trans (by simp)

theorem pqK_base (pub : ByteZk.SinglePublic) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
    (i : ℕ) : ∀ y ∈ pqK pub x i, y ∈ (algebraMap GoldilocksField Fp3Model).range := by
  intro y hy
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨_, rfl⟩

/-- **A queried point of round `j` to the segment product lies in the point set of round `i`**,
for `j < i ≤ |schedule|`. -/
theorem pqK_qp (pub : ByteZk.SinglePublic) (hlg : pubLogMaxHeight pub ≤ 32)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) {j i : ℕ} (hji : j < i)
    (hi : i ≤ (pubSchedule pub).length) :
    ∀ y ∈ recQ pub x j, y ^ mrSeg (recRs2 pub x) j i ∈ pqK pub x i := by
  rintro _ ⟨t, s, hs, rfl⟩
  have hj1 : cumLogArity (pubSchedule pub) (j + 1) =
      cumLogArity (pubSchedule pub) j + (pubSchedule pub).getD j 1 :=
    cumLogArity_succ_getD (by omega)
  have hmono := cumLogArity_mono (pubSchedule pub) (show j + 1 ≤ i by omega)
  rw [mrSeg_recRs2 pub x i hji.le hi, ← map_pow, friPt_pow pub hlg hji.le]
  refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
  have hd : cumLogArity (pubSchedule pub) i - cumLogArity (pubSchedule pub) j =
      (pubSchedule pub).getD j 1 +
        (cumLogArity (pubSchedule pub) i - cumLogArity (pubSchedule pub) (j + 1)) := by
    omega
  have hm : (friRow pub j (x.idx t).val * 2 ^ (pubSchedule pub).getD j 1 + s) >>>
      (pubSchedule pub).getD j 1 = (x.idx t).val >>> cumLogArity (pubSchedule pub) (j + 1) := by
    rw [Nat.shiftRight_eq_div_pow, add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hs, zero_add]
    rfl
  rw [hd, Nat.shiftRight_add, hm, ← Nat.shiftRight_add, Nat.add_sub_cancel' hmono]

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-- **The rescaled point of round `k + 1` is a decoded point of layer `k + 1`**, when layer
`k + 1` sits on the level `e_{k+1}`. -/
theorem pqK_pt (pub : ByteZk.SinglePublic) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZkPer.Layout n w S P R) (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub))
    (k : Fin R) (hlv : L.lvl k.succ = cumLogArity (pubSchedule pub) (k.val + 1)) :
    ∀ y ∈ pqK pub x (k.val + 1),
      recSc pub R k * y ∈ rollPts (decOf (WR := WR) C₀ numAt L x) k := by
  intro y hy
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
  have hp : DecodeZk.ldePoint (pubLogMaxHeight pub) (L.lvl k.succ) (x.idx t).val ∈
      x.levelPts (L.lvl k.succ) :=
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨t, rfl⟩)
  refine ⟨(x.levelPts (L.lvl k.succ)).equivFin ⟨_, hp⟩, ?_⟩
  have hx : ((x.levelPts (L.lvl k.succ)).equivFin.symm
      ((x.levelPts (L.lvl k.succ)).equivFin ⟨_, hp⟩)).1 =
      DecodeZk.ldePoint (pubLogMaxHeight pub) (L.lvl k.succ) (x.idx t).val := by
    rw [Equiv.symm_apply_apply]
  refine (congrArg (algebraMap GoldilocksField Fp3Model) hx).trans ?_
  rw [hlv]
  unfold friPt DecodeZk.ldePoint
  rw [Goldilocks.toZMod_mul, map_mul, map_mul, ← mul_assoc, map_pow]
  congr 1
  have := recSc_mul_recT pub k
  unfold recT at this
  rw [map_pow] at this
  exact this.symm

end Pq

/-! ## The runnable conditions -/

section Checks

open Cryptix.CertiFRI.P3.ZkConcreteChecks

variable (pub : ByteZk.SinglePublic)

theorem streamKeyB_parts (h : streamKeyB pub.sys pub.active pub.logDegrees = true) :
    2 ≤ pub.sys.fri.numQueries ∧ floorB pub.sys pub.active pub.logDegrees = true ∧
      rollDegB pub.sys pub.active pub.logDegrees = true := by
  simp only [streamKeyB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **The floor at every layer**, from `floorB`. -/
theorem floor_of_floorB (h : floorB pub.sys pub.active pub.logDegrees = true)
    (hh : Fin ((pubLayers pub).length - 1 + 1)) :
    pub.sys.fri.numQueries * 2 ^ max ((pubSchedule pub).getD 0 1) 1 + 2 * 3 ≤
      2 ^ (keyShape pub).logN hh :=
  of_decide_eq_true (List.all_eq_true.mp h hh.val (List.mem_range.mpr hh.isLt))

/-- **The degree of every roll-in at the first layer**, from `rollDegB`. -/
theorem nW_of_rollDegB (h : rollDegB pub.sys pub.active pub.logDegrees = true)
    (k : Fin ((pubLayers pub).length - 1)) :
    (2 * 2 ^ (keyShape pub).logN k.succ - 1 - 1) *
        2 ^ cumLogArity (pubSchedule pub) (k.val + 1) <
      2 * 2 ^ (keyShape pub).logN 0 - 1 :=
  of_decide_eq_true (List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt))

end Checks

end Cryptix.CertiFRI.Zk.WholeProofPer
