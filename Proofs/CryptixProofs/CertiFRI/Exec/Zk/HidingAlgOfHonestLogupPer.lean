import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestLogup
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestPer

/-!
# The honest lookup trace of a batch gives `RowOk`, per-circuit widths and slices

`HidingAlgOfHonestLogup.lean` for the model `HCircuitPer`: circuit `c` has `w c` columns laid
out by `D.cl c` (`NumDataPer`) and splits its quotient into `S c` slices. The lemmas on the rows
of one circuit and on the trace-domain interpolant read no batch and are shared.

* `pBuf`, `cTotal`, `hSum`: the node values of a plain row and the honest running sums.
* `LogupHonestWit`, `honestRowsWit_of_logup`, `wholeRel_of_logup`: the honest witness from a
  witness with the honest lookup trace.
* `logupWit`, `honestRowsWit_logupWit`, `wholeRel_of_logupWit`: the constructed witness of main
  columns `t0` is honest.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}

/-! ## The honest running sums -/

section Sums

/-- The values of the nodes on row `r` of circuit `c` with the columns `t`, without public values:
the row of `lookupArgs`. -/
noncomputable def pBuf (D : NumDataPer n w) (t : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (c : Fin n) (r : ℕ) : Array Fp3Model :=
  sweep ιK (D.circ c).graph.nodes
    (rowAt (P := P) (D.circ c) (D.k c) (D.cl c) (D.fixed c) #[] (twoAdicGen (D.k c) ^ r)
      (fun i => (t c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (t c i).eval (twoAdicGen (D.k c) ^ (r + 1))))

/-- The lookup sum of all the rows of circuit `c`. -/
noncomputable def cTotal (D : NumDataPer n w) (t : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (β γ : Fp3Model) (c : Fin n) : Fp3Model :=
  ∑ r ∈ Finset.range (2 ^ D.k c), rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups

/-- The honest running sum entering group `grp` on row `r` of circuit `c`, from the entering sum
`In`: shifted by the total of the circuit on the rows after the first when there is more than one
circuit. -/
noncomputable def hSum (D : NumDataPer n w) (t : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (β γ In : Fp3Model) (c : Fin n) (r grp : ℕ) : Fp3Model :=
  In + ∑ r' ∈ Finset.range r, rowStep β γ (pBuf (P := P) D t c r') (D.circ c).graph.lookups
    + ∑ grp' ∈ Finset.range grp, groupStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups
        (D.circ c).lookupGroupSize grp'
    - if 1 < n ∧ 0 < r then cTotal (P := P) D t β γ c else 0

variable (D : NumDataPer n w) (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (β γ In : Fp3Model)
  (c : Fin n)

theorem hSum_succ (r grp : ℕ) :
    hSum (P := P) D t β γ In c r (grp + 1) = hSum (P := P) D t β γ In c r grp +
      groupStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups
        (D.circ c).lookupGroupSize grp := by
  unfold hSum
  rw [Finset.sum_range_succ]
  ring

/-- After all the groups the running sum has grown by the step of the row. -/
theorem hSum_groups (r : ℕ) :
    hSum (P := P) D t β γ In c r
        (lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize) =
      hSum (P := P) D t β γ In c r 0 +
        rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups := by
  unfold hSum
  rw [sum_groupStep, Finset.range_zero, Finset.sum_empty]
  ring

/-- **The wrap**: the running sum entering row `r + 1 mod N`, plus the total on `bumpRow`, is the
sum leaving row `r`. -/
theorem hSum_wrap {r : ℕ} (hr : r < 2 ^ D.k c) :
    hSum (P := P) D t β γ In c ((r + 1) % 2 ^ D.k c) 0 +
        (if r = bumpRow n (2 ^ D.k c) then cTotal (P := P) D t β γ c else 0) =
      hSum (P := P) D t β γ In c r 0 +
        rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups := by
  unfold hSum cTotal bumpRow
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  by_cases hn : 1 < n
  · simp only [hn, true_and, ite_true]
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rcases Nat.lt_or_ge 1 (2 ^ D.k c) with hN | hN
      · rw [Nat.zero_add, Nat.mod_eq_of_lt hN, Finset.sum_range_one]
        simp
      · have hN1 : 2 ^ D.k c = 1 := by omega
        rw [hN1, Nat.zero_add, Nat.mod_self, Finset.sum_range_one]
        simp
    · rcases Nat.lt_or_ge (r + 1) (2 ^ D.k c) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, ite_eq_right (by omega : r ≠ 0),
          ite_eq_left (by omega : 0 < r + 1), ite_eq_left h0, Finset.sum_range_succ]
        ring
      · have hN : 2 ^ D.k c = r + 1 := by omega
        rw [hN, Nat.mod_self, ite_eq_right (by omega : r ≠ 0), ite_eq_left h0,
          Finset.sum_range_succ]
        simp
        ring
  · simp only [hn, false_and, ite_false, sub_zero]
    rcases Nat.lt_or_ge (r + 1) (2 ^ D.k c) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, ite_eq_right (by omega), Finset.sum_range_succ]
      ring
    · have hN : 2 ^ D.k c = r + 1 := by omega
      rw [hN, Nat.mod_self, Nat.add_sub_cancel, ite_eq_left rfl, Finset.sum_range_succ]
      simp
      ring

end Sums

/-! ## One row -/

section Row

/-- **One row satisfies `RowOk`**, for every value `A` of the published sums, when the lookup
trace of the witness `wt` holds the coordinates of the honest running sums `hSum` (with the
values of the nodes read off the columns `t0`, which have the main columns of `wt`), the
published sum of the circuit is its entering sum plus its total, no message of a row vanishes and
the zeros vanish on the plain rows. -/
theorem rowOk_of_logup (D : NumDataPer n w) (c : Fin n) (hk : D.k c ≤ 32)
    (hplain : (D.circ c).PlainOk)
    (hfix : ∀ j m, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) ∈ baseK)
    (hwid : lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (wt : Wit n w P)
    (hmain : ∀ i ∈ (D.cl c).main, wt.1 c i = t0 c i) (β γ acc0 : Fp3Model)
    (hne : ∀ r < 2 ^ D.k c, ∀ l ∈ (D.circ c).graph.lookups,
      messageVal β γ (pBuf (P := P) D t0 c r) l ≠ 0)
    (hzero : ∀ r < 2 ^ D.k c, ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hs2 : ∀ r < 2 ^ D.k c,
      ∀ grp < lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize,
      ∀ (kk : Fin 3) (i : Fin (w c)), (D.cl c).stage2[grp * 3 + kk.val]? = some i →
        (wt.1 c i).eval (twoAdicGen (D.k c) ^ r) =
          fp3CoordEquiv (hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r grp) kk)
    (hA : accAt wt.2 c = inAcc acc0 wt.2 c + cTotal (P := P) D t0 β γ c)
    {r : ℕ} (hr : r < 2 ^ D.k c) (A : Fin P → Fp3Model) :
    RowOk (D.circ c) (D.k c) c.val n (D.cl c) (D.fixed c) β γ acc0 A wt.2
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1))) r := by
  unfold RowOk
  set G := lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize with hG
  set v := rowAt (D.circ c) (D.k c) (D.cl c) (D.fixed c) (numPublics β γ acc0 A c.val)
    (twoAdicGen (D.k c) ^ r) (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ r))
    (fun i => (wt.1 c i).eval (twoAdicGen (D.k c) ^ (r + 1))) with hv
  have hagree : RowAgree v (rowAt (P := P) (D.circ c) (D.k c) (D.cl c) (D.fixed c) #[]
      (twoAdicGen (D.k c) ^ r) (fun i => (t0 c i).eval (twoAdicGen (D.k c) ^ r))
      (fun i => (t0 c i).eval (twoAdicGen (D.k c) ^ (r + 1)))) :=
    rowAgree_rowAt _ _ _ _ _ _ _ fun i hi => by rw [hmain i hi]; exact ⟨rfl, rfl⟩
  obtain ⟨k₀, hnodes, hz, hlk⟩ := hplain
  have hb : ∀ i < k₀, (sweep ιK (D.circ c).graph.nodes v).getD i 0 =
      (pBuf (P := P) D t0 c r).getD i 0 :=
    fun i hi => getD_sweep_congr_of_plain ιK _ k₀ hnodes hagree hi
  refine ⟨fun z hz' => by rw [hb z (hz z hz')]; exact hzero r hr z hz', fun i => ?_⟩
  have hrow : RowB v := rowB_rowAt _ _ _ _ _ _ _ _ _ _ _ _ hfix
  have hvals : ∀ l ∈ (D.circ c).graph.lookups,
      (sweep ιK (D.circ c).graph.nodes v).getD l.multiplicity 0 =
        (pBuf (P := P) D t0 c r).getD l.multiplicity 0 ∧
      messageVal β γ (sweep ιK (D.circ c).graph.nodes v) l =
        messageVal β γ (pBuf (P := P) D t0 c r) l := by
    intro l hl
    refine ⟨hb _ (hlk l hl).1, ?_⟩
    unfold messageVal
    refine congrArg (β + ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have hmem : l.args.getD i 0 ∈ l.args := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
      exact Array.getElem_mem hi'
    rw [hb _ ((hlk l hl).2 _ hmem)]
  -- The slots of a row hold the coordinates of the honest running sums.
  have hslot : ∀ grp < G, ∀ kk < 3, ∃ i, (D.cl c).stage2[grp * 3 + kk]? = some i := by
    intro grp hgrp kk hkk
    have hlt : grp * 3 + kk < (D.cl c).stage2.length := by omega
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  have hs2v : ∀ grp < G, ∑ k ∈ Finset.range 3, v.stage2.getD (grp * 3 + k) 0 * Fp3Model.basis k =
      hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r grp := by
    intro grp hgrp
    refine sum_coord3 _ _ fun kk hk => ?_
    obtain ⟨i, hi⟩ := hslot grp hgrp kk hk
    rw [hv, getD_rowAt_stage2 _ _ _ _ _ _ _ _ hi]
    exact congrArg _ (hs2 r hr grp hgrp ⟨kk, hk⟩ i hi)
  have hG0 : 0 < G := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)
  have hnext : ∑ k ∈ Finset.range 3, v.stage2Next.getD k 0 * Fp3Model.basis k =
      hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c ((r + 1) % 2 ^ D.k c) 0 := by
    refine sum_coord3 _ _ fun kk hkk => ?_
    obtain ⟨i, hi⟩ := hslot 0 hG0 kk hkk
    rw [Nat.zero_mul, Nat.zero_add] at hi
    rw [hv, getD_rowAt_stage2Next _ _ _ _ _ _ _ _ hi]
    refine congrArg _ ?_
    rw [← hs2 _ (Nat.mod_lt _ (Nat.two_pow_pos _)) 0 hG0 ⟨kk, hkk⟩ i
      (by rw [Nat.zero_mul, Nat.zero_add]; exact hi), ← twoAdicGen_pow_mod hk]
  have hbd : ∀ (q : Prop) [Decidable q], ∑ k ∈ Finset.range 3,
      (if q then bdry acc0 wt.2 c.val k else 0) * Fp3Model.basis k =
        if q then cTotal (P := P) D t0 β γ c else 0 := by
    intro q _
    split_ifs
    · unfold bdry
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [sum_coord3 _ (accAt wt.2 c) fun kk hk => coordsK_getD _ ⟨kk, hk⟩,
        sum_coord3 _ (inAcc acc0 wt.2 c) fun kk hk => coordsK_getD _ ⟨kk, hk⟩, hA]
      ring
    · simp
  have hwrap : ∑ k ∈ Finset.range 3,
      (honestWrap v n (2 ^ D.k c) r acc0 wt.2 c.val).getD k 0 * Fp3Model.basis k =
        hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r G := by
    have hsplit : ∀ k ∈ Finset.range 3,
        (honestWrap v n (2 ^ D.k c) r acc0 wt.2 c.val).getD k 0 * Fp3Model.basis k =
          (v.stage2Next.getD k 0 +
            if r = bumpRow n (2 ^ D.k c) then bdry acc0 wt.2 c.val k else 0) *
            Fp3Model.basis k := fun k hk => by
      rw [honestWrap, getD_ofFnK _ (Finset.mem_range.mp hk)]
    rw [Finset.sum_congr rfl hsplit]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hnext, hbd, hSum_wrap D t0 β γ _ c hr, hSum_groups]
  have hmem : ∀ i, (logupValues 3 tableK (D.circ c).graph.lookups
      (sweep ιK (D.circ c).graph.nodes v) v.stage2
      (honestWrap v n (2 ^ D.k c) r acc0 wt.2 c.val) v.publics #[] 0
      (D.circ c).lookupGroupSize).getD i 0 ∈ baseK := fun i =>
    logupValues_mem _ arrB_tableK (arrB_of_getD (sweep_mem _ hrow)) hrow.s2
      (arrB_ofFn fun j => add_mem (hrow.s2N.getD_mem _) (by
        split_ifs
        · rw [bdry, coordsK_getD, coordsK_getD]
          exact sub_mem (algebraMap_mem_baseK _) (algebraMap_mem_baseK _)
        · exact zero_mem _))
      hrow.pubs arrB_empty (zero_mem _) _ i
  exact logupValues_eq_zero_of_sums _ _ _ (pBuf (P := P) D t0 c r) _ _ _ β γ
    (hSum (P := P) D t0 β γ (inAcc acc0 wt.2 c) c r)
    (asm_publics_beta _ _ _ _ _ _ _ _ _ _ _ _) (asm_publics_gamma _ _ _ _ _ _ _ _ _ _ _ _)
    hvals (hne r hr) hs2v hwrap (fun grp _ => hSum_succ D t0 β γ _ c r grp) hmem i

end Row

/-! ## The honest witness -/

section Wit

/-- A message of a row outside the bad set does not vanish. -/
theorem messageVal_ne_zero_of_not_bad (D : NumDataPer n w)
    (t : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    {β γ : Fp3Model} (hgood : ¬ LookupBad (lookupArgs (P := P) D t) β γ) (c : Fin n) {r : ℕ}
    (hr : r < 2 ^ D.k c) {l : Lookup} (hl : l ∈ (D.circ c).graph.lookups) :
    messageVal β γ (pBuf (P := P) D t c r) l ≠ 0 := by
  intro h0
  refine hgood ⟨l.args.toList.map fun a => (pBuf (P := P) D t c r).getD a 0, ?_, ?_⟩
  · simp only [lookupArgs, List.mem_flatMap, List.mem_map]
    exact ⟨c, List.mem_finRange c, r, List.mem_range.mpr hr, l, Array.mem_toList_iff.mpr hl, rfl⟩
  · refine Eq.trans ?_ h0
    rw [messageVal, List.length_map, Array.length_toList]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getD_eq_getD_getElem? (xs := l.args),
      Array.getElem?_eq_getElem (Finset.mem_range.mp hi)]
    rfl

/-- **The honest lookup trace of a witness**: at every pair `(β, γ)` outside the bad set, the
lookup trace of every circuit holds on the rows the coordinates of the honest running sums
(`hSum`, with the node values of the columns at `(0, 0)` and the sum `inAcc` entering the
circuit, the first entering with `acc β γ`), and the published sum of every circuit is its
entering sum plus its total. The last circuit has no published sum (`accAt` is zero there), so
the sums of all the circuits balance against `acc β γ`. -/
def LogupHonestWit (D : NumDataPer n w) (acc : Fp3Model → Fp3Model → Fp3Model)
    (wt : WitBG n w P) : Prop :=
  ∀ b g, ¬ LookupBad (lookupArgs (P := P) D (wt 0 0).1) b g →
    (∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c →
      ∀ grp < lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize,
      ∀ (kk : Fin 3) (i : Fin (w c)), (D.cl c).stage2[grp * 3 + kk.val]? = some i →
        ((wt b g).1 c i).eval (twoAdicGen (D.k c) ^ r) =
          fp3CoordEquiv (hSum (P := P) D (wt 0 0).1 b g (inAcc (acc b g) (wt b g).2 c) c r grp)
            kk) ∧
    ∀ c : Fin n, accAt (wt b g).2 c =
      inAcc (acc b g) (wt b g).2 c + cTotal (P := P) D (wt 0 0).1 b g c

/-- **The honest witness, from the honest lookup trace**: a witness whose columns have degree
below the trace heights, whose main columns do not depend on `(β, γ)`, whose plain rows satisfy
the zeros of the graphs and whose lookup trace is honest is an honest witness, for circuits with
plain zeros and lookups, fixed columns with base values on the trace domain and room for one
extension element per lookup group. -/
theorem honestRowsWit_of_logup (D : NumDataPer n w) (acc : Fp3Model → Fp3Model → Fp3Model)
    (wt : WitBG n w P) (htdeg : ∀ b g c i, ((wt b g).1 c i).natDegree < 2 ^ D.k c)
    (hmain : MainFixed D.cl wt) (hk : ∀ c, D.k c ≤ 32) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D (wt 0 0).1 c r).getD z 0 = 0)
    (hlog : LogupHonestWit D acc wt) : HonestRowsWit D acc wt := by
  refine ⟨htdeg, hmain, fun b g hgood c r hr A => ?_⟩
  obtain ⟨hs2, hA⟩ := hlog b g hgood
  exact rowOk_of_logup D c (hk c) (hplain c)
    (fun j m => by obtain ⟨y, hy⟩ := hfix c j m; rw [hy]; exact algebraMap_mem_baseK y)
    (hwid c) (wt 0 0).1 (wt b g) (fun i hi => hmain b g c i hi) b g (acc b g)
    (fun _ hr' _ hl => messageVal_ne_zero_of_not_bad D _ hgood c hr' hl) (hzero c) (hs2 c)
    (hA c) hr A

/-- **`wholeRel` for a witness with the honest lookup trace**, with the concrete numerators and
record map and `εL = (∑ c, 2 ^ k c · #lookups c) / p ^ 3`. -/
theorem wholeRel_of_logup {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (D : NumDataPer n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hP : ∀ p : Fin P, p.val + 1 < n)
    (hS : ∀ c, 1 ≤ S c) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt) (wt : WitBG n w P)
    (hcl : claimsOf wt = s.1) (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ b g c i, ((wt b g).1 c i).natDegree < 2 ^ D.k c)
    (hmain : MainFixed D.cl wt) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D (wt 0 0).1 c r).getD z 0 = 0)
    (hlog : LogupHonestWit D (accBG s.1) wt)
    (hdeg : ∀ b g α, NumDegOkPer (sh.circuitPer (S := S)
      (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    wholeRel (sh.circuitPer (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk)
      ((∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3)
      s wt :=
  wholeRel_of_honest sh hok D hk hP hS Num₀ pk claimsOf s wt hcl hcov
    (honestRowsWit_of_logup D _ wt htdeg hmain
      (fun c => by rw [hk c]; exact (hok _).2) hplain hfix hwid hzero hlog) hdeg

end Wit

/-! ## The constructed witness -/

section Construct
variable (D : NumDataPer n w)

/-- Columns with the same main values give the same values of the plain nodes. -/
theorem pBuf_congr {c : Fin n} {k₀ : ℕ}
    (hnodes : ∀ i < k₀, ∀ node, (D.circ c).graph.nodes[i]? = some node → node.Plain)
    {t t' : (c : Fin n) → Fin (w c) → GoldilocksField[X]} (ht : ∀ i ∈ (D.cl c).main, t c i = t' c i)
    (r : ℕ) {j : ℕ} (hj : j < k₀) :
    (pBuf (P := P) D t c r).getD j 0 = (pBuf (P := P) D t' c r).getD j 0 :=
  getD_sweep_congr_of_plain ιK _ k₀ hnodes
    (rowAgree_rowAt _ _ _ _ _ _ _ fun i hi => by rw [ht i hi]; exact ⟨rfl, rfl⟩) hj

section Congr

variable {D} {c : Fin n} (hplain : (D.circ c).PlainOk)
  {t t' : (c : Fin n) → Fin (w c) → GoldilocksField[X]}
  (ht : ∀ i ∈ (D.cl c).main, t c i = t' c i)
include hplain ht

/-- The multiplicity and the message of a lookup only read the main columns. -/
theorem lookup_congr (r : ℕ) (β γ : Fp3Model) {l : Lookup} (hl : l ∈ (D.circ c).graph.lookups) :
    (pBuf (P := P) D t c r).getD l.multiplicity 0 = (pBuf (P := P) D t' c r).getD l.multiplicity 0
      ∧ messageVal β γ (pBuf (P := P) D t c r) l = messageVal β γ (pBuf (P := P) D t' c r) l := by
  obtain ⟨k₀, hnodes, -, hlk⟩ := hplain
  refine ⟨pBuf_congr D hnodes ht r (hlk l hl).1, ?_⟩
  unfold messageVal
  refine congrArg (β + ·) (Finset.sum_congr rfl fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hmem : l.args.getD i 0 ∈ l.args := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
    exact Array.getElem_mem hi'
  rw [pBuf_congr D hnodes ht r ((hlk l hl).2 _ hmem)]

theorem rowStep_congr (r : ℕ) (β γ : Fp3Model) :
    rowStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups =
      rowStep β γ (pBuf (P := P) D t' c r) (D.circ c).graph.lookups := by
  unfold rowStep
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ :=
    lookup_congr hplain ht r β γ (getD_mem_lookups (Finset.mem_range.mp hj))
  rw [h1, h2]

theorem groupStep_congr (r : ℕ) (β γ : Fp3Model) (gs grp : ℕ) :
    groupStep β γ (pBuf (P := P) D t c r) (D.circ c).graph.lookups gs grp =
      groupStep β γ (pBuf (P := P) D t' c r) (D.circ c).graph.lookups gs grp := by
  unfold groupStep
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : grp * max gs 1 + j < (D.circ c).graph.lookups.size := by
    have h := Finset.mem_range.mp hj
    generalize (grp + 1) * max gs 1 = _a at h
    generalize grp * max gs 1 = _b at h ⊢
    omega
  obtain ⟨h1, h2⟩ := lookup_congr hplain ht r β γ (getD_mem_lookups hlt)
  rw [h1, h2]

theorem cTotal_congr (β γ : Fp3Model) :
    cTotal (P := P) D t β γ c = cTotal (P := P) D t' β γ c := by
  unfold cTotal
  exact Finset.sum_congr rfl fun r _ => rowStep_congr hplain ht r β γ

theorem hSum_congr (β γ In : Fp3Model) (r grp : ℕ) :
    hSum (P := P) D t β γ In c r grp = hSum (P := P) D t' β γ In c r grp := by
  unfold hSum
  rw [cTotal_congr hplain ht, Finset.sum_congr rfl fun r' _ => rowStep_congr hplain ht r' β γ,
    Finset.sum_congr rfl fun g' _ => groupStep_congr hplain ht r β γ _ g']

end Congr


/-- The total of circuit `c`, zero past the circuits. -/
noncomputable def totAt (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (β γ : Fp3Model)
    (c : ℕ) :
    Fp3Model :=
  if h : c < n then cTotal (P := P) D t β γ ⟨c, h⟩ else 0

/-- **The honest published sums**: sum `p` is the entering sum `acc0` plus the totals of the
circuits `0, …, p`. -/
noncomputable def honestAccs (t : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (acc0 β γ : Fp3Model) :
    Fin P → Fp3Model :=
  fun p => acc0 + ∑ c ∈ Finset.range (p.val + 1), totAt (P := P) D t β γ c

/-- **The published sums chain the totals** when every circuit but the last publishes its sum
(`P + 1 = n`) and the sums of all the circuits balance against `acc0`. -/
theorem accAt_honestAccs (t : (c : Fin n) → Fin (w c) → GoldilocksField[X]) (acc0 β γ : Fp3Model)
    (hPn : P + 1 = n) (hbal : acc0 + ∑ c ∈ Finset.range n, totAt (P := P) D t β γ c = 0)
    (c : Fin n) :
    accAt (honestAccs (P := P) D t acc0 β γ) c =
      inAcc acc0 (honestAccs (P := P) D t acc0 β γ) c + cTotal (P := P) D t β γ c := by
  have htot : cTotal (P := P) D t β γ c = totAt (P := P) D t β γ c.val := by
    rw [totAt, dite_eq_left c.isLt]
  have hacc : ∀ p (hp : p < P), accAt (honestAccs (P := P) D t acc0 β γ) p =
      acc0 + ∑ c ∈ Finset.range (p + 1), totAt (P := P) D t β γ c := fun p hp => by
    rw [accAt, dite_eq_left hp]
    rfl
  rw [htot]
  rcases Nat.lt_or_ge c.val P with hc | hc
  · rw [hacc _ hc, inAcc]
    split_ifs with h0
    · rw [h0, Nat.zero_add, Finset.sum_range_one]
    · rw [hacc _ (by omega), Nat.sub_add_cancel (by omega), Finset.sum_range_succ]
      ring
  · have hn : Finset.range n = Finset.range (c.val + 1) := congrArg Finset.range (by omega)
    rw [hn, Finset.sum_range_succ] at hbal
    rw [accAt, dite_eq_right (by omega), inAcc]
    split_ifs with h0
    · rw [h0] at hbal ⊢
      rw [Finset.range_zero, Finset.sum_empty, zero_add] at hbal
      exact hbal.symm
    · rw [hacc _ (by omega), Nat.sub_add_cancel (by omega), ← hbal]
      ring

/-- **The honest columns**: the main columns are `t0`; the column at slot `j` of the lookup trace
of circuit `c` interpolates coordinate `j mod 3` of the honest running sum entering group `j / 3`,
the first circuit entering with `acc0` and the others with the honest published sums. -/
noncomputable def logupCols (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (acc0 β γ : Fp3Model) :
    (c : Fin n) → Fin (w c) → GoldilocksField[X] := fun c i =>
  if i ∈ (D.cl c).main then t0 c i
  else domInterp (D.k c) fun r => fp3CoordEquiv
    (hSum (P := P) D t0 β γ (inAcc acc0 (honestAccs (P := P) D t0 acc0 β γ) c) c r
      ((D.cl c).stage2.idxOf i / 3)) ⟨(D.cl c).stage2.idxOf i % 3, Nat.mod_lt _ (by norm_num)⟩

/-- **The honest witness** of the main columns `t0`, at `(β, γ)`: the honest columns and the
honest published sums, the first circuit entering with `acc β γ`. -/
noncomputable def logupWit (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (acc : Fp3Model → Fp3Model → Fp3Model) : WitBG n w P :=
  fun b g => (logupCols (P := P) D t0 (acc b g) b g, honestAccs (P := P) D t0 (acc b g) b g)

theorem logupWit_main (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (acc : Fp3Model → Fp3Model → Fp3Model) (b g : Fp3Model) (c : Fin n) {i : Fin (w c)}
    (hi : i ∈ (D.cl c).main) : (logupWit (P := P) D t0 acc b g).1 c i = t0 c i :=
  ite_eq_left hi

/-- **The constructed witness is honest.** From main columns `t0` of degree below the trace
heights whose plain rows satisfy the zeros of the graphs, at circuits with plain zeros and
lookups, fixed columns with base values on the trace domain, a lookup trace of distinct columns
outside the main columns with room for one extension element per group, one published sum per
circuit but the last, and sums of all the circuits that balance against `acc β γ` wherever no
message vanishes. -/
theorem honestRowsWit_logupWit (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (acc : Fp3Model → Fp3Model → Fp3Model) (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c)
    (hk : ∀ c, D.k c ≤ 32) (hplain : ∀ c, (D.circ c).PlainOk)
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
      acc b g + ∑ c ∈ Finset.range n, totAt (P := P) D t0 b g c = 0) :
    HonestRowsWit D acc (logupWit (P := P) D t0 acc) := by
  have hm := logupWit_main (P := P) D t0 acc
  refine honestRowsWit_of_logup D acc _ (fun b g c i => ?_)
    (fun b g c i hi => by rw [hm b g c hi, hm 0 0 c hi]) hk hplain hfix hwid
    (fun c r hr z hz => ?_) fun b g hgood => ?_
  · show (logupCols (P := P) D t0 (acc b g) b g c i).natDegree < _
    unfold logupCols
    split_ifs
    · exact htdeg c i
    · exact natDegree_domInterp_lt (hk c) _
  · obtain ⟨k₀, hnodes, hzk, -⟩ := hplain c
    rw [pBuf_congr D hnodes (fun i hi => hm 0 0 c hi) r (hzk z hz)]
    exact hzero c r hr z hz
  · have hne : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0 := fun c r hr l hl => by
      rw [← (lookup_congr (hplain c) (fun i hi => hm 0 0 c hi) r b g hl).2]
      exact messageVal_ne_zero_of_not_bad D _ hgood c hr hl
    refine ⟨fun c r hr grp hgrp kk i hi => ?_, fun c => ?_⟩
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
      have hnm : i ∉ (D.cl c).main := hdisj c i (hget ▸ List.getElem_mem hlt)
      have hidx : (D.cl c).stage2.idxOf i = grp * 3 + kk.val := by
        rw [← hget]
        exact (hnodup c).idxOf_getElem _ hlt
      show (logupCols (P := P) D t0 (acc b g) b g c i).eval _ = _
      rw [logupCols, ite_eq_right hnm, eval_domInterp (hk c) _ hr,
        hSum_congr (hplain c) (fun i hi => hm 0 0 c hi)]
      have h1 : (grp * 3 + kk.val) / 3 = grp := by omega
      have h2 : ∀ h : (grp * 3 + kk.val) % 3 < 3, (⟨(grp * 3 + kk.val) % 3, h⟩ : Fin 3) = kk :=
        fun h => Fin.ext (by show (grp * 3 + kk.val) % 3 = kk.val; omega)
      simp only [hidx, h1, h2]
      rfl
    · show accAt (honestAccs (P := P) D t0 (acc b g) b g) c =
        inAcc (acc b g) (honestAccs (P := P) D t0 (acc b g) b g) c + _
      rw [cTotal_congr (hplain c) (fun i hi => hm 0 0 c hi)]
      exact accAt_honestAccs D t0 (acc b g) b g hPn (hbal b g hne) c

/-- **`wholeRel` for the constructed honest witness.** -/
theorem wholeRel_of_logupWit {kOpen mw mo nR : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hS : ∀ c, 1 ≤ S c) (Num₀ : NumFam n w P)
    (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt)
    (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X])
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
    (hdeg : ∀ b g α, NumDegOkPer (sh.circuitPer (S := S)
      (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    wholeRel (sh.circuitPer (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk)
      ((∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3)
      s (logupWit (P := P) D t0 (accBG s.1)) :=
  wholeRel_of_honest sh hok D hk (fun p => by have := p.isLt; omega) hS Num₀ pk claimsOf s _
    hcl hcov
    (honestRowsWit_logupWit D t0 _ htdeg (fun c => by rw [hk c]; exact (hok _).2) hplain hfix
      hwid hnodup hdisj hPn hzero hbal) hdeg

end Construct

end Cryptix.CertiFRI.Zk.WholeProofPer
