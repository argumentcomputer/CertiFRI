import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Core

/-!
# Pruned Binary Merkle DAG Soundness & `prunedMmcs` / `readAndVerifyPrunedOpeningWith` Bridge

Proves the complete end-to-end pure Merkle bridge for `WhirVerFsm`'s `sub_verify_merkle_dag`:
1. **`MdagTree` & `MdagTree.Valid H t lvl idx d`:** Non-indexed bottom-up binary Merkle DAG tree
   built by `OP_CH_MRK_MERGE_INT` and `OP_CH_MRK_MERGE_SIB0`/`SIB1` (left-child `bit = 0` and
   right-child `bit = 1`).
2. **Root-Down Parity, Range & Digest Soundness (`mdagTree_root_down`):**
   Starting from `(lvl = ll, idx = 0, d = root)`, every leaf in a valid `MdagTree` is forced
   to have canonical integer index `q < 2 ^ ll`, lies in `t.hasNode 0 0 q`, and satisfies
   `t.lookupDig H 0 q = leafD`.
3. **Constructive `PrunedAuthTree` → `prunedMmcs.verifyMultiBatch` (`prunedAuthTree_verifyMultiBatch`):**
   Given any `PrunedAuthTree H leafDom root ll` covering `queries : Array Nat`, constructs the
   exact missing-sibling array `extractMissingSiblings T.dig ll 0 (uniqueSortedIndices queries)`
   and proves `restorePaths` + `Merkle.verifyOpenings` accept.
4. **Constructive Back-Cursor Byte Builder (`prunedAuthTree_readAndVerify`):**
   Constructs the exact back-cursor suffix `encodePrunedOpeningBackBytes` accepted by
   `Cryptix.CertiWHIR.readAndVerifyPrunedOpeningWith` in transparent mode (`saltBytes = 0`).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Field Arithmetic for `inv2Base` Root-Down Parity Induction -/

theorem gl_two_mul_inv2Base : (Goldilocks.ofNat 2).mul inv2Base = Goldilocks.one := by
  decide

theorem gl_mul_inv2Base_eq_ofNat {idx : Goldilocks} {p : Nat}
    (h : idx.mul inv2Base = Goldilocks.ofNat p) :
    idx = Goldilocks.ofNat (2 * p) := by
  apply toZMod_injective
  have h2i := congrArg Goldilocks.toZMod gl_two_mul_inv2Base
  rw [gl_toZMod_mul, toZMod_ofNat, gl_toZMod_one] at h2i
  have hm := congrArg Goldilocks.toZMod h
  rw [gl_toZMod_mul, toZMod_ofNat] at hm
  rw [toZMod_ofNat]
  push_cast
  calc idx.toZMod = idx.toZMod * (((2 : Nat) : ZMod Goldilocks.order) * inv2Base.toZMod) := by
        rw [h2i, mul_one]
    _ = ((2 : Nat) : ZMod Goldilocks.order) * (idx.toZMod * inv2Base.toZMod) := by ring
    _ = ((2 : Nat) : ZMod Goldilocks.order) * (p : ZMod Goldilocks.order) := by rw [hm]
    _ = 2 * (p : ZMod Goldilocks.order) := by push_cast; ring

theorem gl_sub_one_mul_inv2Base_eq_ofNat {idx : Goldilocks} {p : Nat}
    (h : (idx.sub Goldilocks.one).mul inv2Base = Goldilocks.ofNat p) :
    idx = Goldilocks.ofNat (2 * p + 1) := by
  have hsub : idx.sub Goldilocks.one = Goldilocks.ofNat (2 * p) :=
    gl_mul_inv2Base_eq_ofNat h
  apply toZMod_injective
  have hm := congrArg Goldilocks.toZMod hsub
  rw [gl_toZMod_sub, gl_toZMod_one, toZMod_ofNat] at hm
  push_cast at hm
  rw [toZMod_ofNat]
  push_cast
  linear_combination hm

/-! ## 2. Non-Indexed Bottom-Up Merkle DAG Tree (`MdagTree`) & Root-Down Extraction -/

/-- Plain non-indexed bottom-up binary Merkle DAG tree constructed by `sub_verify_merkle_dag`:
every constructor corresponds 1-to-1 to a leaf or `mdag_k1`/`mdag_k2`/`mdag_k0` merge step. -/
inductive MdagTree : Type where
  | leaf (slot : Nat) (idx : Goldilocks) (d : Digest64)
  | sibR (lvl : Nat) (idx : Goldilocks) (dChild dSib : Digest64) (child : MdagTree)
  | sibL (lvl : Nat) (idx : Goldilocks) (dSib dChild : Digest64) (child : MdagTree)
  | both (lvl : Nat) (idxL : Goldilocks) (dL dR : Digest64) (left right : MdagTree)

/-- Validity predicate linking an `MdagTree` to its root `(lvl, idx, d)` under oracle `H`. -/
def MdagTree.Valid (H : WhirHashOracle) : MdagTree → Nat → Goldilocks → Digest64 → Prop
  | .leaf _ i dg, lvl, idx, d => lvl = 0 ∧ idx = i ∧ d = dg
  | .sibR l i dC dS c, lvl, idx, d =>
    lvl = l + 1 ∧ idx = i.mul inv2Base ∧ d = H.compressPair .whirNode dC dS ∧
    c.Valid H l i dC
  | .sibL l i dS dC c, lvl, idx, d =>
    lvl = l + 1 ∧ idx = (i.sub Goldilocks.one).mul inv2Base ∧ d = H.compressPair .whirNode dS dC ∧
    c.Valid H l i dC
  | .both l i dL dR left right, lvl, idx, d =>
    lvl = l + 1 ∧ idx = i.mul inv2Base ∧ d = H.compressPair .whirNode dL dR ∧
    left.Valid H l i dL ∧ right.Valid H l (i.add Goldilocks.one) dR

/-- List of leaf `(slot, idx, digest)` triples inside an `MdagTree`. -/
def MdagTree.leaves : MdagTree → List (Nat × Goldilocks × Digest64)
  | .leaf slot i dg   => [(slot, i, dg)]
  | .sibR _ _ _ _ c   => c.leaves
  | .sibL _ _ _ _ c   => c.leaves
  | .both _ _ _ _ l r => l.leaves ++ r.leaves

/-- Sibling-lookup oracle for a single-tree `MdagTree`: returns the exact digest of any active
node or direct sibling `(g, k)` inside `t`. -/
def MdagTree.lookupDig (H : WhirHashOracle) : MdagTree → (g k : Nat) → Digest64
  | .leaf _ _ dg, _, _ => dg
  | .sibR l _ dC dS c, g, k =>
    if g == l + 1 then H.compressPair .whirNode dC dS
    else if g == l then (if k % 2 == 0 then dC else dS)
    else c.lookupDig H g k
  | .sibL l _ dS dC c, g, k =>
    if g == l + 1 then H.compressPair .whirNode dS dC
    else if g == l then (if k % 2 == 0 then dS else dC)
    else c.lookupDig H g k
  | .both l _ dL dR left right, g, k =>
    if g == l + 1 then H.compressPair .whirNode dL dR
    else if (k / 2 ^ (l - g)) % 2 == 0 then left.lookupDig H g k
    else right.lookupDig H g k

/-- Authenticated active-node membership inside an `MdagTree` rooted at integer node `(lvl, p)`. -/
def MdagTree.hasNode : MdagTree → (p g k : Nat) → Prop
  | .leaf _ _ _, p, g, k => g = 0 ∧ k = p
  | .sibR l _ _ _ c, p, g, k => (g = l + 1 ∧ k = p) ∨ c.hasNode (2 * p) g k
  | .sibL l _ _ _ c, p, g, k => (g = l + 1 ∧ k = p) ∨ c.hasNode (2 * p + 1) g k
  | .both l _ _ _ left right, p, g, k =>
    (g = l + 1 ∧ k = p) ∨ left.hasNode (2 * p) g k ∨ right.hasNode (2 * p + 1) g k

theorem mdagTree_hasNode_bounds {H : WhirHashOracle} (t : MdagTree) :
    ∀ {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p g k : Nat},
      t.Valid H lvl idx d → t.hasNode p g k →
      g ≤ lvl ∧ p * 2 ^ (lvl - g) ≤ k ∧ k < (p + 1) * 2 ^ (lvl - g) := by
  induction t with
  | leaf slot i dg =>
    intro lvl idx d p g k hv h
    rcases hv with ⟨rfl, _, _⟩
    rcases h with ⟨rfl, rfl⟩
    simp
  | sibR l i dC dS c ih =>
    intro lvl idx d p g k hv h
    rcases hv with ⟨rfl, _, _, hvc⟩
    rcases h with ⟨rfl, rfl⟩ | hc
    · simp
    · obtain ⟨hg, hlo, hhi⟩ := ih hvc hc
      have hpow : 2 ^ (l + 1 - g) = 2 * 2 ^ (l - g) := by
        rw [show l + 1 - g = (l - g) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      refine ⟨by omega, ?_, ?_⟩
      · have heq : p * (2 * 2 ^ (l - g)) = 2 * p * 2 ^ (l - g) := by ring
        rw [hpow, heq]; exact hlo
      · rw [hpow]
        have hle : (2 * p + 1) * 2 ^ (l - g) ≤ (p + 1) * (2 * 2 ^ (l - g)) := by
          calc (2 * p + 1) * 2 ^ (l - g) ≤ (2 * (p + 1)) * 2 ^ (l - g) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (p + 1) * (2 * 2 ^ (l - g)) := by ring
        exact Nat.lt_of_lt_of_le hhi hle
  | sibL l i dS dC c ih =>
    intro lvl idx d p g k hv h
    rcases hv with ⟨rfl, _, _, hvc⟩
    rcases h with ⟨rfl, rfl⟩ | hc
    · simp
    · obtain ⟨hg, hlo, hhi⟩ := ih hvc hc
      have hpow : 2 ^ (l + 1 - g) = 2 * 2 ^ (l - g) := by
        rw [show l + 1 - g = (l - g) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hpow]
        have hle : p * (2 * 2 ^ (l - g)) ≤ (2 * p + 1) * 2 ^ (l - g) := by
          calc p * (2 * 2 ^ (l - g)) = (2 * p) * 2 ^ (l - g) := by ring
            _ ≤ (2 * p + 1) * 2 ^ (l - g) := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_trans hle hlo
      · rw [hpow]
        have heq : (2 * p + 1 + 1) * 2 ^ (l - g) = (p + 1) * (2 * 2 ^ (l - g)) := by ring
        rwa [← heq]
  | both l i dL dR left right ihL ihR =>
    intro lvl idx d p g k hv h
    rcases hv with ⟨rfl, _, _, hvL, hvR⟩
    rcases h with ⟨rfl, rfl⟩ | hL | hR
    · simp
    · obtain ⟨hg, hlo, hhi⟩ := ihL hvL hL
      have hpow : 2 ^ (l + 1 - g) = 2 * 2 ^ (l - g) := by
        rw [show l + 1 - g = (l - g) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      refine ⟨by omega, ?_, ?_⟩
      · have heq : p * (2 * 2 ^ (l - g)) = 2 * p * 2 ^ (l - g) := by ring
        rw [hpow, heq]; exact hlo
      · rw [hpow]
        have hle : (2 * p + 1) * 2 ^ (l - g) ≤ (p + 1) * (2 * 2 ^ (l - g)) := by
          calc (2 * p + 1) * 2 ^ (l - g) ≤ (2 * (p + 1)) * 2 ^ (l - g) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (p + 1) * (2 * 2 ^ (l - g)) := by ring
        exact Nat.lt_of_lt_of_le hhi hle
    · obtain ⟨hg, hlo, hhi⟩ := ihR hvR hR
      have hpow : 2 ^ (l + 1 - g) = 2 * 2 ^ (l - g) := by
        rw [show l + 1 - g = (l - g) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hpow]
        have hle : p * (2 * 2 ^ (l - g)) ≤ (2 * p + 1) * 2 ^ (l - g) := by
          calc p * (2 * 2 ^ (l - g)) = (2 * p) * 2 ^ (l - g) := by ring
            _ ≤ (2 * p + 1) * 2 ^ (l - g) := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_trans hle hlo
      · rw [hpow]
        have heq : (2 * p + 1 + 1) * 2 ^ (l - g) = (p + 1) * (2 * 2 ^ (l - g)) := by ring
        rwa [← heq]

theorem mdagTree_hasNode_div {H : WhirHashOracle} (t : MdagTree)
    {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p g k : Nat}
    (hv : t.Valid H lvl idx d) (h : t.hasNode p g k) :
    k / 2 ^ (lvl - g) = p := by
  obtain ⟨_, hlo, hhi⟩ := mdagTree_hasNode_bounds t hv h
  have hpos : 0 < 2 ^ (lvl - g) := Nat.two_pow_pos _
  have h1 : p ≤ k / 2 ^ (lvl - g) := (Nat.le_div_iff_mul_le hpos).mpr hlo
  have h2 : k / 2 ^ (lvl - g) < p + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
  omega

theorem mdagTree_hasNode_top {H : WhirHashOracle} (t : MdagTree)
    {lvl : Nat} {idx : Goldilocks} {d : Digest64} (hv : t.Valid H lvl idx d) (p : Nat) :
    t.hasNode p lvl p := by
  cases t with
  | leaf _ _ _ => rcases hv with ⟨rfl, _, _⟩; exact ⟨rfl, rfl⟩
  | sibR _ _ _ _ _ => rcases hv with ⟨rfl, _, _, _⟩; exact Or.inl ⟨rfl, rfl⟩
  | sibL _ _ _ _ _ => rcases hv with ⟨rfl, _, _, _⟩; exact Or.inl ⟨rfl, rfl⟩
  | both _ _ _ _ _ _ => rcases hv with ⟨rfl, _, _, _, _⟩; exact Or.inl ⟨rfl, rfl⟩

theorem mdagTree_lookupDig_root {H : WhirHashOracle} (t : MdagTree)
    {lvl : Nat} {idx : Goldilocks} {d : Digest64} (hv : t.Valid H lvl idx d) (k : Nat) :
    t.lookupDig H lvl k = d := by
  cases t with
  | leaf _ _ _ => rcases hv with ⟨rfl, _, rfl⟩; rfl
  | sibR _ _ _ _ _ => rcases hv with ⟨rfl, _, rfl, _⟩; simp [MdagTree.lookupDig]
  | sibL _ _ _ _ _ => rcases hv with ⟨rfl, _, rfl, _⟩; simp [MdagTree.lookupDig]
  | both _ _ _ _ _ _ => rcases hv with ⟨rfl, _, rfl, _, _⟩; simp [MdagTree.lookupDig]

theorem mdagTree_lookupDig_parent {H : WhirHashOracle} (t : MdagTree) :
    ∀ {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p g k : Nat},
      t.Valid H lvl idx d → g < lvl → t.hasNode p (g + 1) k →
      t.lookupDig H (g + 1) k =
        H.compressPair .whirNode (t.lookupDig H g (2 * k)) (t.lookupDig H g (2 * k + 1)) := by
  induction t with
  | leaf _ _ _ => intro _ _ _ _ _ _ hv hg; rcases hv with ⟨rfl, _, _⟩; omega
  | sibR l _ dC dS c ih =>
    intro lvl idx d p g k hv hg hmem
    rcases hv with ⟨rfl, _, rfl, hvc⟩
    rcases hmem with ⟨hgEq, hkEq⟩ | hc
    · have hgl : g = l := by omega
      subst hgl; subst hkEq
      have hne1 : (g == g + 1) = false := beq_false_of_ne (by omega)
      have hev : (2 * k) % 2 = 0 := by omega
      have hod : (2 * k + 1) % 2 = 1 := by omega
      simp only [MdagTree.lookupDig, beq_self_eq_true, hne1, hev, hod,
        show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨hgl, _, _⟩ := mdagTree_hasNode_bounds c hvc hc
      have hne1 : (g + 1 == l + 1) = false := beq_false_of_ne (by omega)
      have hne2 : (g == l + 1) = false := beq_false_of_ne (by omega)
      have hne3 : (g == l) = false := beq_false_of_ne (by omega)
      by_cases htop : g + 1 = l
      · have hkdiv := mdagTree_hasNode_div c hvc hc
        have hsub0 : l - (g + 1) = 0 := by omega
        rw [hsub0, Nat.pow_zero, Nat.div_one] at hkdiv
        subst hkdiv
        have heq_root := mdagTree_lookupDig_root c hvc (2 * p)
        have hrec := ih hvc (by omega) hc
        have heqL : (g + 1 == l) = true := beq_iff_eq.mpr htop
        have hev : (2 * p) % 2 = 0 := by omega
        simp only [MdagTree.lookupDig, hne1, heqL, hev, beq_self_eq_true,
          hne2, hne3, Bool.false_eq_true, ↓reduceIte]
        rw [← heq_root, ← htop]
        exact hrec
      · have hneL : (g + 1 == l) = false := beq_false_of_ne htop
        simp only [MdagTree.lookupDig, hne1, hneL, hne2, hne3, Bool.false_eq_true, ↓reduceIte]
        exact ih hvc (by omega) hc
  | sibL l _ dS dC c ih =>
    intro lvl idx d p g k hv hg hmem
    rcases hv with ⟨rfl, _, rfl, hvc⟩
    rcases hmem with ⟨hgEq, hkEq⟩ | hc
    · have hgl : g = l := by omega
      subst hgl; subst hkEq
      have hne1 : (g == g + 1) = false := beq_false_of_ne (by omega)
      have hev : (2 * k) % 2 = 0 := by omega
      have hod : (2 * k + 1) % 2 = 1 := by omega
      simp only [MdagTree.lookupDig, beq_self_eq_true, hne1, hev, hod,
        show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨hgl, _, _⟩ := mdagTree_hasNode_bounds c hvc hc
      have hne1 : (g + 1 == l + 1) = false := beq_false_of_ne (by omega)
      have hne2 : (g == l + 1) = false := beq_false_of_ne (by omega)
      have hne3 : (g == l) = false := beq_false_of_ne (by omega)
      by_cases htop : g + 1 = l
      · have hkdiv := mdagTree_hasNode_div c hvc hc
        have hsub0 : l - (g + 1) = 0 := by omega
        rw [hsub0, Nat.pow_zero, Nat.div_one] at hkdiv
        subst hkdiv
        have heq_root := mdagTree_lookupDig_root c hvc (2 * p + 1)
        have hrec := ih hvc (by omega) hc
        have heqL : (g + 1 == l) = true := beq_iff_eq.mpr htop
        have hod : (2 * p + 1) % 2 = 1 := by omega
        simp only [MdagTree.lookupDig, hne1, heqL, hod, show ((1 : Nat) == 0) = false from rfl,
          hne2, hne3, Bool.false_eq_true, ↓reduceIte]
        rw [← heq_root, ← htop]
        exact hrec
      · have hneL : (g + 1 == l) = false := beq_false_of_ne htop
        simp only [MdagTree.lookupDig, hne1, hneL, hne2, hne3, Bool.false_eq_true, ↓reduceIte]
        exact ih hvc (by omega) hc
  | both l _ dL dR left right ihL ihR =>
    intro lvl idx d p g k hv hg hmem
    rcases hv with ⟨rfl, _, rfl, hvL, hvR⟩
    rcases hmem with ⟨hgEq, hkEq⟩ | hL | hR
    · have hgl : g = l := by omega
      subst hgl; subst hkEq
      have hne1 : (g == g + 1) = false := beq_false_of_ne (by omega)
      have hev : (2 * k) % 2 = 0 := by omega
      have hod : (2 * k + 1) % 2 = 1 := by omega
      simp only [MdagTree.lookupDig, beq_self_eq_true, hne1, Nat.sub_self, Nat.pow_zero,
        Nat.div_one, hev, hod, show ((1 : Nat) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [mdagTree_lookupDig_root left hvL (2 * k), mdagTree_lookupDig_root right hvR (2 * k + 1)]
    · obtain ⟨hgl, hlo, hhi⟩ := mdagTree_hasNode_bounds left hvL hL
      have hdivk := mdagTree_hasNode_div left hvL hL
      have hpow : 2 ^ (l - g) = 2 * 2 ^ (l - (g + 1)) := by
        rw [show l - g = (l - (g + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hdiv2k : (2 * k) / 2 ^ (l - g) = 2 * p := by
        rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]; exact hdivk
      have hdiv2k1 : (2 * k + 1) / 2 ^ (l - g) = 2 * p := by
        have hpos2 : 0 < 2 ^ (l - g) := Nat.two_pow_pos _
        have h1 : (2 * p) * 2 ^ (l - g) ≤ 2 * k + 1 := by
          rw [hpow]; have : (2 * p) * (2 * 2 ^ (l - (g + 1))) = 2 * ((2 * p) * 2 ^ (l - (g + 1))) := by ring
          omega
        have h2 : 2 * k + 1 < (2 * p + 1) * 2 ^ (l - g) := by
          rw [hpow]; have : (2 * p + 1) * (2 * 2 ^ (l - (g + 1))) = 2 * ((2 * p + 1) * 2 ^ (l - (g + 1))) := by ring
          omega
        have hle := (Nat.le_div_iff_mul_le hpos2).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul hpos2).mpr h2
        omega
      have hne1 : (g + 1 == l + 1) = false := beq_false_of_ne (by omega)
      have hne2 : (g == l + 1) = false := beq_false_of_ne (by omega)
      have hev : (2 * p) % 2 = 0 := by omega
      simp only [MdagTree.lookupDig, hne1, hne2, hdivk, hdiv2k, hdiv2k1, hev,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact ihL hvL (by omega) hL
    · obtain ⟨hgl, hlo, hhi⟩ := mdagTree_hasNode_bounds right hvR hR
      have hdivk := mdagTree_hasNode_div right hvR hR
      have hpow : 2 ^ (l - g) = 2 * 2 ^ (l - (g + 1)) := by
        rw [show l - g = (l - (g + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hdiv2k : (2 * k) / 2 ^ (l - g) = 2 * p + 1 := by
        rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]; exact hdivk
      have hdiv2k1 : (2 * k + 1) / 2 ^ (l - g) = 2 * p + 1 := by
        have hpos2 : 0 < 2 ^ (l - g) := Nat.two_pow_pos _
        have h1 : (2 * p + 1) * 2 ^ (l - g) ≤ 2 * k + 1 := by
          rw [hpow]; have : (2 * p + 1) * (2 * 2 ^ (l - (g + 1))) = 2 * ((2 * p + 1) * 2 ^ (l - (g + 1))) := by ring
          omega
        have h2 : 2 * k + 1 < (2 * p + 1 + 1) * 2 ^ (l - g) := by
          rw [hpow]; have : (2 * p + 1 + 1) * (2 * 2 ^ (l - (g + 1))) = 2 * ((2 * p + 1 + 1) * 2 ^ (l - (g + 1))) := by ring
          omega
        have hle := (Nat.le_div_iff_mul_le hpos2).mpr h1
        have hlt := (Nat.div_lt_iff_lt_mul hpos2).mpr h2
        omega
      have hne1 : (g + 1 == l + 1) = false := beq_false_of_ne (by omega)
      have hne2 : (g == l + 1) = false := beq_false_of_ne (by omega)
      have hod : (2 * p + 1) % 2 = 1 := by omega
      simp only [MdagTree.lookupDig, hne1, hne2, hdivk, hdiv2k, hdiv2k1, hod,
        show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact ihR hvR (by omega) hR

theorem mdagTree_hasNode_parent {H : WhirHashOracle} (t : MdagTree) :
    ∀ {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p g k : Nat},
      t.Valid H lvl idx d → g < lvl → t.hasNode p g k → t.hasNode p (g + 1) (k / 2) := by
  induction t with
  | leaf _ _ _ => intro _ _ _ _ _ _ hv hg; rcases hv with ⟨rfl, _, _⟩; omega
  | sibR l _ _ _ c ih =>
    intro lvl idx d p g k hv hg hmem
    rcases hv with ⟨rfl, _, _, hvc⟩
    rcases hmem with ⟨hgEq, _⟩ | hc
    · omega
    · by_cases htop : g = l
      · subst htop
        have hdiv := mdagTree_hasNode_div c hvc hc
        simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hdiv
        subst hdiv
        exact Or.inl ⟨rfl, by omega⟩
      · obtain ⟨hgl, _, _⟩ := mdagTree_hasNode_bounds c hvc hc
        exact Or.inr (ih hvc (by omega) hc)
  | sibL l _ _ _ c ih =>
    intro lvl idx d p g k hv hg hmem
    rcases hv with ⟨rfl, _, _, hvc⟩
    rcases hmem with ⟨hgEq, _⟩ | hc
    · omega
    · by_cases htop : g = l
      · subst htop
        have hdiv := mdagTree_hasNode_div c hvc hc
        simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hdiv
        subst hdiv
        exact Or.inl ⟨rfl, by omega⟩
      · obtain ⟨hgl, _, _⟩ := mdagTree_hasNode_bounds c hvc hc
        exact Or.inr (ih hvc (by omega) hc)
  | both l _ _ _ left right ihL ihR =>
    intro lvl idx d p g k hv hg hmem
    rcases hv with ⟨rfl, _, _, hvL, hvR⟩
    rcases hmem with ⟨hgEq, _⟩ | hL | hR
    · omega
    · by_cases htop : g = l
      · subst htop
        have hdiv := mdagTree_hasNode_div left hvL hL
        simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hdiv
        subst hdiv
        exact Or.inl ⟨rfl, by omega⟩
      · obtain ⟨hgl, _, _⟩ := mdagTree_hasNode_bounds left hvL hL
        exact Or.inr (Or.inl (ihL hvL (by omega) hL))
    · by_cases htop : g = l
      · subst htop
        have hdiv := mdagTree_hasNode_div right hvR hR
        simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hdiv
        subst hdiv
        exact Or.inl ⟨rfl, by omega⟩
      · obtain ⟨hgl, _, _⟩ := mdagTree_hasNode_bounds right hvR hR
        exact Or.inr (Or.inr (ihR hvR (by omega) hR))

/-- Every leaf node `(0, q)` in `t.hasNode p` corresponds to an actual leaf in `t.leaves`. -/
theorem mdagTree_leaf_of_hasNode0 {H : WhirHashOracle} (t : MdagTree) :
    ∀ {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p q : Nat},
      t.Valid H lvl idx d → idx = Goldilocks.ofNat p → t.hasNode p 0 q →
      ∃ slot, (slot, Goldilocks.ofNat q, t.lookupDig H 0 q) ∈ t.leaves := by
  induction t with
  | leaf s i dg =>
    intro lvl idx d p q hv hp hmem
    rcases hv with ⟨rfl, rfl, rfl⟩
    rcases hmem with ⟨_, rfl⟩
    exact ⟨s, by simp [MdagTree.leaves, MdagTree.lookupDig, hp]⟩
  | sibR l i dC dS c ih =>
    intro lvl idx d p q hv hp hmem
    rcases hv with ⟨rfl, rfl, rfl, hvc⟩
    rcases hmem with ⟨h0, _⟩ | hc
    · omega
    · have hi : i = Goldilocks.ofNat (2 * p) := gl_mul_inv2Base_eq_ofNat hp
      obtain ⟨slot, hslot⟩ := ih hvc hi hc
      refine ⟨slot, ?_⟩
      cases l with
      | zero =>
        obtain ⟨_, hlo, hhi⟩ := mdagTree_hasNode_bounds c hvc hc
        have hqeq : q = 2 * p := by simp at hlo hhi; omega
        subst hqeq
        have hroot := mdagTree_lookupDig_root c hvc (2 * p)
        have hev : (2 * p) % 2 = 0 := by omega
        simp only [MdagTree.leaves, MdagTree.lookupDig, show ((0 : Nat) == 1) = false from rfl,
          beq_self_eq_true, hev, Bool.false_eq_true, ↓reduceIte]
        rwa [hroot] at hslot
      | succ l' =>
        have hne1 : (0 == l' + 2) = false := beq_false_of_ne (by omega)
        have hne2 : (0 == l' + 1) = false := beq_false_of_ne (by omega)
        simp only [MdagTree.leaves, MdagTree.lookupDig, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        exact hslot
  | sibL l i dS dC c ih =>
    intro lvl idx d p q hv hp hmem
    rcases hv with ⟨rfl, rfl, rfl, hvc⟩
    rcases hmem with ⟨h0, _⟩ | hc
    · omega
    · have hi : i = Goldilocks.ofNat (2 * p + 1) := gl_sub_one_mul_inv2Base_eq_ofNat hp
      obtain ⟨slot, hslot⟩ := ih hvc hi hc
      refine ⟨slot, ?_⟩
      cases l with
      | zero =>
        obtain ⟨_, hlo, hhi⟩ := mdagTree_hasNode_bounds c hvc hc
        have hqeq : q = 2 * p + 1 := by simp at hlo hhi; omega
        subst hqeq
        have hroot := mdagTree_lookupDig_root c hvc (2 * p + 1)
        have hod : (2 * p + 1) % 2 = 1 := by omega
        simp only [MdagTree.leaves, MdagTree.lookupDig, show ((0 : Nat) == 1) = false from rfl,
          beq_self_eq_true, hod, show ((1 : Nat) == 0) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rwa [hroot] at hslot
      | succ l' =>
        have hne1 : (0 == l' + 2) = false := beq_false_of_ne (by omega)
        have hne2 : (0 == l' + 1) = false := beq_false_of_ne (by omega)
        simp only [MdagTree.leaves, MdagTree.lookupDig, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        exact hslot
  | both l i dL dR left right ihL ihR =>
    intro lvl idx d p q hv hp hmem
    rcases hv with ⟨rfl, rfl, rfl, hvL, hvR⟩
    rcases hmem with ⟨h0, _⟩ | hL | hR
    · omega
    · have hiL : i = Goldilocks.ofNat (2 * p) := gl_mul_inv2Base_eq_ofNat hp
      obtain ⟨slot, hslot⟩ := ihL hvL hiL hL
      have hdiv : q / 2 ^ l = 2 * p := by simpa using mdagTree_hasNode_div left hvL hL
      have hne1 : (0 == l + 1) = false := beq_false_of_ne (by omega)
      have hev : (2 * p) % 2 = 0 := by omega
      refine ⟨slot, ?_⟩
      simp only [MdagTree.leaves, List.mem_append, MdagTree.lookupDig, hne1, Nat.sub_zero,
        hdiv, hev, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact Or.inl hslot
    · have hiL : i = Goldilocks.ofNat (2 * p) := gl_mul_inv2Base_eq_ofNat hp
      have hiR : i.add Goldilocks.one = Goldilocks.ofNat (2 * p + 1) := by
        rw [hiL]; exact gl_ofNat_add (2 * p) 1
      obtain ⟨slot, hslot⟩ := ihR hvR hiR hR
      have hdiv : q / 2 ^ l = 2 * p + 1 := by simpa using mdagTree_hasNode_div right hvR hR
      have hne1 : (0 == l + 1) = false := beq_false_of_ne (by omega)
      have hod : (2 * p + 1) % 2 = 1 := by omega
      refine ⟨slot, ?_⟩
      simp only [MdagTree.leaves, List.mem_append, MdagTree.lookupDig, hne1, Nat.sub_zero,
        hdiv, hod, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr hslot

/-- **Root-Down Parity, Range & Digest Extraction for `MdagTree`:**
If `t.Valid H lvl idx d` and `idx = Goldilocks.ofNat p`, then EVERY leaf `(slot, leafIdx, leafD) ∈ t.leaves`:
1. Has canonical integer index `q` (`leafIdx = Goldilocks.ofNat q`) with `p * 2^lvl ≤ q < (p+1) * 2^lvl`,
2. Lies in `t.hasNode p 0 q`, and
3. Satisfies `t.lookupDig H 0 q = leafD`. -/
theorem mdagTree_root_down {H : WhirHashOracle} (t : MdagTree) :
    ∀ {lvl : Nat} {idx : Goldilocks} {d : Digest64} {p : Nat},
      t.Valid H lvl idx d → idx = Goldilocks.ofNat p →
      ∀ {slot : Nat} {leafIdx : Goldilocks} {leafD : Digest64},
        (slot, leafIdx, leafD) ∈ t.leaves →
        ∃ q : Nat, leafIdx = Goldilocks.ofNat q ∧
          p * 2 ^ lvl ≤ q ∧ q < (p + 1) * 2 ^ lvl ∧
          t.hasNode p 0 q ∧ t.lookupDig H 0 q = leafD := by
  induction t with
  | leaf s i dg =>
    intro lvl idx d p hv hp slot leafIdx leafD hmem
    rcases hv with ⟨rfl, rfl, rfl⟩
    simp only [MdagTree.leaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, rfl⟩
    exact ⟨p, hp, by simp, by simp, ⟨rfl, rfl⟩, rfl⟩
  | sibR l i dC dS c ih =>
    intro lvl idx d p hv hp slot leafIdx leafD hmem
    rcases hv with ⟨rfl, rfl, rfl, hvc⟩
    have hi : i = Goldilocks.ofNat (2 * p) := gl_mul_inv2Base_eq_ofNat hp
    obtain ⟨q, hq, hlo, hhi, hnode, hdig⟩ := ih hvc hi hmem
    refine ⟨q, hq, ?_, ?_, Or.inr hnode, ?_⟩
    · have heq : p * 2 ^ (l + 1) = (2 * p) * 2 ^ l := by rw [Nat.pow_succ]; ring
      rw [heq]; exact hlo
    · have hle : (2 * p + 1) * 2 ^ l ≤ (p + 1) * 2 ^ (l + 1) := by
        rw [Nat.pow_succ]
        calc (2 * p + 1) * 2 ^ l ≤ (2 * (p + 1)) * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
          _ = (p + 1) * (2 ^ l * 2) := by ring
      exact Nat.lt_of_lt_of_le hhi hle
    · cases l with
      | zero =>
        have hqeq : q = 2 * p := by simp at hlo hhi; omega
        subst hqeq
        have hroot := mdagTree_lookupDig_root c hvc (2 * p)
        have hev : (2 * p) % 2 = 0 := by omega
        simp only [MdagTree.lookupDig, show ((0 : Nat) == 1) = false from rfl,
          beq_self_eq_true, hev, Bool.false_eq_true, ↓reduceIte]
        exact hroot.symm.trans hdig
      | succ l' =>
        have hne1 : (0 == l' + 2) = false := beq_false_of_ne (by omega)
        have hne2 : (0 == l' + 1) = false := beq_false_of_ne (by omega)
        simp only [MdagTree.lookupDig, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        exact hdig
  | sibL l i dS dC c ih =>
    intro lvl idx d p hv hp slot leafIdx leafD hmem
    rcases hv with ⟨rfl, rfl, rfl, hvc⟩
    have hi : i = Goldilocks.ofNat (2 * p + 1) := gl_sub_one_mul_inv2Base_eq_ofNat hp
    obtain ⟨q, hq, hlo, hhi, hnode, hdig⟩ := ih hvc hi hmem
    refine ⟨q, hq, ?_, ?_, Or.inr hnode, ?_⟩
    · have hle : p * 2 ^ (l + 1) ≤ (2 * p + 1) * 2 ^ l := by
        rw [Nat.pow_succ]
        calc p * (2 ^ l * 2) = (2 * p) * 2 ^ l := by ring
          _ ≤ (2 * p + 1) * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans hle hlo
    · have heq : (2 * p + 1 + 1) * 2 ^ l = (p + 1) * 2 ^ (l + 1) := by rw [Nat.pow_succ]; ring
      rwa [← heq]
    · cases l with
      | zero =>
        have hqeq : q = 2 * p + 1 := by simp at hlo hhi; omega
        subst hqeq
        have hroot := mdagTree_lookupDig_root c hvc (2 * p + 1)
        have hod : (2 * p + 1) % 2 = 1 := by omega
        simp only [MdagTree.lookupDig, show ((0 : Nat) == 1) = false from rfl,
          beq_self_eq_true, hod, show ((1 : Nat) == 0) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        exact hroot.symm.trans hdig
      | succ l' =>
        have hne1 : (0 == l' + 2) = false := beq_false_of_ne (by omega)
        have hne2 : (0 == l' + 1) = false := beq_false_of_ne (by omega)
        simp only [MdagTree.lookupDig, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        exact hdig
  | both l i dL dR left right ihL ihR =>
    intro lvl idx d p hv hp slot leafIdx leafD hmem
    rcases hv with ⟨rfl, rfl, rfl, hvL, hvR⟩
    have hiL : i = Goldilocks.ofNat (2 * p) := gl_mul_inv2Base_eq_ofNat hp
    have hiR : i.add Goldilocks.one = Goldilocks.ofNat (2 * p + 1) := by
      rw [hiL]; exact gl_ofNat_add (2 * p) 1
    simp only [MdagTree.leaves, List.mem_append] at hmem
    rcases hmem with hL | hR
    · obtain ⟨q, hq, hlo, hhi, hnode, hdig⟩ := ihL hvL hiL hL
      have hdiv : q / 2 ^ l = 2 * p := by simpa using mdagTree_hasNode_div left hvL hnode
      have hne1 : (0 == l + 1) = false := beq_false_of_ne (by omega)
      have hev : (2 * p) % 2 = 0 := by omega
      refine ⟨q, hq, ?_, ?_, Or.inr (Or.inl hnode), ?_⟩
      · have heq : p * 2 ^ (l + 1) = (2 * p) * 2 ^ l := by rw [Nat.pow_succ]; ring
        rw [heq]; exact hlo
      · have hle : (2 * p + 1) * 2 ^ l ≤ (p + 1) * 2 ^ (l + 1) := by
          rw [Nat.pow_succ]
          calc (2 * p + 1) * 2 ^ l ≤ (2 * (p + 1)) * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
            _ = (p + 1) * (2 ^ l * 2) := by ring
        exact Nat.lt_of_lt_of_le hhi hle
      · simp only [MdagTree.lookupDig, hne1, Nat.sub_zero, hdiv, hev,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact hdig
    · obtain ⟨q, hq, hlo, hhi, hnode, hdig⟩ := ihR hvR hiR hR
      have hdiv : q / 2 ^ l = 2 * p + 1 := by simpa using mdagTree_hasNode_div right hvR hnode
      have hne1 : (0 == l + 1) = false := beq_false_of_ne (by omega)
      have hod : (2 * p + 1) % 2 = 1 := by omega
      refine ⟨q, hq, ?_, ?_, Or.inr (Or.inr hnode), ?_⟩
      · have hle : p * 2 ^ (l + 1) ≤ (2 * p + 1) * 2 ^ l := by
          rw [Nat.pow_succ]
          calc p * (2 ^ l * 2) = (2 * p) * 2 ^ l := by ring
            _ ≤ (2 * p + 1) * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_trans hle hlo
      · have heq : (2 * p + 1 + 1) * 2 ^ l = (p + 1) * 2 ^ (l + 1) := by rw [Nat.pow_succ]; ring
        rwa [← heq]
      · simp only [MdagTree.lookupDig, hne1, Nat.sub_zero, hdiv, hod,
          show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact hdig

/-! ## 3. Constructive `PrunedAuthTree` → `prunedMmcs.verifyMultiBatch` -/

/-- Abstract authenticated pruned binary Merkle tree of height `ll` rooted at `root`. -/
structure PrunedAuthTree (H : WhirHashOracle) (leafDom : Blake2bDomain)
    (root : Digest64) (ll : Nat) where
  dig     : Nat → Nat → Digest64
  inTree  : Nat → Nat → Prop
  payload : Nat → Option ByteArray
  hroot   : inTree ll 0 ∧ dig ll 0 = root
  hparent : ∀ g k, g < ll → inTree (g + 1) k →
    dig (g + 1) k = H.compressPair .whirNode (dig g (2 * k)) (dig g (2 * k + 1))
  hup     : ∀ g k, g < ll → inTree g k → inTree (g + 1) (k / 2)
  hleaf   : ∀ q bs, inTree 0 q → payload q = some bs → dig 0 q = H.hashBytes leafDom bs

/-- Construct a `PrunedAuthTree` directly from any root-anchored valid `MdagTree`
whose leaf digests equal `H.hashBytes leafDom (payload q)`. -/
def prunedAuthTreeOfMdag {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {ll : Nat} {root : Digest64} (t : MdagTree)
    (hv : t.Valid H ll Goldilocks.zero root)
    (payload : Nat → Option ByteArray)
    (hleafHash : ∀ slot q bs, (slot, Goldilocks.ofNat q, t.lookupDig H 0 q) ∈ t.leaves →
      payload q = some bs → t.lookupDig H 0 q = H.hashBytes leafDom bs) :
    PrunedAuthTree H leafDom root ll where
  dig := t.lookupDig H
  inTree := t.hasNode 0
  payload := payload
  hroot := ⟨mdagTree_hasNode_top t hv 0, mdagTree_lookupDig_root t hv 0⟩
  hparent := fun g k hg hmem => mdagTree_lookupDig_parent t hv hg hmem
  hup := fun g k hg hmem => mdagTree_hasNode_parent t hv hg hmem
  hleaf := fun q bs hmem hpay => by
    obtain ⟨slot, hs⟩ := mdagTree_leaf_of_hasNode0 t hv rfl hmem
    exact hleafHash slot q bs hs hpay

/-- Missing siblings for one ascending level `g` of a `PrunedAuthTree`. -/
def extractMissingLevel (dig : Nat → Nat → Digest64) (g : Nat) :
    List Nat → List Digest64 × List Nat
  | [] => ([], [])
  | [a] => ([dig g (a ^^^ 1)], [a / 2])
  | a :: b :: rest =>
    if a / 2 = b / 2 then
      let (s, ps) := extractMissingLevel dig g rest
      (s, a / 2 :: ps)
    else
      let (s, ps) := extractMissingLevel dig g (b :: rest)
      (dig g (a ^^^ 1) :: s, a / 2 :: ps)

/-- All missing siblings across levels `g = 0 .. h - 1` (bottom-up, ascending within each level). -/
def extractMissingSiblings (dig : Nat → Nat → Digest64) :
    Nat → Nat → List Nat → List Digest64
  | 0, _, _ => []
  | h + 1, g, frontier =>
    let (s, ps) := extractMissingLevel dig g frontier
    s ++ extractMissingSiblings dig h (g + 1) ps

theorem extractMissingLevel_spec (dig : Nat → Nat → Digest64) (g : Nat) (frontier : List Nat) :
    (extractMissingLevel dig g frontier).1.length = (countMissingLevel frontier).1 ∧
    (extractMissingLevel dig g frontier).2 = (countMissingLevel frontier).2 := by
  suffices ∀ n (xs : List Nat), xs.length ≤ n →
      (extractMissingLevel dig g xs).1.length = (countMissingLevel xs).1 ∧
      (extractMissingLevel dig g xs).2 = (countMissingLevel xs).2 from
    this frontier.length frontier (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hx; cases xs with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at hx
  | succ n ih =>
    intro xs hx
    match xs with
    | [] => exact ⟨rfl, rfl⟩
    | [a] => exact ⟨rfl, rfl⟩
    | a :: b :: rest =>
      simp only [extractMissingLevel, countMissingLevel]
      by_cases heq : a / 2 = b / 2
      · simp only [heq, ↓reduceIte]
        have h := ih rest (by simp only [List.length_cons] at hx; omega)
        exact ⟨h.1, congrArg (b / 2 :: ·) h.2⟩
      · simp only [heq, ↓reduceIte]
        have h := ih (b :: rest) (by simp only [List.length_cons] at hx ⊢; omega)
        exact ⟨by simp [h.1], congrArg (a / 2 :: ·) h.2⟩

theorem extractMissingSiblings_length (dig : Nat → Nat → Digest64) :
    ∀ (h g : Nat) (frontier : List Nat),
      (extractMissingSiblings dig h g frontier).length = countMissingSiblings h frontier
  | 0, _, _ => rfl
  | h + 1, g, frontier => by
    simp only [extractMissingSiblings, countMissingSiblings, List.length_append]
    have hl := extractMissingLevel_spec dig g frontier
    rw [hl.1, hl.2, extractMissingSiblings_length dig h (g + 1)]

theorem extractMissingLevel_parents_mem (dig : Nat → Nat → Digest64) (g : Nat)
    (frontier : List Nat) :
    ∀ p ∈ (extractMissingLevel dig g frontier).2, ∃ x ∈ frontier, p = x / 2 := by
  suffices ∀ n (xs : List Nat), xs.length ≤ n →
      ∀ p ∈ (extractMissingLevel dig g xs).2, ∃ x ∈ xs, p = x / 2 from
    this frontier.length frontier (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hx p hp; cases xs with | nil => simp [extractMissingLevel] at hp | cons _ _ => simp at hx
  | succ n ih =>
    intro xs hx p hp
    match xs with
    | [] => simp [extractMissingLevel] at hp
    | [a] =>
      simp only [extractMissingLevel, List.mem_singleton] at hp
      exact ⟨a, by simp, hp⟩
    | a :: b :: rest =>
      simp only [extractMissingLevel] at hp
      by_cases heq : a / 2 = b / 2
      · simp only [heq, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact ⟨a, by simp, heq.symm⟩
        · obtain ⟨x, hx', rfl⟩ := ih rest (by simp only [List.length_cons] at hx; omega) p hrest
          exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'), rfl⟩
      · simp only [heq, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact ⟨a, by simp, rfl⟩
        · obtain ⟨x, hx', rfl⟩ := ih (b :: rest) (by simp only [List.length_cons] at hx ⊢; omega) p hrest
          exact ⟨x, List.mem_cons_of_mem _ hx', rfl⟩

theorem nat_xor_one_even {a : Nat} (he : a % 2 = 0) : a ^^^ 1 = a + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [he, show (a + 1) % 2 = 1 by omega]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [show (a + 1) / 2 = a / 2 by omega]

theorem nat_xor_one_odd {a : Nat} (ho : a % 2 = 1) : a ^^^ 1 = a - 1 := by
  have he : (a - 1) % 2 = 0 := by omega
  have h1 : (a - 1) ^^^ 1 = a := by
    rw [nat_xor_one_even he]; omega
  calc a ^^^ 1 = ((a - 1) ^^^ 1) ^^^ 1 := by rw [h1]
    _ = (a - 1) ^^^ (1 ^^^ 1) := Nat.xor_assoc _ _ _
    _ = a - 1 := by simp

theorem whir_merkle_parent_eq {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll)
    {g a : Nat} (hg : g < ll) (ha : T.inTree g a) :
    Merkle.parent (whirMerkleHasherWith H leafDom) a (T.dig g a) (T.dig g (a ^^^ 1)) =
      T.dig (g + 1) (a / 2) := by
  have hpar := T.hparent g (a / 2) hg (T.hup g a hg ha)
  unfold Merkle.parent whirMerkleHasherWith
  dsimp only
  by_cases he : a % 2 = 0
  · simp only [he, ↓reduceIte, nat_xor_one_even he]
    have h2a : 2 * (a / 2) = a := by omega
    rw [h2a] at hpar; exact hpar.symm
  · have ho : a % 2 = 1 := by omega
    simp only [he, ↓reduceIte, nat_xor_one_odd ho]
    have h2a : 2 * (a / 2) = a - 1 := by omega
    rw [h2a, show a - 1 + 1 = a by omega] at hpar; exact hpar.symm

/-- Exact authentication path of length `rem` from node `(g, a)` up to `(g + rem, a / 2^rem)`. -/
def authPathFrom (dig : Nat → Nat → Digest64) : (rem g a : Nat) → List Digest64
  | 0, _, _ => []
  | rem + 1, g, a => dig g (a ^^^ 1) :: authPathFrom dig rem (g + 1) (a / 2)

theorem authPathFrom_length (dig : Nat → Nat → Digest64) :
    ∀ rem g a, (authPathFrom dig rem g a).length = rem
  | 0, _, _ => rfl
  | rem + 1, g, a => by simp [authPathFrom, authPathFrom_length dig rem (g + 1) (a / 2)]

theorem authPathFrom_snoc (dig : Nat → Nat → Digest64) :
    ∀ (len g a : Nat),
      authPathFrom dig (len + 1) g a =
        authPathFrom dig len g a ++ [dig (g + len) ((a / 2 ^ len) ^^^ 1)]
  | 0, g, a => by simp [authPathFrom]
  | len + 1, g, a => by
    change dig g (a ^^^ 1) :: authPathFrom dig (len + 1) (g + 1) (a / 2) =
      (dig g (a ^^^ 1) :: authPathFrom dig len (g + 1) (a / 2)) ++
        [dig (g + (len + 1)) ((a / 2 ^ (len + 1)) ^^^ 1)]
    rw [List.cons_append]
    congr 1
    rw [authPathFrom_snoc dig len (g + 1) (a / 2)]
    have h1 : g + 1 + len = g + (len + 1) := by omega
    have h2 : a / 2 / 2 ^ len = a / 2 ^ (len + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2]

theorem whir_inject_noop {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {ll h : Nat} (hlt : h < ll) (rows : List (Array ByteArray)) (d : Digest64) :
    Merkle.inject (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] rows h d = d := by
  unfold Merkle.inject Merkle.hasHeight
  simp [show ll ≠ h by omega]

theorem whir_climb_authPath {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll)
    (rows : List (Array ByteArray)) :
    ∀ (rem g a : Nat), g + rem = ll → a < 2 ^ rem → T.inTree g a →
      Merkle.climb (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] rows
        rem a (T.dig g a) (authPathFrom T.dig rem g a) = root
  | 0, g, a, hsum, hlt, _ => by
    have hge : g = ll := by omega
    have ha0 : a = 0 := by simp at hlt; omega
    subst hge; subst ha0
    simpa [Merkle.climb, authPathFrom] using T.hroot.2
  | rem + 1, g, a, hsum, hlt, ha => by
    simp only [authPathFrom, Merkle.climb, Nat.add_sub_cancel]
    rw [whir_merkle_parent_eq T (by omega) ha, whir_inject_noop (by omega)]
    have hlt' : a / 2 < 2 ^ rem := by rw [Nat.pow_succ] at hlt; omega
    exact whir_climb_authPath T rows rem (g + 1) (a / 2) (by omega) hlt' (T.hup g a (by omega) ha)

/-! ### Strictly-Sorted List Uniqueness & `Pruned.leaves` Characterization -/

theorem list_eq_of_pairwise_lt_mem_iff :
    ∀ {l1 l2 : List Nat},
      l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | x :: _, [], _, _, hmem => absurd ((hmem x).mp List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, h1, h2, hmem => by
    have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
    have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
    have h1' := List.pairwise_cons.mp h1
    have h2' := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_in with rfl | hx_ys
      · rfl
      · rcases List.mem_cons.mp hy_in with rfl | hy_xs
        · rfl
        · have := h1'.1 y hy_xs
          have := h2'.1 x hx_ys
          omega
    subst hxy
    congr 1
    apply list_eq_of_pairwise_lt_mem_iff h1'.2 h2'.2
    intro z
    constructor
    · intro hz
      have hxz : x < z := h1'.1 z hz
      rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem _ hz)) with rfl | hzy
      · omega
      · exact hzy
    · intro hz
      have hxz : x < z := h2'.1 z hz
      rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hzx
      · omega
      · exact hzx

theorem eraseRepsBy_loop_spec {α : Type} (f : α → Nat) :
    ∀ (as : List α) (a : α) (acc : List α),
      ((acc.reverse ++ [a]).map f).Pairwise (· < ·) →
      ((a :: as).map f).Pairwise (· ≤ ·) →
      let res := List.eraseRepsBy.loop (fun x y => f x == f y) a as acc
      (res.map f).Pairwise (· < ·) ∧
      (∀ x ∈ res, x ∈ a :: as ∨ x ∈ acc) ∧
      (∀ x ∈ a :: as, ∃ y ∈ res, f y = f x) ∧
      (∀ x ∈ acc, ∃ y ∈ res, f y = f x) := by
  intro as
  induction as with
  | nil =>
    intro a acc hacc _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [List.eraseRepsBy.loop.eq_1] using hacc
    · intro x hx
      simp only [List.eraseRepsBy.loop.eq_1, List.reverse_cons, List.mem_append,
        List.mem_reverse, List.mem_singleton] at hx
      rcases hx with h1 | rfl
      · exact Or.inr h1
      · exact Or.inl List.mem_cons_self
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨x, by simp [List.eraseRepsBy.loop.eq_1], rfl⟩
    · intro x hx
      exact ⟨x, by simp [List.eraseRepsBy.loop.eq_1, hx], rfl⟩
  | cons a' tl ih =>
    intro a acc hacc hpw
    have hpw1 := List.pairwise_cons.mp hpw
    have haa' : f a ≤ f a' := hpw1.1 (f a') List.mem_cons_self
    rw [List.eraseRepsBy.loop.eq_2]
    by_cases heq : f a = f a'
    · have hbeq : (f a == f a') = true := beq_iff_eq.mpr heq
      simp only [hbeq]
      have hpw_next : ((a :: tl).map f).Pairwise (· ≤ ·) := by
        rw [List.map_cons, List.pairwise_cons]
        exact ⟨fun z hz => hpw1.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp hpw1.2).2⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih a acc hacc hpw_next
      refine ⟨h1, ?_, ?_, h4⟩
      · intro x hx
        rcases h2 x hx with hmem | hmem
        · rcases List.mem_cons.mp hmem with rfl | htl
          · exact Or.inl List.mem_cons_self
          · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl))
        · exact Or.inr hmem
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact h3 x List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | htl
          · obtain ⟨y, hy, hfy⟩ := h3 a List.mem_cons_self
            exact ⟨y, hy, hfy.trans heq⟩
          · exact h3 x (List.mem_cons_of_mem _ htl)
    · have hbeq : (f a == f a') = false := beq_false_of_ne heq
      simp only [hbeq]
      have hlt : f a < f a' := by omega
      have hacc_next : (((a :: acc).reverse ++ [a']).map f).Pairwise (· < ·) := by
        rw [List.reverse_cons, List.append_assoc, List.map_append, List.pairwise_append]
        have hacc' : (acc.reverse.map f).Pairwise (· < ·) ∧
            ∀ u ∈ acc.reverse.map f, u < f a := by
          rw [List.map_append, List.pairwise_append] at hacc
          exact ⟨hacc.1, fun u hu => hacc.2.2 u hu (f a) (by simp)⟩
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
        refine ⟨hacc'.1, List.pairwise_pair.mpr hlt, ?_⟩
        intro u hu v hv
        have hua : u < f a := hacc'.2 u hu
        rcases List.mem_cons.mp hv with rfl | hv2
        · exact hua
        · rw [List.mem_singleton] at hv2; subst hv2; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih a' (a :: acc) hacc_next hpw1.2
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro x hx
        rcases h2 x hx with hmem | hmem
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · rcases List.mem_cons.mp hmem with rfl | hacc'
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hacc'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact h4 x List.mem_cons_self
        · exact h3 x hx1
      · intro x hx
        exact h4 x (List.mem_cons_of_mem _ hx)

theorem eraseRepsBy_map_spec {α : Type} (f : α → Nat) (l : List α)
    (hpw : (l.map f).Pairwise (· ≤ ·)) :
    ((l.eraseRepsBy fun x y => f x == f y).map f).Pairwise (· < ·) ∧
    (∀ x ∈ l.eraseRepsBy (fun x y => f x == f y), x ∈ l) ∧
    (∀ x ∈ l, ∃ y ∈ l.eraseRepsBy (fun x y => f x == f y), f y = f x) := by
  cases l with
  | nil => simp [List.eraseRepsBy]
  | cons a tl =>
    obtain ⟨h1, h2, h3, _⟩ := eraseRepsBy_loop_spec f tl a [] (by simp) hpw
    exact ⟨h1, fun x hx => (h2 x hx).elim id (fun h => nomatch h), h3⟩

theorem uniqueSortedIndices_spec (queries : Array Nat) :
    (uniqueSortedIndices queries).Pairwise (· < ·) ∧
    ∀ q, q ∈ uniqueSortedIndices queries ↔ q ∈ queries.toList := by
  unfold uniqueSortedIndices
  have hpw_le : (queries.toList.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      queries.toList
    simpa [decide_eq_true_eq] using h
  have hpw_map : ((queries.toList.mergeSort (fun a b => decide (a ≤ b))).map id).Pairwise (· ≤ ·) := by
    simpa using hpw_le
  have her := eraseRepsBy_map_spec id (queries.toList.mergeSort (fun a b => decide (a ≤ b))) hpw_map
  have hperm := List.mergeSort_perm queries.toList (fun a b => decide (a ≤ b))
  have heq_er : (queries.toList.mergeSort (fun a b => decide (a ≤ b))).eraseReps =
      (queries.toList.mergeSort (fun a b => decide (a ≤ b))).eraseRepsBy (fun x y => id x == id y) := rfl
  rw [heq_er]
  refine ⟨by simpa using her.1, fun q => ?_⟩
  constructor
  · intro hq
    exact hperm.mem_iff.mp (her.2.1 q hq)
  · intro hq
    obtain ⟨y, hy, hfy⟩ := her.2.2 q (hperm.mem_iff.mpr hq)
    change y = q at hfy
    rwa [← hfy]

/-! ### Frontier Invariant & `Pruned.ascend` / `Pruned.walk` / `prunedMmcs` Soundness -/

/-- Frontier invariant at leaf-height `g` (`g + rem = ll`) for `Pruned.walk`. -/
def NodeFrontierInv {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll)
    (g rem : Nat) (nodes : List (Pruned.Node ByteArray Digest64)) : Prop :=
  (nodes.map (·.index)).Pairwise (· < ·) ∧
  ∀ nd ∈ nodes,
    T.inTree g nd.index ∧ nd.index < 2 ^ rem ∧ nd.digest = T.dig g nd.index ∧
    ∀ p ∈ nd.below,
      p.1 < 2 ^ ll ∧ T.inTree 0 p.1 ∧ p.1 / 2 ^ g = nd.index ∧
      p.2.reverse = authPathFrom T.dig g 0 p.1

theorem pruned_ascend_sound {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll)
    {g rem : Nat} (hsum : g + (rem + 1) = ll) :
    ∀ (n : Nat) (nodes : List (Pruned.Node ByteArray Digest64)) (tail : List Digest64),
      nodes.length ≤ n →
      NodeFrontierInv T g (rem + 1) nodes →
      let (sibs, parentIdx) := extractMissingLevel T.dig g (nodes.map (·.index))
      ∃ parents,
        Pruned.ascend (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] rem
          nodes (sibs ++ tail) = some (parents, tail) ∧
        parents.map (·.index) = parentIdx ∧
        NodeFrontierInv T (g + 1) rem parents ∧
        (∀ q rp, (q, rp) ∈ nodes.flatMap (·.below) →
          ∃ rp', (q, rp') ∈ parents.flatMap (·.below)) := by
  intro n
  induction n with
  | zero =>
    intro nodes tail hlen _
    cases nodes with
    | nil =>
      refine ⟨[], ?_, rfl, ⟨List.Pairwise.nil, fun _ h => nomatch h⟩, fun _ _ h => nomatch h⟩
      simp [Pruned.ascend]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro nodes tail hlen hinv
    rcases hinv with ⟨hpw, hnds⟩
    cases nodes with
    | nil =>
      refine ⟨[], ?_, rfl, ⟨List.Pairwise.nil, fun _ h => nomatch h⟩, fun _ _ h => nomatch h⟩
      simp [Pruned.ascend]
    | cons nd rest =>
      cases rest with
      | nil =>
        have hnd := hnds nd List.mem_cons_self
        obtain ⟨hIn, hlt, hdig, hbel⟩ := hnd
        let sib := T.dig g (nd.index ^^^ 1)
        let par := nd.parent (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] rem sib []
        refine ⟨[par], ?_, ?_, ⟨by simp [par, Pruned.Node.parent], ?_⟩, ?_⟩
        · simp [Pruned.ascend, sib, par]
        · simp [par, Pruned.Node.parent]
        · intro x hx
          simp only [List.mem_singleton] at hx; subst hx
          refine ⟨T.hup g nd.index (by omega) hIn, ?_, ?_, ?_⟩
          · simp only [par, Pruned.Node.parent]; rw [Nat.pow_succ] at hlt; omega
          · simp only [par, Pruned.Node.parent, hdig]
            rw [whir_merkle_parent_eq T (by omega) hIn, whir_inject_noop (by omega)]
          · intro p hp
            simp only [par, Pruned.Node.parent, List.append_nil, Pruned.addSibling,
              List.mem_map] at hp
            rcases hp with ⟨⟨q, rp⟩, hmem, rfl⟩
            obtain ⟨hqlt, hqIn, hqdiv, hqpath⟩ := hbel (q, rp) hmem
            refine ⟨hqlt, hqIn, ?_, ?_⟩
            · simp only [par, Pruned.Node.parent]
              rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hqdiv]
            · simp only [List.reverse_cons, hqpath, sib, ← hqdiv]
              simpa [Nat.zero_add] using (authPathFrom_snoc T.dig g 0 q).symm
        · intro q rp hmem
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem
          refine ⟨sib :: rp, ?_⟩
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            par, Pruned.Node.parent, Pruned.addSibling, List.mem_map]
          exact ⟨(q, rp), hmem, rfl⟩
      | cons nxt rest2 =>
        have hnd := hnds nd List.mem_cons_self
        have hnxt := hnds nxt (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨hIn1, hlt1, hdig1, hbel1⟩ := hnd
        obtain ⟨hIn2, hlt2, hdig2, hbel2⟩ := hnxt
        have hpw_cons := List.pairwise_cons.mp hpw
        have hpw_cons2 := List.pairwise_cons.mp hpw_cons.2
        have hlt_ab : nd.index < nxt.index := hpw_cons.1 nxt.index List.mem_cons_self
        by_cases hsame : nd.index / 2 = nxt.index / 2
        · have hpair : nxt.index = nd.index ^^^ 1 ∧ nd.index = nxt.index ^^^ 1 := by
            have he : nd.index % 2 = 0 := by omega
            have ho : nxt.index % 2 = 1 := by omega
            have hstep : nxt.index = nd.index + 1 := by omega
            exact ⟨by rw [nat_xor_one_even he, hstep], by rw [nat_xor_one_odd ho]; omega⟩
          have hinv2 : NodeFrontierInv T g (rem + 1) rest2 :=
            ⟨hpw_cons2.2, fun x hx => hnds x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩
          have hlen2 : rest2.length ≤ n := by simp only [List.length_cons] at hlen; omega
          obtain ⟨parents, hasc, hmap, ⟨hpwP, hndsP⟩, hcovP⟩ := ih rest2 tail hlen2 hinv2
          let par := nd.parent (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }]
            rem nxt.digest (Pruned.addSibling nd.digest nxt.below)
          have hExt : extractMissingLevel T.dig g ((nd :: nxt :: rest2).map (·.index)) =
              ((extractMissingLevel T.dig g (rest2.map (·.index))).1,
               nd.index / 2 :: (extractMissingLevel T.dig g (rest2.map (·.index))).2) := by
            simp only [List.map_cons, extractMissingLevel, hsame, ↓reduceIte]
          dsimp only
          rw [hExt]
          refine ⟨par :: parents, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
          · conv_lhs => unfold Pruned.ascend; dsimp only; simp only [hsame, ↓reduceIte]
            simp only [bind, hasc, Option.bind_some]
            rfl
          · simp only [List.map_cons, hmap, par, Pruned.Node.parent]
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨?_, hpwP⟩
            intro pidx hpidx
            rw [hmap] at hpidx
            obtain ⟨x, hx, rfl⟩ := extractMissingLevel_parents_mem T.dig g (rest2.map (·.index)) pidx hpidx
            have hbx : nxt.index < x := hpw_cons2.1 x hx
            have hodd : nxt.index % 2 = 1 := by omega
            simp only [par, Pruned.Node.parent]
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxP
            · refine ⟨T.hup g nd.index (by omega) hIn1, ?_, ?_, ?_⟩
              · simp only [par, Pruned.Node.parent]; rw [Nat.pow_succ] at hlt1; omega
              · simp only [par, Pruned.Node.parent, hdig1, hdig2, hpair.1]
                rw [whir_merkle_parent_eq T (by omega) hIn1, whir_inject_noop (by omega)]
              · intro p hp
                simp only [par, Pruned.Node.parent, Pruned.addSibling, List.mem_append,
                  List.mem_map] at hp
                rcases hp with ⟨⟨q, rp⟩, hm1, rfl⟩ | ⟨⟨q, rp⟩, hm2, rfl⟩
                · obtain ⟨hqlt, hqIn, hqdiv, hqpath⟩ := hbel1 (q, rp) hm1
                  refine ⟨hqlt, hqIn, ?_, ?_⟩
                  · simp only [par, Pruned.Node.parent]
                    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hqdiv]
                  · simp only [List.reverse_cons, hqpath, hdig2, hpair.1, ← hqdiv]
                    simpa [Nat.zero_add] using (authPathFrom_snoc T.dig g 0 q).symm
                · obtain ⟨hqlt, hqIn, hqdiv, hqpath⟩ := hbel2 (q, rp) hm2
                  refine ⟨hqlt, hqIn, ?_, ?_⟩
                  · simp only [par, Pruned.Node.parent]
                    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hqdiv, ← hsame]
                  · simp only [List.reverse_cons, hqpath, hdig1, hpair.2, ← hqdiv]
                    simpa [Nat.zero_add] using (authPathFrom_snoc T.dig g 0 q).symm
            · exact hndsP x hxP
          · intro q rp hmem
            simp only [List.flatMap_cons, List.mem_append] at hmem
            rcases hmem with hm1 | hm2 | hmr
            · refine ⟨nxt.digest :: rp, ?_⟩
              simp only [List.flatMap_cons, List.mem_append, par, Pruned.Node.parent,
                Pruned.addSibling, List.mem_map]
              exact Or.inl (Or.inl ⟨(q, rp), hm1, rfl⟩)
            · refine ⟨nd.digest :: rp, ?_⟩
              simp only [List.flatMap_cons, List.mem_append, par, Pruned.Node.parent,
                Pruned.addSibling, List.mem_map]
              exact Or.inl (Or.inr ⟨(q, rp), hm2, rfl⟩)
            · obtain ⟨rp', hrp'⟩ := hcovP q rp hmr
              exact ⟨rp', by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hrp'⟩
        · have hinv2 : NodeFrontierInv T g (rem + 1) (nxt :: rest2) :=
            ⟨hpw_cons.2, fun x hx => hnds x (List.mem_cons_of_mem _ hx)⟩
          have hlen2 : (nxt :: rest2).length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨parents, hasc, hmap, ⟨hpwP, hndsP⟩, hcovP⟩ := ih (nxt :: rest2) tail hlen2 hinv2
          let sib := T.dig g (nd.index ^^^ 1)
          let par := nd.parent (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] rem sib []
          have hExt : extractMissingLevel T.dig g ((nd :: nxt :: rest2).map (·.index)) =
              (sib :: (extractMissingLevel T.dig g ((nxt :: rest2).map (·.index))).1,
               nd.index / 2 :: (extractMissingLevel T.dig g ((nxt :: rest2).map (·.index))).2) := by
            simp only [List.map_cons, extractMissingLevel, hsame, ↓reduceIte, sib]
          dsimp only
          rw [hExt]
          refine ⟨par :: parents, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
          · rw [List.cons_append]
            conv_lhs => unfold Pruned.ascend
            dsimp only
            rw [ite_eq_right hsame]
            simp only [bind, hasc, Option.bind_some]
            rfl
          · simp only [List.map_cons, hmap, par, Pruned.Node.parent]
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨?_, hpwP⟩
            intro pidx hpidx
            rw [hmap] at hpidx
            obtain ⟨x, hx, rfl⟩ :=
              extractMissingLevel_parents_mem T.dig g ((nxt :: rest2).map (·.index)) pidx hpidx
            have hbx : nxt.index ≤ x := by
              rcases List.mem_cons.mp hx with rfl | hx2
              · exact Nat.le_refl _
              · exact Nat.le_of_lt (hpw_cons2.1 x hx2)
            simp only [par, Pruned.Node.parent]
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxP
            · refine ⟨T.hup g nd.index (by omega) hIn1, ?_, ?_, ?_⟩
              · simp only [par, Pruned.Node.parent]; rw [Nat.pow_succ] at hlt1; omega
              · simp only [par, Pruned.Node.parent, hdig1, sib]
                rw [whir_merkle_parent_eq T (by omega) hIn1, whir_inject_noop (by omega)]
              · intro p hp
                simp only [par, Pruned.Node.parent, List.append_nil, Pruned.addSibling,
                  List.mem_map] at hp
                rcases hp with ⟨⟨q, rp⟩, hm1, rfl⟩
                obtain ⟨hqlt, hqIn, hqdiv, hqpath⟩ := hbel1 (q, rp) hm1
                refine ⟨hqlt, hqIn, ?_, ?_⟩
                · simp only [par, Pruned.Node.parent]
                  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hqdiv]
                · simp only [List.reverse_cons, hqpath, sib, ← hqdiv]
                  simpa [Nat.zero_add] using (authPathFrom_snoc T.dig g 0 q).symm
            · exact hndsP x hxP
          · intro q rp hmem
            simp only [List.flatMap_cons, List.mem_append] at hmem
            rcases hmem with hm1 | hmr
            · refine ⟨sib :: rp, ?_⟩
              simp only [List.flatMap_cons, List.mem_append, par, Pruned.Node.parent,
                List.append_nil, Pruned.addSibling, List.mem_map]
              exact Or.inl ⟨(q, rp), hm1, rfl⟩
            · obtain ⟨rp', hrp'⟩ := hcovP q rp (by simpa [List.flatMap_cons] using hmr)
              exact ⟨rp', by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hrp'⟩

theorem pruned_walk_sound {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll) :
    ∀ (rem g : Nat) (nodes : List (Pruned.Node ByteArray Digest64)) (tail : List Digest64),
      g + rem = ll →
      NodeFrontierInv T g rem nodes →
      ∃ finalNodes,
        Pruned.walk (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] rem
          nodes (extractMissingSiblings T.dig rem g (nodes.map (·.index)) ++ tail) =
          some (finalNodes, tail) ∧
        NodeFrontierInv T ll 0 finalNodes ∧
        (∀ q rp, (q, rp) ∈ nodes.flatMap (·.below) →
          ∃ rp', (q, rp') ∈ finalNodes.flatMap (·.below))
  | 0, g, nodes, tail, hsum, hinv => by
    have hge : g = ll := by omega
    subst hge
    exact ⟨nodes, rfl, hinv, fun q rp h => ⟨rp, h⟩⟩
  | rem + 1, g, nodes, tail, hsum, hinv => by
    simp only [extractMissingSiblings, List.append_assoc, Pruned.walk]
    obtain ⟨parents, hasc, hmap, hinvP, hcovP⟩ :=
      pruned_ascend_sound T hsum nodes.length nodes
        (extractMissingSiblings T.dig rem (g + 1) (extractMissingLevel T.dig g (nodes.map (·.index))).2 ++ tail)
        (Nat.le_refl _) hinv
    rw [hasc]
    simp only [bind, Option.bind_some, ← hmap]
    obtain ⟨finNodes, hwalk, hinvF, hcovF⟩ :=
      pruned_walk_sound T rem (g + 1) parents tail (by omega) hinvP
    exact ⟨finNodes, hwalk, hinvF, fun q rp h => by
      obtain ⟨rp1, h1⟩ := hcovP q rp h
      exact hcovF q rp1 h1⟩

theorem list_lookup_of_mem_func {β : Type} (l : List (Nat × β)) (q : Nat) (v : β)
    (hex : ∃ w, (q, w) ∈ l) (hfun : ∀ x w, (x, w) ∈ l → x = q → w = v) :
    l.lookup q = some v := by
  induction l with
  | nil => rcases hex with ⟨_, h⟩; cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.lookup]
    by_cases hkq : (q == k) = true
    · have hk : k = q := (beq_iff_eq.mp hkq).symm
      subst hk
      simp only [beq_self_eq_true, Option.some.injEq]
      exact hfun k w List.mem_cons_self rfl
    · have hkq' : (q == k) = false := Bool.eq_false_iff.mpr hkq
      simp only [hkq']
      have hne : k ≠ q := fun heq => hkq (beq_iff_eq.mpr heq.symm)
      apply ih
      · rcases hex with ⟨w', hm⟩
        rcases List.mem_cons.mp hm with heq | htl
        · exact absurd (Prod.mk.inj heq).1.symm hne
        · exact ⟨w', htl⟩
      · intro x w' hm hxq
        exact hfun x w' (List.mem_cons_of_mem _ hm) hxq

theorem pruned_leaves_spec {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll)
    (queries : Array Nat) (pay : Nat → ByteArray)
    (hqIn : ∀ q ∈ queries.toList, q < 2 ^ ll ∧ T.inTree 0 q ∧ T.payload q = some (pay q)) :
    let openedRows : Array (Array (Array ByteArray)) := queries.map fun q => #[#[pay q]]
    let ql := queries.toList.zip (openedRows.toList.map (·.toList))
    let nodes := Pruned.leaves (whirMerkleHasherWith H leafDom) [{ width := 1, logHeight := ll }] ll ql
    nodes.map (·.index) = uniqueSortedIndices queries ∧
    NodeFrontierInv T 0 ll nodes ∧
    ∀ q ∈ queries.toList, (q, []) ∈ nodes.flatMap (·.below) := by
  intro openedRows ql nodes
  have hzip : ql = queries.toList.map fun q => (q, [#[pay q]]) := by
    simp only [ql, openedRows, Array.toList_map, List.map_map]
    induction queries.toList with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, Function.comp_apply, List.zip_cons_cons, ih]
  have hql_mem : ∀ p ∈ ql, p.1 ∈ queries.toList ∧ p.2 = [#[pay p.1]] := by
    intro p hp
    rw [hzip, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨hq, rfl⟩
  have hql_fst : ∀ q ∈ queries.toList, (q, [#[pay q]]) ∈ ql := by
    intro q hq; rw [hzip, List.mem_map]; exact ⟨q, hq, rfl⟩
  let leFn : (Nat × List (Array ByteArray)) → (Nat × List (Array ByteArray)) → Bool :=
    fun a b => decide (a.1 ≤ b.1)
  let asc := ql.mergeSort leFn
  let ded := asc.eraseRepsBy fun a b => a.1 == b.1
  have hpw_asc : (asc.map Prod.fst).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := leFn)
      (fun a b c h1 h2 => by simp [leFn] at h1 h2 ⊢; omega)
      (fun a b => by simp [leFn]; omega)
      ql
    simpa [List.pairwise_map, leFn, decide_eq_true_eq] using h
  have hperm := List.mergeSort_perm ql leFn
  obtain ⟨hded_pw, hded_sub, hded_cov⟩ := eraseRepsBy_map_spec Prod.fst asc hpw_asc
  have hnodes_map : nodes.map (·.index) = ded.map Prod.fst := by
    simp [nodes, Pruned.leaves, ded, asc, leFn, List.map_map, Function.comp_def]
  have huniq := uniqueSortedIndices_spec queries
  have hidx_eq : nodes.map (·.index) = uniqueSortedIndices queries := by
    rw [hnodes_map]
    apply list_eq_of_pairwise_lt_mem_iff hded_pw huniq.1
    intro q
    rw [huniq.2]
    constructor
    · intro hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact (hql_mem p (hperm.mem_iff.mp (hded_sub p hp))).1
    · intro hq
      obtain ⟨y, hy, hfy⟩ := hded_cov (q, [#[pay q]]) (hperm.mem_iff.mpr (hql_fst q hq))
      exact List.mem_map.mpr ⟨y, hy, hfy⟩
  refine ⟨hidx_eq, ⟨hidx_eq ▸ huniq.1, ?_⟩, ?_⟩
  · intro nd hnd
    simp only [nodes, Pruned.leaves, List.mem_map] at hnd
    rcases hnd with ⟨⟨q, rows⟩, hmem, rfl⟩
    have hmem_ql : (q, rows) ∈ ql := hperm.mem_iff.mp (hded_sub (q, rows) hmem)
    obtain ⟨hq_in, hrows⟩ := hql_mem (q, rows) hmem_ql
    obtain ⟨hqlt, hqTree, hqPay⟩ := hqIn q hq_in
    dsimp only at hrows; subst hrows
    have hgd : Merkle.groupDigest (whirMerkleHasherWith H leafDom)
        [{ width := 1, logHeight := ll }] [#[pay q]] ll = T.dig 0 q := by
      unfold Merkle.groupDigest Merkle.groupRows whirMerkleHasherWith
      simp only [↓reduceIte]
      exact (T.hleaf q (pay q) hqTree hqPay).symm
    refine ⟨hqTree, hqlt, hgd, ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hqlt, hqTree, by simp, rfl⟩
  · intro q hq
    obtain ⟨⟨q', rows'⟩, hmem, hfst⟩ := hded_cov (q, [#[pay q]]) (hperm.mem_iff.mpr (hql_fst q hq))
    dsimp only at hfst; subst hfst
    let nd0 : Pruned.Node ByteArray Digest64 :=
      { index := q', rows := rows',
        digest := Merkle.groupDigest (whirMerkleHasherWith H leafDom)
          [{ width := 1, logHeight := ll }] rows' ll,
        below := [(q', [])] }
    refine List.mem_flatMap.mpr ⟨nd0, ?_, List.mem_cons_self⟩
    exact List.mem_map.mpr ⟨(q', rows'), hmem, rfl⟩

/-- **Constructive `PrunedAuthTree` → `prunedMmcs.verifyMultiBatch` Soundness:**
From ANY `PrunedAuthTree H leafDom root ll` covering `queries`, the extracted missing siblings
make `(prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch` return `true`. -/
theorem prunedAuthTree_verifyMultiBatch {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll : Nat} (T : PrunedAuthTree H leafDom root ll)
    (queries : Array Nat) (pay : Nat → ByteArray)
    (hqIn : ∀ q ∈ queries.toList, q < 2 ^ ll ∧ T.inTree 0 q ∧ T.payload q = some (pay q)) :
    let openedRows : Array (Array (Array ByteArray)) := queries.map fun q => #[#[pay q]]
    let sibs : Array Digest64 :=
      (extractMissingSiblings T.dig ll 0 (uniqueSortedIndices queries)).toArray
    (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := ll }] queries openedRows ⟨sibs⟩ = true := by
  intro openedRows sibs
  have hleaves := pruned_leaves_spec T queries pay hqIn
  obtain ⟨hidx_eq, hinv0, hcov0⟩ := hleaves
  let hasher := whirMerkleHasherWith H leafDom
  let dims : Array Dimensions := #[{ width := 1, logHeight := ll }]
  let ql := queries.toList.zip (openedRows.toList.map (·.toList))
  let initNodes := Pruned.leaves hasher dims.toList ll ql
  have htop : Merkle.maxLogHeight dims.toList = ll := by simp [dims, Merkle.maxLogHeight]
  have hwalk0 := pruned_walk_sound T ll 0 initNodes [] (by omega) hinv0
  rw [List.append_nil, hidx_eq] at hwalk0
  obtain ⟨finNodes, hwalk, hinvF, hcovF⟩ := hwalk0
  let found := finNodes.flatMap (·.below)
  have hfound_lookup : ∀ q ∈ queries.toList,
      (found.lookup q).map List.reverse = some (authPathFrom T.dig ll 0 q) := by
    intro q hq
    have hex : ∃ rp, (q, rp) ∈ found := hcovF q [] (hcov0 q hq)
    have hrev : ∀ rp, (q, rp) ∈ found → rp.reverse = authPathFrom T.dig ll 0 q := by
      intro rp hrp
      rcases List.mem_flatMap.mp hrp with ⟨nd, hnd, hbel⟩
      exact (hinvF.2 nd hnd).2.2.2 (q, rp) hbel |>.2.2.2
    obtain ⟨rp0, hrp0⟩ := hex
    have hfun : ∀ x w, (x, w) ∈ found → x = q → w = (authPathFrom T.dig ll 0 q).reverse := by
      intro x w hmem hxq; subst hxq
      have h1 := hrev w hmem
      rw [← h1, List.reverse_reverse]
    have hlk := list_lookup_of_mem_func found q (authPathFrom T.dig ll 0 q).reverse
      ⟨rp0, hrp0⟩ hfun
    rw [hlk]; simp
  have hmapM : queries.mapM (fun index => (found.lookup index).map List.reverse) =
      some (queries.map fun q => authPathFrom T.dig ll 0 q) := by
    have hlist : ∀ (xs : List Nat),
        (∀ q ∈ xs, (found.lookup q).map List.reverse = some (authPathFrom T.dig ll 0 q)) →
        xs.mapM (fun index => (found.lookup index).map List.reverse) =
          some (xs.map fun q => authPathFrom T.dig ll 0 q) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a tl ih =>
        have ha := hxs a List.mem_cons_self
        have htl := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        simp only [List.mapM_cons, bind, ha, Option.bind_some, htl, pure, List.map_cons]
    have h1 := hlist queries.toList hfound_lookup
    rw [Array.mapM_eq_mapM_toList, h1]
    change some ((queries.toList.map fun q => authPathFrom T.dig ll 0 q).toArray) = _
    congr 1
    apply Array.toList_inj.mp
    simp [Array.toList_map]
  have hrestore : restorePaths hasher dims queries openedRows ⟨sibs⟩ =
      some (queries.map fun q => authPathFrom T.dig ll 0 q) := by
    unfold restorePaths
    have hnotEmpty : (dims.isEmpty || openedRows.size != queries.size) = false := by
      simp [dims, openedRows]
    simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, htop]
    have hsibEq : sibs.toList = extractMissingSiblings T.dig ll 0 (uniqueSortedIndices queries) := by
      simp [sibs]
    rw [hsibEq]
    rw [show Pruned.leaves hasher dims.toList ll
        (queries.toList.zip (openedRows.toList.map (·.toList))) = initNodes from rfl, hwalk]
    exact hmapM
  unfold prunedMmcs
  dsimp only
  rw [hrestore]
  unfold Merkle.verifyOpenings
  simp only [openedRows, Array.size_map, beq_self_eq_true, Bool.true_and, List.all_eq_true,
    List.mem_range]
  intro i hi
  have hi1 : queries[i]? = some queries[i] := Array.getElem?_eq_getElem hi
  have hi2 : (queries.map fun q => #[#[pay q]])[i]? = some #[#[pay queries[i]]] := by
    rw [Array.getElem?_eq_getElem (by simp; exact hi)]; simp
  have hi3 : (queries.map fun q => authPathFrom T.dig ll 0 q)[i]? =
      some (authPathFrom T.dig ll 0 queries[i]) := by
    rw [Array.getElem?_eq_getElem (by simp; exact hi)]; simp
  rw [hi1, hi2, hi3]
  dsimp only
  obtain ⟨hqlt, hqTree, hqPay⟩ := hqIn queries[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  unfold Merkle.verifyOpening
  have htop' : Merkle.maxLogHeight [{ width := 1, logHeight := ll }] = ll := by
    simp [Merkle.maxLogHeight]
  have hwm : Merkle.widthsMatch [{ width := 1, logHeight := ll }] [#[pay queries[i]]] = true := by
    simp [Merkle.widthsMatch]
  have hdsz : ((#[({ width := 1, logHeight := ll } : Dimensions)]).size != 0) = true := by simp
  change ((#[({ width := 1, logHeight := ll } : Dimensions)]).size != 0 &&
      Merkle.widthsMatch [{ width := 1, logHeight := ll }] [#[pay queries[i]]] &&
      (authPathFrom T.dig ll 0 queries[i]).length == Merkle.maxLogHeight [{ width := 1, logHeight := ll }] &&
      decide (queries[i] < 2 ^ Merkle.maxLogHeight [{ width := 1, logHeight := ll }]) &&
      Merkle.climb hasher [{ width := 1, logHeight := ll }] [#[pay queries[i]]]
        (Merkle.maxLogHeight [{ width := 1, logHeight := ll }]) queries[i]
        (Merkle.groupDigest hasher [{ width := 1, logHeight := ll }] [#[pay queries[i]]]
          (Merkle.maxLogHeight [{ width := 1, logHeight := ll }]))
        (authPathFrom T.dig ll 0 queries[i]) == root) = true
  simp only [htop', hdsz, hwm, Bool.true_and, authPathFrom_length, beq_self_eq_true,
    hqlt, decide_true, Bool.and_true]
  have hgd : Merkle.groupDigest hasher [{ width := 1, logHeight := ll }] [#[pay queries[i]]] ll =
      T.dig 0 queries[i] := by
    unfold Merkle.groupDigest Merkle.groupRows hasher whirMerkleHasherWith
    simp only [↓reduceIte]
    exact (T.hleaf queries[i] (pay queries[i]) hqTree hqPay).symm
  rw [hgd, whir_climb_authPath T [#[pay queries[i]]] ll 0 queries[i] (by omega) hqlt hqTree,
    beq_self_eq_true]

/-! ## 4. Back-Cursor ByteArray Framing & `readAndVerifyPrunedOpeningWith` Bridge -/

theorem byteArray_append_empty (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply ByteArray.ext; simp

theorem byteArray_extract_sub {bs a b : ByteArray} {lo hi : Nat}
    (hhi : hi ≤ bs.size) (hlo : lo + a.size + b.size = hi)
    (heq : bs.extract lo hi = a ++ b) :
    bs.extract (hi - b.size) hi = b ∧ bs.extract lo (hi - b.size) = a := by
  constructor
  · apply ByteArray.ext; apply Array.ext
    · change (bs.extract (hi - b.size) hi).size = b.size
      rw [ByteArray.size_extract]; omega
    · intro i hi1 hi2
      have hlt : i < b.size := hi2
      change (bs.extract (hi - b.size) hi)[i]'hi1 = b[i]'hlt
      rw [ByteArray.getElem_extract]
      have h1 := congrArg (fun x : ByteArray => x.data[a.size + i]?) heq
      have hlt1 : a.size + i < (bs.extract lo hi).data.size := by
        change a.size + i < (bs.extract lo hi).size; rw [ByteArray.size_extract]; omega
      have hlt2 : a.size + i < (a ++ b).data.size := by
        change a.size + i < (a ++ b).size; rw [ByteArray.size_append]; omega
      rw [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2] at h1
      have h2 : (bs.extract lo hi)[a.size + i]'hlt1 = (a ++ b)[a.size + i]'hlt2 := Option.some.inj h1
      rw [ByteArray.getElem_extract] at h2
      have h3 : (a ++ b)[a.size + i]'hlt2 = b[i]'hlt := by
        change (a ++ b).data[a.size + i]'hlt2 = b.data[i]'hlt
        simp [ByteArray.data_append, Array.getElem_append_right (Nat.le_add_right a.size i)]
      rw [h3] at h2
      have hidx : hi - b.size + i = lo + (a.size + i) := by omega
      simpa [hidx] using h2
  · apply ByteArray.ext; apply Array.ext
    · change (bs.extract lo (hi - b.size)).size = a.size
      rw [ByteArray.size_extract]; omega
    · intro i hi1 hi2
      have hlt : i < a.size := hi2
      change (bs.extract lo (hi - b.size))[i]'hi1 = a[i]'hlt
      rw [ByteArray.getElem_extract]
      have h1 := congrArg (fun x : ByteArray => x.data[i]?) heq
      have hlt1 : i < (bs.extract lo hi).data.size := by
        change i < (bs.extract lo hi).size; rw [ByteArray.size_extract]; omega
      have hlt2 : i < (a ++ b).data.size := by
        change i < (a ++ b).size; rw [ByteArray.size_append]; omega
      rw [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2] at h1
      have h2 : (bs.extract lo hi)[i]'hlt1 = (a ++ b)[i]'hlt2 := Option.some.inj h1
      rw [ByteArray.getElem_extract] at h2
      have h3 : (a ++ b)[i]'hlt2 = a[i]'hlt := by
        change (a ++ b).data[i]'hlt2 = a.data[i]'hlt
        simp [ByteArray.data_append, Array.getElem_append_left hlt]
      rw [h3] at h2
      exact h2

/-- Cursor `c` has exact suffix `suf` directly before `c.back` (and `c.front + suf.size ≤ c.back`). -/
def HasBackSuffix (c : TwoCursor) (suf : ByteArray) : Prop :=
  c.front + suf.size ≤ c.back ∧ c.back ≤ c.bytes.size ∧
  c.bytes.extract (c.back - suf.size) c.back = suf

theorem readBackBytes_of_hasBackSuffix {c : TwoCursor} {a b : ByteArray}
    (hsuf : HasBackSuffix c (a ++ b)) :
    c.readBackBytes b.size = some ({ c with back := c.back - b.size }, b) ∧
    HasBackSuffix { c with back := c.back - b.size } a := by
  rcases hsuf with ⟨hfb, hbc, hext⟩
  rw [ByteArray.size_append] at hfb hext
  have ⟨hb, ha⟩ := byteArray_extract_sub hbc (by omega) hext
  refine ⟨?_, ⟨by dsimp only; omega, by dsimp only; omega, by
    dsimp only
    simpa [show c.back - b.size - a.size = c.back - (a.size + b.size) by omega] using ha⟩⟩
  unfold TwoCursor.readBackBytes
  simp [show c.front + b.size ≤ c.back by omega, hbc, hb]

theorem pushU64LE_eq_pushWord64 (bs : ByteArray) (v : UInt64) :
    pushU64LE bs v = LittleEndian.pushWord64 bs v := by
  unfold pushU64LE LittleEndian.pushWord64
  have hmask : ∀ x : UInt64, (x &&& 0xFF).toUInt8 = x.toUInt8 := fun x => by
    apply UInt8.eq_of_toBitVec_eq
    ext i hi
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_and, BitVec.getElem_setWidth,
      BitVec.getLsbD_and]
    have hff : ((0xFF : UInt64).toBitVec).getLsbD i = true := by
      have : i < 8 := hi
      interval_cases i <;> decide
    rw [hff, Bool.and_true]
  simp only [hmask]

private theorem pushWord64_data (bs : ByteArray) (w : UInt64) :
    (LittleEndian.pushWord64 bs w).data =
      bs.data ++ #[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
        (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  apply Array.toList_inj.mp
  unfold LittleEndian.pushWord64
  simp [ByteArray.data_push]

private theorem pushWord64_size (bs : ByteArray) (w : UInt64) :
    (LittleEndian.pushWord64 bs w).size = bs.size + 8 := by
  change (LittleEndian.pushWord64 bs w).data.size = bs.data.size + 8
  rw [pushWord64_data, Array.size_append]
  rfl

private theorem u64_byte_shift_bit (w : UInt64) (s : Nat) (hs : s ≤ 56) (i : Nat) (hi : i < 64) :
    (((w >>> s.toUInt64).toUInt8.toUInt64 <<< s.toUInt64).toBitVec)[i] =
      if s ≤ i ∧ i < s + 8 then w.toBitVec[i] else false := by
  have hsn : s.toUInt64.toNat % 64 = s := by
    have h64 : s < 2 ^ 64 := by omega
    have hto : s.toUInt64.toNat = s := UInt64.toNat_ofNat_of_lt h64
    rw [hto, Nat.mod_eq_of_lt (by omega)]
  have hmod : (s.toUInt64.toBitVec % (64 : BitVec 64)).toNat = s := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec]
    simpa using hsn
  have h1 : (((w >>> s.toUInt64).toUInt8.toUInt64 <<< s.toUInt64).toBitVec)[i] =
      (decide (s ≤ i) && decide (i - s < 8) && w.toBitVec.getLsbD (s + (i - s))) := by
    rw [UInt64.toBitVec_shiftLeft]
    change (((w >>> s.toUInt64).toUInt8.toUInt64.toBitVec) <<<
      (s.toUInt64.toBitVec % (64 : BitVec 64)).toNat)[i] = _
    rw [hmod, BitVec.getElem_shiftLeft]
    by_cases hlt : i < s
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, show ¬(s ≤ i) by omega, decide_false]
    · have hge : s ≤ i := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hge, decide_true]
      rw [UInt8.toBitVec_toUInt64, BitVec.getElem_setWidth, UInt64.toBitVec_toUInt8,
        BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight]
      have hshr : (w.toBitVec >>> (s.toUInt64.toBitVec % (64 : BitVec 64))) = w.toBitVec >>> s := by
        change w.toBitVec >>> (s.toUInt64.toBitVec % (64 : BitVec 64)).toNat = w.toBitVec >>> s
        rw [hmod]
      rw [hshr, BitVec.getLsbD_ushiftRight]
  rw [h1]
  by_cases hge : s ≤ i
  · by_cases hlt : i < s + 8
    · simp only [hge, hlt, and_self, ↓reduceIte, decide_true, show i - s < 8 by omega,
        Bool.true_and, show s + (i - s) = i by omega, BitVec.getLsbD_eq_getElem hi]
    · simp [hge, hlt, show ¬(i - s < 8) by omega]
  · simp [hge]

theorem word64_pushWord64_at (bs : ByteArray) (w : UInt64) (tail : ByteArray) :
    LittleEndian.word64 (LittleEndian.pushWord64 bs w ++ tail) bs.size = w := by
  have hget : ∀ k < 8,
      LittleEndian.byteOrZero (LittleEndian.pushWord64 bs w ++ tail) (bs.size + k) =
        (w >>> (8 * k).toUInt64).toUInt8 := by
    intro k hk
    unfold LittleEndian.byteOrZero
    have hszP : (LittleEndian.pushWord64 bs w).size = bs.size + 8 := pushWord64_size bs w
    have hsz : (LittleEndian.pushWord64 bs w ++ tail).size = bs.size + 8 + tail.size := by
      rw [ByteArray.size_append, hszP]
    have hlt : bs.size + k < (LittleEndian.pushWord64 bs w ++ tail).size := by omega
    simp only [hlt, ↓reduceDIte]
    have hltP : bs.size + k < (LittleEndian.pushWord64 bs w).data.size := by
      change bs.size + k < (LittleEndian.pushWord64 bs w).size; omega
    have happ : (LittleEndian.pushWord64 bs w ++ tail).data[bs.size + k]'hlt =
        (LittleEndian.pushWord64 bs w).data[bs.size + k]'hltP := by
      simp [ByteArray.data_append, Array.getElem_append_left hltP]
    change (LittleEndian.pushWord64 bs w ++ tail).data[bs.size + k]'hlt = _
    rw [happ]
    have hidx : (LittleEndian.pushWord64 bs w).data[bs.size + k]? =
        some ((w >>> (8 * k).toUInt64).toUInt8) := by
      rw [pushWord64_data, show bs.size = bs.data.size from rfl,
        Array.getElem?_append_right (Nat.le_add_right bs.data.size k),
        Nat.add_sub_cancel_left]
      interval_cases k <;> rfl
    rw [Array.getElem?_eq_getElem hltP] at hidx
    exact Option.some.inj hidx
  unfold LittleEndian.word64
  have h0 := hget 0 (by omega); have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega); have h3 := hget 3 (by omega)
  have h4 := hget 4 (by omega); have h5 := hget 5 (by omega)
  have h6 := hget 6 (by omega); have h7 := hget 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, BitVec.getElem_or]
  have hb0 : (((w >>> (0 : UInt64)).toUInt8.toUInt64).toBitVec)[i] =
      if 0 ≤ i ∧ i < 8 then w.toBitVec[i] else false := by
    simpa using u64_byte_shift_bit w 0 (by omega) i hi
  have hb1 : (((w >>> (8 : UInt64)).toUInt8.toUInt64 <<< 8).toBitVec)[i] =
      if 8 ≤ i ∧ i < 16 then w.toBitVec[i] else false := u64_byte_shift_bit w 8 (by omega) i hi
  have hb2 : (((w >>> (16 : UInt64)).toUInt8.toUInt64 <<< 16).toBitVec)[i] =
      if 16 ≤ i ∧ i < 24 then w.toBitVec[i] else false := u64_byte_shift_bit w 16 (by omega) i hi
  have hb3 : (((w >>> (24 : UInt64)).toUInt8.toUInt64 <<< 24).toBitVec)[i] =
      if 24 ≤ i ∧ i < 32 then w.toBitVec[i] else false := u64_byte_shift_bit w 24 (by omega) i hi
  have hb4 : (((w >>> (32 : UInt64)).toUInt8.toUInt64 <<< 32).toBitVec)[i] =
      if 32 ≤ i ∧ i < 40 then w.toBitVec[i] else false := u64_byte_shift_bit w 32 (by omega) i hi
  have hb5 : (((w >>> (40 : UInt64)).toUInt8.toUInt64 <<< 40).toBitVec)[i] =
      if 40 ≤ i ∧ i < 48 then w.toBitVec[i] else false := u64_byte_shift_bit w 40 (by omega) i hi
  have hb6 : (((w >>> (48 : UInt64)).toUInt8.toUInt64 <<< 48).toBitVec)[i] =
      if 48 ≤ i ∧ i < 56 then w.toBitVec[i] else false := u64_byte_shift_bit w 48 (by omega) i hi
  have hb7 : (((w >>> (56 : UInt64)).toUInt8.toUInt64 <<< 56).toBitVec)[i] =
      if 56 ≤ i ∧ i < 64 then w.toBitVec[i] else false := u64_byte_shift_bit w 56 (by omega) i hi
  change ((((w >>> (0 : UInt64)).toUInt8.toUInt64).toBitVec)[i] ||
    (((w >>> (8 : UInt64)).toUInt8.toUInt64 <<< 8).toBitVec)[i] ||
    (((w >>> (16 : UInt64)).toUInt8.toUInt64 <<< 16).toBitVec)[i] ||
    (((w >>> (24 : UInt64)).toUInt8.toUInt64 <<< 24).toBitVec)[i] ||
    (((w >>> (32 : UInt64)).toUInt8.toUInt64 <<< 32).toBitVec)[i] ||
    (((w >>> (40 : UInt64)).toUInt8.toUInt64 <<< 40).toBitVec)[i] ||
    (((w >>> (48 : UInt64)).toUInt8.toUInt64 <<< 48).toBitVec)[i] ||
    (((w >>> (56 : UInt64)).toUInt8.toUInt64 <<< 56).toBitVec)[i]) = w.toBitVec[i]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have h0f : ∀ (P : Prop) [Decidable P], ¬P → (if P then w.toBitVec[i] else false) = false :=
    fun _ _ h => by simp only [h, ↓reduceIte]
  have h0t : ∀ (P : Prop) [Decidable P], P → (if P then w.toBitVec[i] else false) = w.toBitVec[i] :=
    fun _ _ h => by simp only [h, ↓reduceIte]
  by_cases c0 : i < 8
  · rw [h0t _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega),
      h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega)]; simp
  · by_cases c1 : i < 16
    · rw [h0f _ (by omega), h0t _ (by omega), h0f _ (by omega), h0f _ (by omega),
        h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega)]; simp
    · by_cases c2 : i < 24
      · rw [h0f _ (by omega), h0f _ (by omega), h0t _ (by omega), h0f _ (by omega),
          h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega)]; simp
      · by_cases c3 : i < 32
        · rw [h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0t _ (by omega),
            h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega)]; simp
        · by_cases c4 : i < 40
          · rw [h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega),
              h0t _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega)]; simp
          · by_cases c5 : i < 48
            · rw [h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega),
                h0f _ (by omega), h0t _ (by omega), h0f _ (by omega), h0f _ (by omega)]; simp
            · by_cases c6 : i < 56
              · rw [h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega),
                  h0f _ (by omega), h0f _ (by omega), h0t _ (by omega), h0f _ (by omega)]; simp
              · rw [h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0f _ (by omega),
                  h0f _ (by omega), h0f _ (by omega), h0f _ (by omega), h0t _ (by omega)]; simp

theorem pushDigest64_size (bs : ByteArray) (d : Digest64) :
    (pushDigest64 bs d).size = bs.size + 64 := by
  unfold pushDigest64
  simp only [pushU64LE_eq_pushWord64, pushWord64_size]

theorem digest64_ofBytes?_pushDigest64 (d : Digest64) :
    Digest64.ofBytes? (pushDigest64 ByteArray.empty d) = some d := by
  unfold Digest64.ofBytes?
  have hsz : (pushDigest64 ByteArray.empty d).size = 64 := by
    rw [pushDigest64_size]; rfl
  simp only [hsz, ↓reduceIte, Option.some.injEq]
  have hpack : ∀ (bs : ByteArray) (w : UInt64),
      LittleEndian.pushWord64 bs w = bs ++ LittleEndian.pushWord64 ByteArray.empty w := fun bs w => by
    apply ByteArray.ext
    rw [ByteArray.data_append, pushWord64_data, pushWord64_data]
    simp
  let b0 := LittleEndian.pushWord64 ByteArray.empty d.w0
  let b1 := LittleEndian.pushWord64 b0 d.w1
  let b2 := LittleEndian.pushWord64 b1 d.w2
  let b3 := LittleEndian.pushWord64 b2 d.w3
  let b4 := LittleEndian.pushWord64 b3 d.w4
  let b5 := LittleEndian.pushWord64 b4 d.w5
  let b6 := LittleEndian.pushWord64 b5 d.w6
  let b7 := LittleEndian.pushWord64 b6 d.w7
  have hbytes : pushDigest64 ByteArray.empty d = b7 := by
    simp [pushDigest64, pushU64LE_eq_pushWord64, b0, b1, b2, b3, b4, b5, b6, b7]
  rw [hbytes]
  have hs0 : b0.size = 8 := by simp [b0, pushWord64_size]
  have hs1 : b1.size = 16 := by simp [b1, pushWord64_size, hs0]
  have hs2 : b2.size = 24 := by simp [b2, pushWord64_size, hs1]
  have hs3 : b3.size = 32 := by simp [b3, pushWord64_size, hs2]
  have hs4 : b4.size = 40 := by simp [b4, pushWord64_size, hs3]
  have hs5 : b5.size = 48 := by simp [b5, pushWord64_size, hs4]
  have hs6 : b6.size = 56 := by simp [b6, pushWord64_size, hs5]
  have hrew : ∀ (k : Nat) (x : ByteArray) (w : UInt64) (t : ByteArray),
      x.size = k → b7 = LittleEndian.pushWord64 x w ++ t → LittleEndian.word64 b7 k = w := by
    intro k x w t hx hb; rw [hb, ← hx]; exact word64_pushWord64_at x w t
  have w7 : LittleEndian.word64 b7 56 = d.w7 :=
    hrew 56 b6 d.w7 ByteArray.empty hs6 (byteArray_append_empty _).symm
  have w6 : LittleEndian.word64 b7 48 = d.w6 :=
    hrew 48 b5 d.w6 (LittleEndian.pushWord64 ByteArray.empty d.w7) hs5 (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 b5 d.w6) d.w7 = _
      exact hpack _ d.w7)
  have w5 : LittleEndian.word64 b7 40 = d.w5 :=
    hrew 40 b4 d.w5 _ hs4 (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 b4 d.w5) d.w6) d.w7 = _
      rw [hpack _ d.w7, hpack _ d.w6, ByteArray.append_assoc])
  have w4 : LittleEndian.word64 b7 32 = d.w4 :=
    hrew 32 b3 d.w4 _ hs3 (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 b3 d.w4) d.w5) d.w6) d.w7 = _
      rw [hpack _ d.w7, hpack _ d.w6, hpack _ d.w5, ByteArray.append_assoc, ByteArray.append_assoc])
  have w3 : LittleEndian.word64 b7 24 = d.w3 :=
    hrew 24 b2 d.w3 _ hs2 (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 b2 d.w3) d.w4) d.w5) d.w6) d.w7 = _
      rw [hpack _ d.w7, hpack _ d.w6, hpack _ d.w5, hpack _ d.w4,
        ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc])
  have w2 : LittleEndian.word64 b7 16 = d.w2 :=
    hrew 16 b1 d.w2 _ hs1 (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 b1 d.w2) d.w3) d.w4) d.w5) d.w6) d.w7 = _
      rw [hpack _ d.w7, hpack _ d.w6, hpack _ d.w5, hpack _ d.w4, hpack _ d.w3,
        ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc])
  have w1 : LittleEndian.word64 b7 8 = d.w1 :=
    hrew 8 b0 d.w1 _ hs0 (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 b0 d.w1) d.w2) d.w3) d.w4) d.w5) d.w6) d.w7 = _
      rw [hpack _ d.w7, hpack _ d.w6, hpack _ d.w5, hpack _ d.w4, hpack _ d.w3, hpack _ d.w2,
        ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc,
        ByteArray.append_assoc, ByteArray.append_assoc])
  have w0 : LittleEndian.word64 b7 0 = d.w0 :=
    hrew 0 ByteArray.empty d.w0 _ rfl (by
      show LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 (LittleEndian.pushWord64 ByteArray.empty d.w0) d.w1) d.w2) d.w3) d.w4) d.w5) d.w6) d.w7 = _
      rw [hpack _ d.w7, hpack _ d.w6, hpack _ d.w5, hpack _ d.w4, hpack _ d.w3, hpack _ d.w2, hpack _ d.w1,
        ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc,
        ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc])
  cases d
  simp [w0, w1, w2, w3, w4, w5, w6, w7]

/-- Canonical back-cursor bytes for a transparent (`saltBytes = 0`) pruned binary Merkle opening:
`sibs.reverse` serialized as 64-byte LE digests, followed by `uniqueIdx.reverse` leaf payloads. -/
def encodePrunedSibsBack (sibs : List Digest64) : ByteArray :=
  match sibs with
  | [] => ByteArray.empty
  | d :: rest => encodePrunedSibsBack rest ++ pushDigest64 ByteArray.empty d

def encodePrunedPayloadsBack (uniqueIdx : List Nat) (pay : Nat → ByteArray) : ByteArray :=
  match uniqueIdx with
  | [] => ByteArray.empty
  | q :: rest => encodePrunedPayloadsBack rest pay ++ pay q

def encodePrunedOpeningBackBytes (uniqueIdx : List Nat) (pay : Nat → ByteArray)
    (sibs : List Digest64) : ByteArray :=
  encodePrunedSibsBack sibs ++ encodePrunedPayloadsBack uniqueIdx pay

theorem readBackDigest64_of_hasBackSuffix {c : TwoCursor} {a : ByteArray} {d : Digest64}
    (hsuf : HasBackSuffix c (a ++ pushDigest64 ByteArray.empty d)) :
    c.readBackDigest64 = some ({ c with back := c.back - 64 }, d) ∧
    HasBackSuffix { c with back := c.back - 64 } a := by
  have hsz : (pushDigest64 ByteArray.empty d).size = 64 := by rw [pushDigest64_size]; rfl
  obtain ⟨hread, hnext⟩ := readBackBytes_of_hasBackSuffix hsuf
  rw [hsz] at hread hnext
  refine ⟨?_, hnext⟩
  simp only [TwoCursor.readBackDigest64, hread, bind, Option.bind_some, digest64_ofBytes?_pushDigest64]

theorem lookupBytes_of_mem {entries : List (Nat × ByteArray)} {q : Nat} {pay : Nat → ByteArray}
    (hmem : ∃ v, (q, v) ∈ entries)
    (hfun : ∀ k v, (k, v) ∈ entries → v = pay k) :
    lookupBytes entries q = some (pay q) := by
  induction entries with
  | nil => rcases hmem with ⟨_, h⟩; cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold lookupBytes
    by_cases hkq : (k == q) = true
    · have hk : k = q := beq_iff_eq.mp hkq
      subst hk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      exact hfun k v List.mem_cons_self
    · have hkq' : (k == q) = false := Bool.eq_false_iff.mpr hkq
      simp only [hkq', Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ q := fun heq => hkq (beq_iff_eq.mpr heq)
      apply ih
      · rcases hmem with ⟨v', hm⟩
        rcases List.mem_cons.mp hm with heq | htl
        · exact absurd (Prod.mk.inj heq).1.symm hne
        · exact ⟨v', htl⟩
      · intro k' v' hm; exact hfun k' v' (List.mem_cons_of_mem _ hm)

/-- **Constructive Back-Cursor Soundness (`prunedAuthTree_readAndVerify`):**
Given any `PrunedAuthTree H leafDom root ll` covering non-empty `queries : Array Nat` with
constant-size payloads `∀ q ∈ queries.toList, (pay q).size = payloadBytes`, placing
`openingBytes := encodePrunedOpeningBackBytes (uniqueSortedIndices queries) pay sibs`
at the back cursor of `c` makes `readAndVerifyPrunedOpeningWith` accept and return
`({ c with back := c.back - openingBytes.size }, queries.map pay)`. -/
theorem prunedAuthTree_readAndVerify {H : WhirHashOracle} {leafDom : Blake2bDomain}
    {root : Digest64} {ll payloadBytes : Nat} (T : PrunedAuthTree H leafDom root ll)
    (c : TwoCursor) (queries : Array Nat) (pay : Nat → ByteArray)
    (hne : !queries.isEmpty = true)
    (hqIn : ∀ q ∈ queries.toList,
      q < 2 ^ ll ∧ T.inTree 0 q ∧ T.payload q = some (pay q) ∧ (pay q).size = payloadBytes) :
    let uniqueIdx := uniqueSortedIndices queries
    let sibs := extractMissingSiblings T.dig ll 0 uniqueIdx
    let openingBytes := encodePrunedOpeningBackBytes uniqueIdx pay sibs
    HasBackSuffix c openingBytes →
    readAndVerifyPrunedOpeningWith H c root ll queries payloadBytes 0 leafDom =
      some ({ c with back := c.back - openingBytes.size }, queries.map pay) := by
  intro uniqueIdx sibs openingBytes hsuf
  have huniq := uniqueSortedIndices_spec queries
  have hqAll : queries.all (· < 2 ^ ll) = true := by
    rw [Array.all_eq_true]
    intro i hi
    exact decide_eq_true (hqIn queries[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))).1
  have houter : ∀ {α : Type} (x : α) (f : ForInStep α → Option α),
      (some (ForInStep.yield x) >>= f) = f (ForInStep.yield x) := fun _ _ => rfl
  have hpayLoop : ∀ (xs : List Nat) (pre : ByteArray) (cur0 : TwoCursor)
      (le0 pe0 : List (Nat × ByteArray)),
      (∀ q ∈ xs, (pay q).size = payloadBytes) →
      HasBackSuffix cur0 (pre ++ encodePrunedPayloadsBack xs pay) →
      (forIn xs (cur0, le0, pe0) fun idx st => do
          let salt ← some ByteArray.empty
          let (c', payload) ← st.1.readBackBytes payloadBytes
          pure (ForInStep.yield (c', (idx, payload ++ salt) :: st.2.1, (idx, payload) :: st.2.2))) =
        some ({ cur0 with back := cur0.back - (encodePrunedPayloadsBack xs pay).size },
          xs.reverse.map (fun q => (q, pay q)) ++ le0,
          xs.reverse.map (fun q => (q, pay q)) ++ pe0) := by
    intro xs
    induction xs with
    | nil =>
      intro pre cur0 le0 pe0 _ _
      simp [encodePrunedPayloadsBack]
    | cons q rest ih =>
      intro pre cur0 le0 pe0 hsz hcur
      have hqsz : (pay q).size = payloadBytes := hsz q List.mem_cons_self
      simp only [encodePrunedPayloadsBack, ← ByteArray.append_assoc] at hcur
      obtain ⟨hread, hnext⟩ := readBackBytes_of_hasBackSuffix hcur
      rw [hqsz] at hread
      have hih := ih pre { cur0 with back := cur0.back - (pay q).size }
        ((q, pay q) :: le0) ((q, pay q) :: pe0)
        (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) hnext
      rw [List.forIn_cons]
      have hstep : (do
          let salt ← some ByteArray.empty
          let (c', payload) ← cur0.readBackBytes payloadBytes
          pure (ForInStep.yield (c', (q, payload ++ salt) :: le0, (q, payload) :: pe0))) =
        some (ForInStep.yield ({ cur0 with back := cur0.back - (pay q).size },
          (q, pay q) :: le0, (q, pay q) :: pe0)) := by
        simp only [hread, hqsz, bind, Option.bind_some, pure, byteArray_append_empty]
      rw [hstep, houter]
      dsimp only
      rw [hih]
      congr 1
      simp only [encodePrunedPayloadsBack, ByteArray.size_append, List.reverse_cons,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, Prod.mk.injEq, and_true]
      congr 1; omega
  have hsibLoop : ∀ (ss : List Digest64) (cur0 : TwoCursor) (acc : Array Digest64),
      HasBackSuffix cur0 (encodePrunedSibsBack ss) →
      (forIn (List.range ss.length) (cur0, acc) fun _ st => do
          let (c', sib) ← st.1.readBackDigest64
          pure (ForInStep.yield (c', st.2.push sib))) =
        some ({ cur0 with back := cur0.back - (encodePrunedSibsBack ss).size }, acc ++ ss.toArray) := by
    intro ss
    induction ss with
    | nil =>
      intro cur0 acc _
      simp [encodePrunedSibsBack]
    | cons d rest ih =>
      intro cur0 acc hcur
      simp only [encodePrunedSibsBack] at hcur
      obtain ⟨hread, hnext⟩ := readBackDigest64_of_hasBackSuffix hcur
      have hih := ih { cur0 with back := cur0.back - 64 } (acc.push d) hnext
      have hmap_forin : ∀ (l : List Nat) (init : TwoCursor × Array Digest64),
          forIn (l.map Nat.succ) init (fun _ st => do
            let (c', sib) ← st.1.readBackDigest64
            pure (ForInStep.yield (c', st.2.push sib))) =
          forIn l init (fun _ st => do
            let (c', sib) ← st.1.readBackDigest64
            pure (ForInStep.yield (c', st.2.push sib))) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons _ t iht =>
          intro init
          rw [List.map_cons, List.forIn_cons, List.forIn_cons]
          cases init.1.readBackDigest64 with
          | none => rfl
          | some p =>
            simp only [bind, Option.bind_some, pure]
            exact iht _
      rw [List.length_cons, List.range_succ_eq_map, List.forIn_cons]
      have hstep : (do
          let (c', sib) ← cur0.readBackDigest64
          pure (ForInStep.yield (c', acc.push sib))) =
        some (ForInStep.yield ({ cur0 with back := cur0.back - 64 }, acc.push d)) := by
        simp only [hread, bind, Option.bind_some, pure]
      rw [hstep, houter]
      dsimp only
      rw [hmap_forin, hih]
      congr 1
      simp only [encodePrunedSibsBack, ByteArray.size_append, pushDigest64_size,
        ByteArray.size_empty, Nat.zero_add, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · congr 1; omega
      · apply Array.toList_inj.mp
        simp
  have hlookupLoop : ∀ (qs : List Nat) (le pe : List (Nat × ByteArray))
      (oAcc : Array (Array (Array ByteArray))) (pAcc : Array ByteArray),
      (∀ q ∈ qs, lookupBytes le q = some (pay q) ∧ lookupBytes pe q = some (pay q)) →
      (forIn qs (oAcc, pAcc) fun q st => do
          let lb ← lookupBytes le q
          let pl ← lookupBytes pe q
          pure (ForInStep.yield (st.1.push #[#[lb]], st.2.push pl))) =
        some (oAcc ++ (qs.map fun q => #[#[pay q]]).toArray, pAcc ++ (qs.map pay).toArray) := by
    intro qs
    induction qs with
    | nil => intro _ _ _ _ _; simp
    | cons q rest ih =>
      intro le pe oAcc pAcc hlk
      obtain ⟨h1, h2⟩ := hlk q List.mem_cons_self
      rw [List.forIn_cons]
      have hstep : (do
          let lb ← lookupBytes le q
          let pl ← lookupBytes pe q
          pure (ForInStep.yield (oAcc.push #[#[lb]], pAcc.push pl))) =
        some (ForInStep.yield (oAcc.push #[#[pay q]], pAcc.push (pay q))) := by
        simp only [h1, h2, bind, Option.bind_some, pure]
      rw [hstep, houter]
      dsimp only
      rw [ih le pe (oAcc.push #[#[pay q]]) (pAcc.push (pay q))
        (fun x hx => hlk x (List.mem_cons_of_mem _ hx))]
      congr 1
      refine Prod.ext (Array.toList_inj.mp (by simp)) (Array.toList_inj.mp (by simp))
  have hpay_sz : ∀ q ∈ uniqueIdx, (pay q).size = payloadBytes := fun q hq =>
    (hqIn q (huniq.2 q |>.mp hq)).2.2.2
  have h1 := hpayLoop uniqueIdx (encodePrunedSibsBack sibs) c [] [] hpay_sz hsuf
  have hsuf1 : HasBackSuffix { c with back := c.back - (encodePrunedPayloadsBack uniqueIdx pay).size }
      (encodePrunedSibsBack sibs) := by
    rcases hsuf with ⟨hfb, hbc, hext⟩
    simp only [openingBytes, encodePrunedOpeningBackBytes, ByteArray.size_append] at hfb hext
    have ⟨_, ha⟩ := byteArray_extract_sub hbc (by omega) hext
    refine ⟨by dsimp only; omega, by dsimp only; omega, by
      dsimp only
      simpa [show c.back - (encodePrunedPayloadsBack uniqueIdx pay).size -
        (encodePrunedSibsBack sibs).size =
        c.back - ((encodePrunedSibsBack sibs).size + (encodePrunedPayloadsBack uniqueIdx pay).size) by omega] using ha⟩
  have h2 := hsibLoop sibs { c with back := c.back - (encodePrunedPayloadsBack uniqueIdx pay).size }
    (Array.mkEmpty sibs.length) hsuf1
  have hnumSibs : countMissingSiblings ll uniqueIdx = sibs.length :=
    (extractMissingSiblings_length T.dig ll 0 uniqueIdx).symm
  let entries := uniqueIdx.reverse.map fun q => (q, pay q)
  have hlk_all : ∀ q ∈ queries.toList,
      lookupBytes entries q = some (pay q) ∧ lookupBytes entries q = some (pay q) := by
    intro q hq
    have hqU : q ∈ uniqueIdx := (huniq.2 q).mpr hq
    have hres := lookupBytes_of_mem (entries := entries) (q := q) (pay := pay)
      ⟨pay q, List.mem_map.mpr ⟨q, List.mem_reverse.mpr hqU, rfl⟩⟩
      (fun k v hv => by rcases List.mem_map.mp hv with ⟨x, _, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl)
    exact ⟨hres, hres⟩
  have h3 := hlookupLoop queries.toList entries entries
    (Array.mkEmpty queries.size) (Array.mkEmpty queries.size) hlk_all
  have hverify := prunedAuthTree_verifyMultiBatch T queries pay
    (fun q hq => let h := hqIn q hq; ⟨h.1, h.2.1, h.2.2.1⟩)
  unfold readAndVerifyPrunedOpeningWith
  have hne' : queries.isEmpty = false := by simpa using hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte, hqAll, Bool.not_true,
    show ¬(0 > 0) by omega]
  -- Reduce the three `forIn` loops directly using `h1`, `h2`, `h3` without unfolding `prunedMmcs`:
  have h1' : (forIn uniqueIdx (c, ([] : List (Nat × ByteArray)), ([] : List (Nat × ByteArray)))
      fun idx r => do
        let salt ← some ByteArray.empty
        let (c', payload) ← r.1.readBackBytes payloadBytes
        pure (ForInStep.yield (c', (idx, payload ++ salt) :: r.2.1, (idx, payload) :: r.2.2))) =
      some ({ c with back := c.back - (encodePrunedPayloadsBack uniqueIdx pay).size },
        entries, entries) := by simpa [entries] using h1
  change (do
    let r1 ← forIn uniqueIdx (c, ([] : List (Nat × ByteArray)), ([] : List (Nat × ByteArray)))
      fun idx r => do
        let salt ← some ByteArray.empty
        let (c', payload) ← r.1.readBackBytes payloadBytes
        pure (ForInStep.yield (c', (idx, payload ++ salt) :: r.2.1, (idx, payload) :: r.2.2))
    let r2 ← forIn [0:countMissingSiblings ll uniqueIdx]
      (r1.1, (Array.mkEmpty (countMissingSiblings ll uniqueIdx) : Array Digest64))
      fun _ st => do
        let (c', sib) ← st.1.readBackDigest64
        pure (ForInStep.yield (c', st.2.push sib))
    let r3 ← forIn queries
      ((Array.mkEmpty queries.size : Array (Array (Array ByteArray))),
       (Array.mkEmpty queries.size : Array ByteArray))
      fun q st => do
        let lb ← lookupBytes r1.2.1 q
        let pl ← lookupBytes r1.2.2 q
        pure (ForInStep.yield (st.1.push #[#[lb]], st.2.push pl))
    if (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
        #[{ width := 1, logHeight := ll }] queries r3.1 ⟨r2.2⟩ then
      some (r2.1, r3.2)
    else none) = _
  rw [h1']
  change (do
    let r2 ← forIn [0:countMissingSiblings ll uniqueIdx]
      ({ c with back := c.back - (encodePrunedPayloadsBack uniqueIdx pay).size },
       (Array.mkEmpty (countMissingSiblings ll uniqueIdx) : Array Digest64))
      fun _ st => do
        let (c', sib) ← st.1.readBackDigest64
        pure (ForInStep.yield (c', st.2.push sib))
    let r3 ← forIn queries
      ((Array.mkEmpty queries.size : Array (Array (Array ByteArray))),
       (Array.mkEmpty queries.size : Array ByteArray))
      fun q st => do
        let lb ← lookupBytes entries q
        let pl ← lookupBytes entries q
        pure (ForInStep.yield (st.1.push #[#[lb]], st.2.push pl))
    if (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
        #[{ width := 1, logHeight := ll }] queries r3.1 ⟨r2.2⟩ then
      some (r2.1, r3.2)
    else none) = _
  rw [hnumSibs, Std.Legacy.Range.forIn_eq_forIn_range']
  have hrg : List.range' [0:sibs.length].start [0:sibs.length].size [0:sibs.length].step =
      List.range sibs.length := by
    have hsz : [0:sibs.length].size = sibs.length := by
      simp [Std.Legacy.Range.size]
    rw [show [0:sibs.length].start = 0 from rfl, hsz, show [0:sibs.length].step = 1 from rfl,
      ← List.range_eq_range']
  rw [hrg, h2]
  change (do
    let r3 ← forIn queries
      ((Array.mkEmpty queries.size : Array (Array (Array ByteArray))),
       (Array.mkEmpty queries.size : Array ByteArray))
      fun q st => do
        let lb ← lookupBytes entries q
        let pl ← lookupBytes entries q
        pure (ForInStep.yield (st.1.push #[#[lb]], st.2.push pl))
    if (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
        #[{ width := 1, logHeight := ll }] queries r3.1
        ⟨Array.mkEmpty sibs.length ++ sibs.toArray⟩ then
      some ({ c with back := c.back - (encodePrunedPayloadsBack uniqueIdx pay).size -
              (encodePrunedSibsBack sibs).size }, r3.2)
    else none) = _
  rw [← Array.forIn_toList, h3]
  change (if (prunedMmcs (whirMerkleHasherWith H leafDom)).verifyMultiBatch root
        #[{ width := 1, logHeight := ll }] queries
        (Array.mkEmpty queries.size ++ (queries.toList.map fun q => #[#[pay q]]).toArray)
        ⟨Array.mkEmpty sibs.length ++ sibs.toArray⟩ then
      some ({ c with back := c.back - (encodePrunedPayloadsBack uniqueIdx pay).size -
              (encodePrunedSibsBack sibs).size },
            Array.mkEmpty queries.size ++ (queries.toList.map pay).toArray)
    else none) = _
  have hemptyS : Array.mkEmpty sibs.length ++ sibs.toArray = sibs.toArray := by simp
  have ho_eq : Array.mkEmpty queries.size ++ (queries.toList.map fun q => #[#[pay q]]).toArray =
      queries.map fun q => #[#[pay q]] := Array.toList_inj.mp (by simp [Array.toList_map])
  have hp_eq : Array.mkEmpty queries.size ++ (queries.toList.map pay).toArray =
      queries.map pay := Array.toList_inj.mp (by simp [Array.toList_map])
  rw [hemptyS, ho_eq, hp_eq, hverify]
  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
  congr 1
  simp only [openingBytes, encodePrunedOpeningBackBytes, ByteArray.size_append]
  omega

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
