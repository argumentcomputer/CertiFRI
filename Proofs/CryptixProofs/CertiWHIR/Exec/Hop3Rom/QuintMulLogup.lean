import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Core

/-!
# `Hop 3` Milestone 2: `sub_quint_mul` & `O(g)` Prefix/Suffix `p4_lko` LogUp Equivalence (`QuintMulLogup`)

Certifies the quintic-over-quintic (`Ext5[Y]/(Y^5 - 3)`) polynomial arithmetic and LogUp
group-constraint kernel of `PROG_VERIFY_BATCH_V7`:

1. **Exact Basis-Table & Coordinate-Multiplication Equivalence (`quintMulSpec_eq_coordMul`):**
   Proves that the schoolbook `Ext5[Y]/(Y^5 - 3)` formula `quintMulSpec` (with non-residue `W = 3`)
   is **identically equal** to `Cryptix.CertiFRI.Stark.coordMul 5 (basisTable Goldilocks)`!
2. **Exact `O(g)` Prefix/Suffix `p4_lko` Equivalence (`p4LkoPrefixSuffix_eq_groupConstraint`):**
   Proves that the `O(g)` forward-prefix / backward-suffix optimization in `p4_lka_mloop` +
   `p4_lko_jloop` (`whir-prover/src/hop3_v7_aggr_air.rs:5103-5205`) is **identically equal** to
   the `O(g^2)` specification `Cryptix.CertiFRI.Stark.groupConstraint 5 (basisTable Goldilocks)`!
3. **Certified Micro-VM Hoare Proof (`exec_subQuintMul`, `197` instrs):**
   Proves that ANY accepting execution of `emitSubQuintMul` (`vm_stdlib.rs:207-278`) computes
   `quintMulSpec` into `MEM[addrOut .. addrOut + 5)`, is **in-place aliasing safe** (`addrOut`
   may equal `addrA` or `addrB` via `S0..S9` buffering), and preserves all memory outside
   `[addrOut .. addrOut + 5)` and `StdRam.S0..S15`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ## 1. Pure Algebra: `quintMulSpec` == `Logup.coordMul 5 (basisTable Goldilocks)` -/

/-- Exact schoolbook product in `GoldilocksExt5[Y]/(Y^5 - 3)` matching `sub_quint_mul`. -/
def quintMulSpec (a b : Fin 5 → GoldilocksExt5) (k : Fin 5) : GoldilocksExt5 :=
  let w3 := GoldilocksExt5.embed (Goldilocks.ofNat 3)
  match k.val with
  | 0 => a 0 * b 0 + w3 * (a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1)
  | 1 => (a 0 * b 1 + a 1 * b 0) + w3 * (a 2 * b 4 + a 3 * b 3 + a 4 * b 2)
  | 2 => (a 0 * b 2 + a 1 * b 1 + a 2 * b 0) + w3 * (a 3 * b 4 + a 4 * b 3)
  | 3 => (a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0) + w3 * (a 4 * b 4)
  | _ => a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0

private theorem gl_mul_zero_qm (a : Goldilocks) : a.mul Goldilocks.zero = Goldilocks.zero :=
  toZMod_injective (by simp [gl_toZMod_mul, gl_toZMod_zero])

private theorem gl_mul_one_qm (a : Goldilocks) : a.mul Goldilocks.one = a :=
  toZMod_injective (by simp [gl_toZMod_mul, gl_toZMod_one])

private theorem basisElem_eq (i : Fin 5) :
    basisElem Goldilocks (EF := GoldilocksExt5) i.val =
      match i.val with
      | 0 => ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      | 1 => ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      | 2 => ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩
      | 3 => ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.one, Goldilocks.zero⟩
      | _ => ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.one⟩ := by
  fin_cases i <;> rfl

private theorem basisElem_mul_toBasis (i j : Fin 5) :
    ExtensionOps.toBasis (F := Goldilocks)
      (basisElem Goldilocks (EF := GoldilocksExt5) i.val * basisElem Goldilocks (EF := GoldilocksExt5) j.val) =
      Array.ofFn (n := 5) fun k =>
        if i.val + j.val = k.val then Goldilocks.one
        else if i.val + j.val = k.val + 5 then Goldilocks.ofNat 3
        else Goldilocks.zero := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem getD_eq_getElem_qm {α : Type*} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i]'h := by
  simp only [Array.getD, h, ↓reduceDIte]; rfl

/-- Exact closed form of every entry of `Logup.basisTable Goldilocks` (`5 × 5 × 5` structure
constants of `Goldilocks[X]/(X^5 - 3)`). -/
theorem basisTable_goldilocks_getD (i j k : Fin 5) :
    (basisTable Goldilocks (EF := GoldilocksExt5)).getD ((i.val * 5 + j.val) * 5 + k.val) 0 =
      if i.val + j.val = k.val then GoldilocksExt5.one
      else if i.val + j.val = k.val + 5 then GoldilocksExt5.embed (Goldilocks.ofNat 3)
      else GoldilocksExt5.zero := by
  have hlt : (i.val * 5 + j.val) * 5 + k.val < 5 * 5 * 5 := by omega
  have hdiv1 : ((i.val * 5 + j.val) * 5 + k.val) / (5 * 5) = i.val := by omega
  have hdiv2 : ((i.val * 5 + j.val) * 5 + k.val) / 5 % 5 = j.val := by omega
  have hmod : ((i.val * 5 + j.val) * 5 + k.val) % 5 = k.val := by omega
  unfold basisTable
  rw [getD_eq_getElem_qm _ _ _ (by simp only [ExtensionOps.degree, Array.size_ofFn]; exact hlt)]
  simp only [ExtensionOps.degree, Array.getElem_ofFn, hdiv1, hdiv2, hmod, basisElem_mul_toBasis i j]
  rw [getD_eq_getElem_qm _ _ _ (by simp only [Array.size_ofFn]; exact k.isLt)]
  simp only [Array.getElem_ofFn]
  split_ifs <;> rfl

private theorem sumRange5 (f : Nat → GoldilocksExt5) :
    sumRange 5 f = ((((GoldilocksExt5.zero + f 0) + f 1) + f 2) + f 3) + f 4 := by
  unfold sumRange
  rfl

private theorem ext5_toModel_add (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a + b) = GoldilocksExt5.toModel a + GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_add a b

private theorem ext5_toModel_sub (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a - b) = GoldilocksExt5.toModel a - GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_sub a b

private theorem ext5_toModel_mul (a b : GoldilocksExt5) :
    GoldilocksExt5.toModel (a * b) = GoldilocksExt5.toModel a * GoldilocksExt5.toModel b :=
  GoldilocksExt5.toModel_mul a b

private theorem ext5_toModel_zero :
    GoldilocksExt5.toModel GoldilocksExt5.zero = (0 : Fp5Model) := rfl

private theorem ext5_toModel_one :
    GoldilocksExt5.toModel GoldilocksExt5.one = (1 : Fp5Model) := rfl

private theorem basisTable_gl_val (i j k : Nat) (hi : i < 5) (hj : j < 5) (hk : k < 5) :
    (basisTable Goldilocks (EF := GoldilocksExt5)).getD ((i * 5 + j) * 5 + k) 0 =
      if i + j = k then GoldilocksExt5.one
      else if i + j = k + 5 then GoldilocksExt5.embed (Goldilocks.ofNat 3)
      else GoldilocksExt5.zero :=
  basisTable_goldilocks_getD ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩

private theorem fin5_val0 : ((0 : Fin 5) : Nat) = 0 := rfl
private theorem fin5_val1 : ((1 : Fin 5) : Nat) = 1 := rfl
private theorem fin5_val2 : ((2 : Fin 5) : Nat) = 2 := rfl
private theorem fin5_val3 : ((3 : Fin 5) : Nat) = 3 := rfl
private theorem fin5_val4 : ((4 : Fin 5) : Nat) = 4 := rfl

private theorem quintMulSpec_eq_coordMul_at (a b : Array GoldilocksExt5) (kf : Fin 5) :
    sumRange 5 (fun i => sumRange 5 (fun j =>
      a.getD i 0 * b.getD j 0 * (basisTable Goldilocks).getD ((i * 5 + j) * 5 + kf.val) 0)) =
      quintMulSpec (fun i => a.getD i.val 0) (fun i => b.getD i.val 0) kf := by
  apply toModel_injective
  have hbt := fun (i j : Nat) (hi : i < 5) (hj : j < 5) => basisTable_gl_val i j kf.val hi hj kf.isLt
  simp only [sumRange5,
    hbt 0 0 (by decide) (by decide), hbt 0 1 (by decide) (by decide), hbt 0 2 (by decide) (by decide), hbt 0 3 (by decide) (by decide), hbt 0 4 (by decide) (by decide),
    hbt 1 0 (by decide) (by decide), hbt 1 1 (by decide) (by decide), hbt 1 2 (by decide) (by decide), hbt 1 3 (by decide) (by decide), hbt 1 4 (by decide) (by decide),
    hbt 2 0 (by decide) (by decide), hbt 2 1 (by decide) (by decide), hbt 2 2 (by decide) (by decide), hbt 2 3 (by decide) (by decide), hbt 2 4 (by decide) (by decide),
    hbt 3 0 (by decide) (by decide), hbt 3 1 (by decide) (by decide), hbt 3 2 (by decide) (by decide), hbt 3 3 (by decide) (by decide), hbt 3 4 (by decide) (by decide),
    hbt 4 0 (by decide) (by decide), hbt 4 1 (by decide) (by decide), hbt 4 2 (by decide) (by decide), hbt 4 3 (by decide) (by decide), hbt 4 4 (by decide) (by decide)]
  clear hbt
  fin_cases kf <;>
    (simp only [quintMulSpec, fin5_val0, fin5_val1, fin5_val2, fin5_val3, fin5_val4,
      Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff,
      ↓reduceIte, ext5_toModel_add, ext5_toModel_mul, ext5_toModel_zero, ext5_toModel_one];
     ring)

/-- **Exact Algebraic Equivalence (`sub_quint_mul` == `Logup.coordMul 5 (basisTable Goldilocks)`):**
For ANY two 5-element arrays `a, b : Array GoldilocksExt5`, `Logup.coordMul 5 (basisTable Goldilocks) a b`
is **identically equal** to `Array.ofFn (quintMulSpec (fun i => a.getD i.val 0) (fun i => b.getD i.val 0))`! -/
theorem quintMulSpec_eq_coordMul (a b : Array GoldilocksExt5) :
    coordMul 5 (basisTable Goldilocks) a b =
      Array.ofFn (n := 5) (quintMulSpec (fun i => a.getD i.val 0) (fun i => b.getD i.val 0)) := by
  apply Array.ext
  · simp [coordMul]
  · intro k hk1 _
    have hk5 : k < 5 := by simpa [coordMul] using hk1
    simp only [coordMul, Array.getElem_ofFn]
    exact quintMulSpec_eq_coordMul_at a b ⟨k, hk5⟩

/-! ## 2. Commutative Monoid Laws & `O(g)` Prefix/Suffix `p4_lko` == `Logup.groupConstraint` -/

private theorem coordMul_size (a b : Array GoldilocksExt5) :
    (coordMul 5 (basisTable Goldilocks) a b).size = 5 := by
  simp [coordMul]

private theorem coordOne_size : (coordOne (EF := GoldilocksExt5) 5).size = 5 := by
  simp [coordOne]

private theorem coordMul_getD (a b : Array GoldilocksExt5) (k : Fin 5) :
    (coordMul 5 (basisTable Goldilocks) a b).getD k.val 0 =
      quintMulSpec (fun i => a.getD i.val 0) (fun i => b.getD i.val 0) k := by
  rw [quintMulSpec_eq_coordMul]
  simp [Array.getD, k.isLt]

private theorem coordOne_getD (k : Fin 5) :
    (coordOne (EF := GoldilocksExt5) 5).getD k.val 0 =
      if k.val = 0 then GoldilocksExt5.one else GoldilocksExt5.zero := by
  simp [coordOne, Array.getD, k.isLt]; rfl

private theorem quintMulSpec_comm (a b : Fin 5 → GoldilocksExt5) (kf : Fin 5) :
    quintMulSpec a b kf = quintMulSpec b a kf := by
  apply toModel_injective
  fin_cases kf <;> (simp only [quintMulSpec, ext5_toModel_add, ext5_toModel_mul]; ring)

theorem coordMul_comm (a b : Array GoldilocksExt5) :
    coordMul 5 (basisTable Goldilocks) a b = coordMul 5 (basisTable Goldilocks) b a := by
  apply Array.ext
  · simp [coordMul]
  · intro k hk _
    have hk5 : k < 5 := by simpa [coordMul] using hk
    have h1 := coordMul_getD a b ⟨k, hk5⟩
    have h2 := coordMul_getD b a ⟨k, hk5⟩
    rw [getD_eq_getElem_qm _ _ _ (by rw [coordMul_size]; exact hk5)] at h1 h2
    rw [h1, h2]
    exact quintMulSpec_comm _ _ ⟨k, hk5⟩

private theorem quintMulSpec_assoc_at (a b c : Array GoldilocksExt5) (kf : Fin 5) :
    quintMulSpec (fun i => (coordMul 5 (basisTable Goldilocks) a b).getD i.val 0) (fun i => c.getD i.val 0) kf =
      quintMulSpec (fun i => a.getD i.val 0) (fun i => (coordMul 5 (basisTable Goldilocks) b c).getD i.val 0) kf := by
  apply toModel_injective
  fin_cases kf <;>
    (simp only [quintMulSpec, coordMul_getD];
     simp only [fin5_val0, fin5_val1, fin5_val2, fin5_val3, fin5_val4,
      ext5_toModel_add, ext5_toModel_mul]; ring)

theorem coordMul_assoc (a b c : Array GoldilocksExt5) :
    coordMul 5 (basisTable Goldilocks) (coordMul 5 (basisTable Goldilocks) a b) c =
      coordMul 5 (basisTable Goldilocks) a (coordMul 5 (basisTable Goldilocks) b c) := by
  apply Array.ext
  · simp [coordMul]
  · intro k hk _
    have hk5 : k < 5 := by simpa [coordMul] using hk
    have h1 := coordMul_getD (coordMul 5 (basisTable Goldilocks) a b) c ⟨k, hk5⟩
    have h2 := coordMul_getD a (coordMul 5 (basisTable Goldilocks) b c) ⟨k, hk5⟩
    rw [getD_eq_getElem_qm _ _ _ (by rw [coordMul_size]; exact hk5)] at h1 h2
    rw [h1, h2]
    exact quintMulSpec_assoc_at a b c ⟨k, hk5⟩

private theorem quintMulSpec_one_left_at (a : Array GoldilocksExt5) (kf : Fin 5) :
    quintMulSpec (fun i => (coordOne 5).getD i.val 0) (fun i => a.getD i.val 0) kf = a.getD kf.val 0 := by
  apply toModel_injective
  fin_cases kf <;>
    (simp only [quintMulSpec, coordOne_getD];
     simp only [fin5_val0, fin5_val1, fin5_val2, fin5_val3, fin5_val4,
      ↓reduceIte, Nat.reduceEqDiff, ext5_toModel_add, ext5_toModel_mul,
      ext5_toModel_zero, ext5_toModel_one]; ring)

theorem coordMul_one_left (a : Array GoldilocksExt5) (ha : a.size = 5) :
    coordMul 5 (basisTable Goldilocks) (coordOne 5) a = a := by
  apply Array.ext
  · simp [coordMul, ha]
  · intro k hk _
    have hk5 : k < 5 := by simpa [coordMul] using hk
    have h1 := coordMul_getD (coordOne 5) a ⟨k, hk5⟩
    rw [getD_eq_getElem_qm _ _ _ (by rw [coordMul_size]; exact hk5)] at h1
    rw [h1, quintMulSpec_one_left_at a ⟨k, hk5⟩, getD_eq_getElem_qm _ _ _ (by omega)]

theorem coordMul_one_right (a : Array GoldilocksExt5) (ha : a.size = 5) :
    coordMul 5 (basisTable Goldilocks) a (coordOne 5) = a := by
  rw [coordMul_comm, coordMul_one_left a ha]

/-- Forward prefix products `pref 0 = 1`, `pref (i + 1) = pref i * msgs[i]` (`p4_lka_mloop`). -/
def p4LkoPref (msgs : Array (Array GoldilocksExt5)) : Nat → Array GoldilocksExt5
  | 0     => coordOne 5
  | i + 1 => coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs i) (msgs.getD i #[])

/-- Backward suffix products `suff i = ∏_{r = i}^{g - 1} msgs[r]` (in right-to-left order). -/
def p4LkoSuff (msgs : Array (Array GoldilocksExt5)) (rem : Nat) : Array GoldilocksExt5 :=
  match _ : msgs.size - rem with
  | 0     => coordOne 5
  | _ + 1 => coordMul 5 (basisTable Goldilocks) (p4LkoSuff msgs (rem + 1)) (msgs.getD rem #[])
termination_by msgs.size - rem
decreasing_by omega

private theorem p4LkoSuff_ge (msgs : Array (Array GoldilocksExt5)) {rem : Nat} (h : msgs.size ≤ rem) :
    p4LkoSuff msgs rem = coordOne 5 := by
  unfold p4LkoSuff; split <;> [rfl; omega]

private theorem p4LkoSuff_lt (msgs : Array (Array GoldilocksExt5)) {rem : Nat} (h : rem < msgs.size) :
    p4LkoSuff msgs rem = coordMul 5 (basisTable Goldilocks) (p4LkoSuff msgs (rem + 1)) (msgs.getD rem #[]) := by
  conv => lhs; unfold p4LkoSuff
  split <;> [omega; rfl]

private theorem p4LkoSuff_size (msgs : Array (Array GoldilocksExt5)) (rem : Nat) :
    (p4LkoSuff msgs rem).size = 5 := by
  by_cases h : rem < msgs.size
  · rw [p4LkoSuff_lt msgs h]; exact coordMul_size _ _
  · rw [p4LkoSuff_ge msgs (by omega)]; exact coordOne_size

/-- Exact backward suffix loop `p4_lko_jloop` (`hop3_v7_aggr_air.rs:5146-5205`). -/
def p4LkoBackLoop (msgs : Array (Array GoldilocksExt5)) (mults : Array GoldilocksExt5) :
    Nat → Array GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5
  | 0, gc, _ => gc
  | rem + 1, gc, suff =>
    let others := coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs rem) suff
    let m := mults.getD rem 0
    let gc' := Array.ofFn (n := 5) fun k => gc.getD k.val 0 - others.getD k.val 0 * m
    let suff' := coordMul 5 (basisTable Goldilocks) suff (msgs.getD rem #[])
    p4LkoBackLoop msgs mults rem gc' suff'

/-- Complete `O(g)` prefix/suffix algorithm executed by `p4_lka_mloop` + `p4_lko_jloop`. -/
def p4LkoPrefixSuffix (msgs : Array (Array GoldilocksExt5))
    (mults diff : Array GoldilocksExt5) : Array GoldilocksExt5 :=
  let gc0 := coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs msgs.size) diff
  p4LkoBackLoop msgs mults msgs.size gc0 (coordOne 5)

private theorem p4LkoPref_size (msgs : Array (Array GoldilocksExt5)) (i : Nat) :
    (p4LkoPref msgs i).size = 5 := by
  cases i <;> simp [p4LkoPref, coordOne_size, coordMul_size]

private theorem p4LkoPref_eq_foldl (msgs : Array (Array GoldilocksExt5)) (n : Nat) (hn : n ≤ msgs.size) :
    p4LkoPref msgs n = (msgs.toList.take n).foldl (coordMul 5 (basisTable Goldilocks)) (coordOne 5) := by
  induction n with
  | zero => simp [p4LkoPref]
  | succ n ih =>
    have htk : msgs.toList.take (n + 1) = msgs.toList.take n ++ [msgs[n]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; rfl
    have hgd : msgs.getD n #[] = msgs[n]'(by omega) := by simp [Array.getD, show n < msgs.size by omega]
    simp only [p4LkoPref, htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hgd, ih (by omega)]

private theorem p4LkoPref_all (msgs : Array (Array GoldilocksExt5)) :
    p4LkoPref msgs msgs.size = msgs.foldl (coordMul 5 (basisTable Goldilocks)) (coordOne 5) := by
  rw [p4LkoPref_eq_foldl msgs msgs.size (le_refl _), List.take_of_length_le (by simp), ← Array.foldl_toList]

private theorem foldl_coordMul_shift (xs : List Nat) (f : Nat → Array GoldilocksExt5)
    (init : Array GoldilocksExt5) (hinit : init.size = 5) :
    xs.foldl (fun acc i => coordMul 5 (basisTable Goldilocks) acc (f i)) init =
      coordMul 5 (basisTable Goldilocks) init
        (xs.foldl (fun acc i => coordMul 5 (basisTable Goldilocks) acc (f i)) (coordOne 5)) := by
  induction xs generalizing init with
  | nil => simp [coordMul_one_right init hinit]
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (coordMul 5 (basisTable Goldilocks) init (f a)) (coordMul_size _ _),
        ih (coordMul 5 (basisTable Goldilocks) (coordOne 5) (f a)) (coordMul_size _ _)]
    have h1 : coordMul 5 (basisTable Goldilocks) init (coordMul 5 (basisTable Goldilocks) (coordOne 5) (f a)) =
        coordMul 5 (basisTable Goldilocks) init (f a) := by
      rw [← coordMul_assoc, coordMul_one_right init hinit]
    rw [← coordMul_assoc, h1]

private theorem prodExcept_eq_pref_mul_suff (msgs : Array (Array GoldilocksExt5))
    (j : Nat) (hj : j < msgs.size) :
    (List.range msgs.size).foldl
      (fun product i => if i = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD i #[]))
      (coordOne 5) =
      coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs j) (p4LkoSuff msgs (j + 1)) := by
  have hsplit : List.range msgs.size =
      List.range j ++ [j] ++ (List.range (msgs.size - (j + 1))).map (fun t => j + 1 + t) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases h1 : i < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
      · by_cases h2 : i = j
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [↓reduceIte]
  have hPref : (List.range j).foldl
      (fun product i => if i = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD i #[]))
      (coordOne 5) = p4LkoPref msgs j := by
    have hEq : ∀ m ≤ j,
        (List.range m).foldl
          (fun product i => if i = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD i #[]))
          (coordOne 5) = p4LkoPref msgs m := by
      intro m hm
      induction m with
      | zero => simp [p4LkoPref]
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [show m ≠ j by omega, ↓reduceIte, ih (by omega)]; rfl
    exact hEq j (le_refl _)
  rw [hPref]
  have hTail : ∀ (d : Nat) (init : Array GoldilocksExt5), init.size = 5 → j + 1 + d ≤ msgs.size →
      ((List.range d).map (fun t => j + 1 + t)).foldl
        (fun product i => if i = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD i #[]))
        init =
      coordMul 5 (basisTable Goldilocks) init
        ((List.range d).foldl
          (fun acc t => coordMul 5 (basisTable Goldilocks) acc (msgs.getD (j + 1 + t) #[]))
          (coordOne 5)) := by
    intro d init hinit _
    rw [List.foldl_map]
    have hNoEq : ∀ t ∈ List.range d, j + 1 + t ≠ j := fun t _ => by omega
    have hSimp : (List.range d).foldl
        (fun product t => if j + 1 + t = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD (j + 1 + t) #[]))
        init =
        (List.range d).foldl (fun acc t => coordMul 5 (basisTable Goldilocks) acc (msgs.getD (j + 1 + t) #[])) init := by
      have hGen : ∀ (l : List Nat) (acc : Array GoldilocksExt5), (∀ t ∈ l, j + 1 + t ≠ j) →
          l.foldl (fun product t => if j + 1 + t = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD (j + 1 + t) #[])) acc =
          l.foldl (fun acc t => coordMul 5 (basisTable Goldilocks) acc (msgs.getD (j + 1 + t) #[])) acc := by
        intro l
        induction l with
        | nil => intro acc _; rfl
        | cons a r ih =>
          intro acc hl
          simp only [List.foldl_cons, hl a (List.mem_cons_self ..), ↓reduceIte]
          exact ih _ (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      exact hGen (List.range d) init hNoEq
    rw [hSimp]
    exact foldl_coordMul_shift (List.range d) (fun t => msgs.getD (j + 1 + t) #[]) init hinit
  rw [hTail (msgs.size - (j + 1)) (p4LkoPref msgs j) (p4LkoPref_size msgs j) (by omega)]
  congr 1
  -- Show `(List.range (msgs.size - r)).foldl ...` equals `p4LkoSuff msgs r` for all `r ≤ msgs.size`:
  have hSuffEq : ∀ d r, r + d = msgs.size →
      (List.range d).foldl (fun acc t => coordMul 5 (basisTable Goldilocks) acc (msgs.getD (r + t) #[])) (coordOne 5) =
      p4LkoSuff msgs r := by
    intro d
    induction d with
    | zero =>
      intro r hr
      rw [p4LkoSuff_ge msgs (by omega)]; rfl
    | succ d ih =>
      intro r hr
      rw [p4LkoSuff_lt msgs (by omega)]
      have hRange : List.range (d + 1) = 0 :: (List.range d).map (· + 1) := List.range_succ_eq_map
      rw [hRange, List.foldl_cons, Nat.add_zero, List.foldl_map]
      have hShift := foldl_coordMul_shift (List.range d) (fun t => msgs.getD (r + (t + 1)) #[])
        (coordMul 5 (basisTable Goldilocks) (coordOne 5) (msgs.getD r #[])) (coordMul_size _ _)
      rw [hShift]
      have hArgEq : (fun acc t => coordMul 5 (basisTable Goldilocks) acc (msgs.getD (r + (t + 1)) #[])) =
          (fun acc t => coordMul 5 (basisTable Goldilocks) acc (msgs.getD (r + 1 + t) #[])) := by
        funext acc t; rw [show r + (t + 1) = r + 1 + t by omega]
      rw [hArgEq, ih (r + 1) (by omega), coordMul_comm, ← coordMul_assoc,
          coordMul_one_right (p4LkoSuff msgs (r + 1)) (p4LkoSuff_size msgs (r + 1))]
  exact hSuffEq (msgs.size - (j + 1)) (j + 1) (by omega)

/-- **Exact `O(g)` Prefix/Suffix `p4_lko` Equivalence (`p4LkoPrefixSuffix_eq_groupConstraint`):**
Unconditionally proves that the `O(g)` prefix/suffix algorithm executed by `p4_lka_mloop` +
`p4_lko_jloop` produces the **EXACT same 5-element `Ext5` vector** as
`Cryptix.CertiFRI.Stark.groupConstraint 5 (basisTable Goldilocks) msgs mults diff`! -/
theorem p4LkoPrefixSuffix_eq_groupConstraint (msgs : Array (Array GoldilocksExt5))
    (mults diff : Array GoldilocksExt5) :
    p4LkoPrefixSuffix msgs mults diff =
      groupConstraint 5 (basisTable Goldilocks) msgs mults diff := by
  unfold p4LkoPrefixSuffix groupConstraint
  rw [p4LkoPref_all msgs]
  set gc0 := coordMul 5 (basisTable Goldilocks)
    (msgs.foldl (coordMul 5 (basisTable Goldilocks)) (coordOne 5)) diff
  have hgc0Sz : gc0.size = 5 := coordMul_size _ _
  -- Coordinate-wise closed form for BOTH the backward loop and the forward `groupConstraint` loop:
  have hBack : ∀ rem (hrem : rem ≤ msgs.size) (gc : Array GoldilocksExt5), gc.size = 5 →
      ∀ k : Fin 5,
        GoldilocksExt5.toModel ((p4LkoBackLoop msgs mults rem gc (p4LkoSuff msgs rem)).getD k.val 0) =
          GoldilocksExt5.toModel (gc.getD k.val 0) -
          ((List.range rem).map fun j =>
            GoldilocksExt5.toModel ((coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs j) (p4LkoSuff msgs (j + 1))).getD k.val 0) *
            GoldilocksExt5.toModel (mults.getD j 0)).sum := by
    intro rem
    induction rem with
    | zero =>
      intro _ gc _ k
      simp [p4LkoBackLoop]
    | succ rem ih =>
      intro hrem gc hgcSz k
      simp only [p4LkoBackLoop]
      have hSuffStep : coordMul 5 (basisTable Goldilocks) (p4LkoSuff msgs (rem + 1)) (msgs.getD rem #[]) =
          p4LkoSuff msgs rem := (p4LkoSuff_lt msgs (by omega)).symm
      rw [hSuffStep]
      let gc' : Array GoldilocksExt5 := Array.ofFn (n := 5) fun c =>
        gc.getD c.val 0 -
          (coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs rem) (p4LkoSuff msgs (rem + 1))).getD c.val 0 *
            mults.getD rem 0
      have hgc'Sz : gc'.size = 5 := by simp [gc']
      have hRec := ih (by omega) gc' hgc'Sz k
      rw [hRec, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      have hgc'K : gc'.getD k.val 0 =
          gc.getD k.val 0 -
            (coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs rem) (p4LkoSuff msgs (rem + 1))).getD k.val 0 *
              mults.getD rem 0 := by
        simp [gc', Array.getD, k.isLt]
      rw [hgc'K, ext5_toModel_sub, ext5_toModel_mul]
      ring
  have hFwd : ∀ rem (hrem : rem ≤ msgs.size) (gc : Array GoldilocksExt5), gc.size = 5 →
      ∀ k : Fin 5,
        GoldilocksExt5.toModel (((List.range rem).foldl (fun acc j =>
          let others := (List.range msgs.size).foldl
            (fun product i => if i = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD i #[]))
            (coordOne 5)
          Array.ofFn (n := 5) fun c => acc.getD c.val 0 - others.getD c.val 0 * mults.getD j 0) gc).getD k.val 0) =
          GoldilocksExt5.toModel (gc.getD k.val 0) -
          ((List.range rem).map fun j =>
            GoldilocksExt5.toModel ((coordMul 5 (basisTable Goldilocks) (p4LkoPref msgs j) (p4LkoSuff msgs (j + 1))).getD k.val 0) *
            GoldilocksExt5.toModel (mults.getD j 0)).sum := by
    intro rem
    induction rem with
    | zero =>
      intro _ gc _ k; simp
    | succ rem ih =>
      intro hrem gc hgcSz k
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [getD_eq_getElem_qm _ _ _ (by simp only [Array.size_ofFn]; exact k.isLt), Array.getElem_ofFn]
      simp only [ext5_toModel_sub, ext5_toModel_mul, prodExcept_eq_pref_mul_suff msgs rem (by omega)]
      have hPrev := ih (by omega) gc hgcSz k
      rw [hPrev]; ring
  have hBackSz : ∀ rem (gc : Array GoldilocksExt5) (suff : Array GoldilocksExt5),
      gc.size = 5 → (p4LkoBackLoop msgs mults rem gc suff).size = 5 := by
    intro rem
    induction rem with
    | zero => intro gc _ h; exact h
    | succ rem ih => intro gc suff _; exact ih _ _ (by simp)
  have hFwdSz : ∀ rem (gc : Array GoldilocksExt5),
      gc.size = 5 →
      ((List.range rem).foldl (fun acc j =>
        let others := (List.range msgs.size).foldl
          (fun product i => if i = j then product else coordMul 5 (basisTable Goldilocks) product (msgs.getD i #[]))
          (coordOne 5)
        Array.ofFn (n := 5) fun c => acc.getD c.val 0 - others.getD c.val 0 * mults.getD j 0) gc).size = 5 := by
    intro rem
    induction rem with
    | zero => intro gc h; exact h
    | succ rem ih =>
      intro gc h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; simp
  have hSuffEnd : p4LkoSuff msgs msgs.size = coordOne 5 := p4LkoSuff_ge msgs (le_refl _)
  apply Array.ext
  · rw [hBackSz _ _ _ hgc0Sz, hFwdSz _ _ hgc0Sz]
  · intro k hk1 hk2
    have hk5 : k < 5 := by rw [hBackSz _ _ _ hgc0Sz] at hk1; exact hk1
    apply toModel_injective
    have hL := hBack msgs.size (le_refl _) gc0 hgc0Sz ⟨k, hk5⟩
    have hR := hFwd msgs.size (le_refl _) gc0 hgc0Sz ⟨k, hk5⟩
    rw [hSuffEnd, getD_eq_getElem_qm _ _ _ hk1] at hL
    rw [getD_eq_getElem_qm _ _ _ hk2] at hR
    exact hL.trans hR.symm

/-! ## 3. Exact `emitSubQuintMul` (`vm_stdlib.rs:207-278`, `197` Instrs) & Certified Hoare Proof -/

/-- Exact 1-for-1 instruction emitter for `sub_quint_mul` (`vm_stdlib.rs:207-278`, `197` instrs). -/
def emitSubQuintMul : List VmInstr :=
  -- Prologue (`5` instrs):
  (emitSetReg 1 0 ++ [insMovToR0 3, insExt5FromR0, insStoreMem StdRam.S15]) ++
  -- Buffer `a[0..5]` into `S0..S4` (`32` instrs):
  ([insLoadMem Ram.ARG0, insMovFromR0 3] ++ (List.range 5).flatMap fun i =>
    [insMovToR0 3, insMovFromR0 1, insLoadMem i] ++ emitSetReg 1 0 ++ [insStoreMem (StdRam.S0 + i)]) ++
  -- Buffer `b[0..5]` into `S5..S9` (`32` instrs):
  ([insLoadMem Ram.ARG1, insMovFromR0 3] ++ (List.range 5).flatMap fun i =>
    [insMovToR0 3, insMovFromR0 1, insLoadMem i] ++ emitSetReg 1 0 ++ [insStoreMem (StdRam.S5 + i)]) ++
  -- Load `addr_out` into `r3` (`2` instrs):
  [insLoadMem Ram.ARG2, insMovFromR0 3] ++
  -- Unrolled schoolbook `k = 0..4` (`23 + 25 + 25 + 25 + 23 = 121` instrs):
  ([insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 0), insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S11] ++
   [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S11, insStoreMem StdRam.S11] ++
   [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S11, insStoreMem StdRam.S11] ++
   [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S11] ++
   [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 0]) ++
  (emitSetReg 1 0 ++
   [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 1), insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S11] ++
   [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S11, insStoreMem StdRam.S11] ++
   [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S11] ++
   [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 1]) ++
  (emitSetReg 1 0 ++
   [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 2), insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S11] ++
   [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S11] ++
   [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 2]) ++
  (emitSetReg 1 0 ++
   [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 3), insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 4)] ++
   [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 3]) ++
  (emitSetReg 1 0 ++
   [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
   [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10] ++
   [insMovToR0 3, insMovFromR0 1, insStoreMem 4]) ++
  -- Epilogue (`5` instrs):
  (emitSetReg 1 0 ++ [insLoadMem StdRam.S15, insMovFromR0 3, insRet])

@[simp] theorem emitSubQuintMul_length : emitSubQuintMul.length = 197 := by
  simp only [emitSubQuintMul, List.range_succ, List.range_zero, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
    List.length_nil, emitSetReg]
  rfl

section QuintMulProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem emitSetReg_10_len : (emitSetReg 1 0).length = 2 := rfl

private theorem codeAt_split_qm {pc n : Nat} {xs ys : List VmInstr}
    (h : CodeAt prog pc (xs ++ ys)) (hx : xs.length = n) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + n) ys :=
  ⟨codeAt_append_left h, hx ▸ codeAt_append_right h⟩

private theorem lt_ord_qm {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem zadd_qm {a : Nat} (ha : a < 65536) :
    ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
  rw [gl_ofNat_zero, gl_zero_add, gl_toNat_ofNat_of_lt (lt_ord_qm ha)]

private theorem add_qm {a b : Nat} (hab : a + b < 65536) :
    ((Goldilocks.ofNat a).add (Goldilocks.ofNat b)).toNat = a + b := by
  rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt (lt_ord_qm hab)]

private theorem codeAt_peel_qm {base : Nat} {xs ys : List VmInstr} {nx ny : Nat}
    (h : CodeAt prog base (xs ++ ys)) (hLen : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog base xs ∧ CodeAt prog (base + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at hLen; omega
  exact ⟨codeAt_append_left h, hx ▸ codeAt_append_right h, hx⟩

private theorem exec_qm_buf1 {pc srcBase dst i : Nat} {v : GoldilocksExt5}
    (hsrc : srcBase + 5 < 65536) (hi : i < 5) (hdst : dst < 65536)
    (hcode : CodeAt prog pc ([insMovToR0 3, insMovFromR0 1, insLoadMem i] ++ emitSetReg 1 0 ++ [insStoreMem dst])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6)
      (fun st => st.r3 = Goldilocks.ofNat srcBase ∧ st.mem (srcBase + i) = v)
      (fun st0 st1 => st1.r1 = Goldilocks.ofNat 0 ∧ st1.r3 = Goldilocks.ofNat srcBase ∧
        st1.mem = memWrite st0.mem dst v) := by
  intro fuel st0 hpc ⟨hr3, hM⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have ⟨p1, hcSt, l1⟩ := codeAt_peel_qm hcode (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 5) (ny := 1) rfl
  have ⟨hcL3, hcSR, _⟩ := codeAt_peel_qm p1 l1 (nx := 3) (ny := 2) hSR
  obtain ⟨f0, s0, hf0, hs0, hpc0, hq0, hrun0'⟩ := exec_movToR0 3 (by decide) (codeAt_head hcL3) fuel st0 hpc trivial hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcL3)) f0 s0 hpc0 trivial hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ := exec_loadMem (codeAt_head (codeAt_tail (codeAt_tail hcL3))) f1 s1 hpc1 trivial hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR f2 s2 (by clear * - hpc2; omega) trivial hrun2
  obtain ⟨f4, s4, hf4, hs4, hpc4, ⟨_, hq4⟩, hrun4⟩ := exec_storeMem (codeAt_head hcSt) f3 s3 hpc3 trivial hrun3
  exact ⟨f4, s4, by clear * - hf0 hf1 hf2 hf3 hf4; omega, by clear * - hs0 hs1 hs2 hs3 hs4; omega,
    by clear * - hpc4; omega,
    by simp only [hq4, hq3, hq2, hq1, hq0, VmState.setReg, VmState.getReg, hr3,
         add_qm (a := srcBase) (b := i) (by omega), hM, zadd_qm hdst, and_self], hrun4⟩

private theorem exec_qm_buf5 {pc argAddr srcBase dstBase : Nat} {vals : Fin 5 → GoldilocksExt5}
    (harg : argAddr < 65536) (hsrc : srcBase + 5 < 65536) (hdst : dstBase + 5 < 65536)
    (hDisj : ∀ i < 5, ∀ j < 5, dstBase + i ≠ srcBase + j)
    (hcode : CodeAt prog pc ([insLoadMem argAddr, insMovFromR0 3] ++
      (List.range 5).flatMap fun i =>
        [insMovToR0 3, insMovFromR0 1, insLoadMem i] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + i)])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 32)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧
        (st.mem argAddr).c0 = Goldilocks.ofNat srcBase ∧
        ∀ i : Fin 5, st.mem (srcBase + i.val) = vals i)
      (fun st0 st1 => st1.r1 = Goldilocks.ofNat 0 ∧
        (∀ i : Fin 5, st1.mem (dstBase + i.val) = vals i) ∧
        MemAgreeOn (fun a => ¬ (dstBase ≤ a ∧ a < dstBase + 5)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hArg, hVals⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have hFlat : ((List.range 5).flatMap fun i =>
      [insMovToR0 3, insMovFromR0 1, insLoadMem i] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + i)]) =
      (([insMovToR0 3, insMovFromR0 1, insLoadMem 0] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 0)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 1] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 1)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 2] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 2)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 3] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 3)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 4] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 4)])) := by
    simp [List.range_succ, List.append_assoc]
  rw [hFlat] at hcode
  have hLen32 : ([insLoadMem argAddr, insMovFromR0 3] ++
      (([insMovToR0 3, insMovFromR0 1, insLoadMem 0] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 0)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 1] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 1)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 2] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 2)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 3] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 3)]) ++
       ([insMovToR0 3, insMovFromR0 1, insLoadMem 4] ++ emitSetReg 1 0 ++ [insStoreMem (dstBase + 4)]))).length = 32 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hSR]
  have ⟨hcLd2, hcRest⟩ := codeAt_split_qm hcode (n := 2) rfl
  have ⟨q3, hcB4, lq3⟩ := codeAt_peel_qm hcRest (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 24) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨q2, hcB3, lq2⟩ := codeAt_peel_qm q3 lq3 (nx := 18) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨q1, hcB2, lq1⟩ := codeAt_peel_qm q2 lq2 (nx := 12) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨hcB0, hcB1, _⟩ := codeAt_peel_qm q1 lq1 (nx := 6) (ny := 6) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  clear hcode hFlat hLen32 hcRest q3 lq3 q2 lq2 q1 lq1
  obtain ⟨fa0, sa0, hfa0, hsa0, hpca0, ⟨_, hqa0⟩, hruna0⟩ := exec_loadMem (codeAt_head hcLd2) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sa1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcLd2)) fa0 sa0 hpca0 trivial hruna0
  have hsa1Eq : sa1.r3 = Goldilocks.ofNat srcBase ∧ sa1.mem = st0.mem := by
    simp only [hqa1, hqa0, VmState.setReg, hr1, zadd_qm harg, hArg, and_self]
  obtain ⟨fb0, sb0, hfb0, hsb0, hpcb0, ⟨_, hr3_0, hmb0⟩, hrunb0⟩ :=
    exec_qm_buf1 (v := vals 0) hsrc (by decide) (by omega) hcB0 fa1 sa1 (by clear * - hpca1; omega) ⟨hsa1Eq.1, by rw [hsa1Eq.2]; exact hVals 0⟩ hruna1
  obtain ⟨fb1, sb1, hfb1, hsb1, hpcb1, ⟨_, hr3_1, hmb1⟩, hrunb1⟩ :=
    exec_qm_buf1 (v := vals 1) hsrc (by decide) (by omega) hcB1 fb0 sb0 hpcb0 ⟨hr3_0, by rw [hmb0, memWrite_ne (hDisj 0 (by decide) 1 (by decide)).symm, hsa1Eq.2]; exact hVals 1⟩ hrunb0
  obtain ⟨fb2, sb2, hfb2, hsb2, hpcb2, ⟨_, hr3_2, hmb2⟩, hrunb2⟩ :=
    exec_qm_buf1 (v := vals 2) hsrc (by decide) (by omega) hcB2 fb1 sb1 (by clear * - hpcb1; omega)
      ⟨hr3_1, by rw [hmb1, memWrite_ne (hDisj 1 (by decide) 2 (by decide)).symm, hmb0, memWrite_ne (hDisj 0 (by decide) 2 (by decide)).symm, hsa1Eq.2]; exact hVals 2⟩ hrunb1
  obtain ⟨fb3, sb3, hfb3, hsb3, hpcb3, ⟨_, hr3_3, hmb3⟩, hrunb3⟩ :=
    exec_qm_buf1 (v := vals 3) hsrc (by decide) (by omega) hcB3 fb2 sb2 (by clear * - hpcb2; omega)
      ⟨hr3_2, by rw [hmb2, memWrite_ne (hDisj 2 (by decide) 3 (by decide)).symm, hmb1, memWrite_ne (hDisj 1 (by decide) 3 (by decide)).symm, hmb0, memWrite_ne (hDisj 0 (by decide) 3 (by decide)).symm, hsa1Eq.2]; exact hVals 3⟩ hrunb2
  obtain ⟨fb4, sb4, hfb4, hsb4, hpcb4, ⟨hr1_4, _, hmb4⟩, hrunb4⟩ :=
    exec_qm_buf1 (v := vals 4) hsrc (by decide) (by omega) hcB4 fb3 sb3 (by clear * - hpcb3; omega)
      ⟨hr3_3, by rw [hmb3, memWrite_ne (hDisj 3 (by decide) 4 (by decide)).symm, hmb2, memWrite_ne (hDisj 2 (by decide) 4 (by decide)).symm, hmb1, memWrite_ne (hDisj 1 (by decide) 4 (by decide)).symm, hmb0, memWrite_ne (hDisj 0 (by decide) 4 (by decide)).symm, hsa1Eq.2]; exact hVals 4⟩ hrunb3
  refine ⟨fb4, sb4, by clear * - hfa0 hfa1 hfb0 hfb1 hfb2 hfb3 hfb4; omega,
    by clear * - hsa0 hsa1 hsb0 hsb1 hsb2 hsb3 hsb4; omega, by clear * - hpcb4; omega,
    ⟨hr1_4, fun i => by
      fin_cases i <;> dsimp only
      · rw [hmb4, memWrite_ne (by omega), hmb3, memWrite_ne (by omega), hmb2, memWrite_ne (by omega), hmb1, memWrite_ne (by omega), hmb0, memWrite_same]; rfl
      · rw [hmb4, memWrite_ne (by omega), hmb3, memWrite_ne (by omega), hmb2, memWrite_ne (by omega), hmb1, memWrite_same]; rfl
      · rw [hmb4, memWrite_ne (by omega), hmb3, memWrite_ne (by omega), hmb2, memWrite_same]; rfl
      · rw [hmb4, memWrite_ne (by omega), hmb3, memWrite_same]; rfl
      · rw [hmb4, memWrite_same]; rfl,
     fun a ha => by
      rw [hmb4, memWrite_ne (by omega), hmb3, memWrite_ne (by omega), hmb2, memWrite_ne (by omega),
          hmb1, memWrite_ne (by omega), hmb0, memWrite_ne (by omega), hsa1Eq.2]⟩, hrunb4⟩

/-- Helper: execute `[loadMem aAddr, ext5MulMem bAddr]` (`2` instrs, `r1 = 0`). -/
private theorem exec_qm_mul2 {pc aAddr bAddr : Nat} {va vb : GoldilocksExt5}
    (ha : aAddr < 65536) (hb : bAddr < 65536)
    (hcode : CodeAt prog pc [insLoadMem aAddr, insExt5MulMem bAddr]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 2)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.mem aAddr = va ∧ st.mem bAddr = vb)
      (fun st0 st1 => st1.r1 = Goldilocks.ofNat 0 ∧ st1.r3 = st0.r3 ∧
        st1.e = va * vb ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc ⟨hr1, hA, hB⟩ hrun0
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨_, hq0⟩, hrun0'⟩ := exec_loadMem (codeAt_head hcode) fuel st0 hpc trivial hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_ext5MulMem (codeAt_head (codeAt_tail hcode)) f0 s0 hpc0 trivial hrun0'
  exact ⟨f1, s1, by clear * - hf0 hf1; omega, by clear * - hs0 hs1; omega, by clear * - hpc1; omega,
    ⟨by simp only [hq1, hq0, hr1], by simp only [hq1, hq0],
     by simp only [hq1, hq0, hr1, zadd_qm ha, zadd_qm hb, hA, hB]; rfl,
     by simp only [hq1, hq0]⟩, hrun1⟩

/-- Helper: execute `[loadMem aAddr, ext5MulMem bAddr, storeMem dst]` (`3` instrs, `r1 = 0`). -/
private theorem exec_qm_mulSt {pc aAddr bAddr dst : Nat} {va vb : GoldilocksExt5}
    (ha : aAddr < 65536) (hb : bAddr < 65536) (hd : dst < 65536)
    (hcode : CodeAt prog pc [insLoadMem aAddr, insExt5MulMem bAddr, insStoreMem dst]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.mem aAddr = va ∧ st.mem bAddr = vb)
      (fun st0 st1 => st1.r1 = Goldilocks.ofNat 0 ∧ st1.r3 = st0.r3 ∧
        st1.mem = memWrite st0.mem dst (va * vb)) := by
  intro fuel st0 hpc ⟨hr1, hA, hB⟩ hrun0
  have ⟨hc2, hc1⟩ := codeAt_split_qm (show CodeAt prog pc ([insLoadMem aAddr, insExt5MulMem bAddr] ++ [insStoreMem dst]) from hcode) (n := 2) rfl
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, he0, hm0⟩, hrun0'⟩ := exec_qm_mul2 ha hb hc2 fuel st0 hpc ⟨hr1, hA, hB⟩ hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_storeMem (codeAt_head hc1) f0 s0 hpc0 trivial hrun0'
  exact ⟨f1, s1, by clear * - hf0 hf1; omega, by clear * - hs0 hs1; omega, by clear * - hpc1; omega,
    ⟨by simp only [hq1, hr1_0], by simp only [hq1, hr3_0],
     by simp only [hq1, hr1_0, zadd_qm hd, he0, hm0]⟩, hrun1⟩

/-- Helper: execute `[loadMem aAddr, ext5MulMem bAddr, ext5AddMem accAddr]` (`3` instrs, `r1 = 0`). -/
private theorem exec_qm_mulAdd {pc aAddr bAddr accAddr : Nat} {va vb vacc : GoldilocksExt5}
    (ha : aAddr < 65536) (hb : bAddr < 65536) (hacc : accAddr < 65536)
    (hcode : CodeAt prog pc [insLoadMem aAddr, insExt5MulMem bAddr, insExt5AddMem accAddr]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.mem aAddr = va ∧ st.mem bAddr = vb ∧ st.mem accAddr = vacc)
      (fun st0 st1 => st1.r1 = Goldilocks.ofNat 0 ∧ st1.r3 = st0.r3 ∧
        st1.e = (va * vb) + vacc ∧ st1.mem = st0.mem) := by
  intro fuel st0 hpc ⟨hr1, hA, hB, hAcc⟩ hrun0
  have ⟨hc2, hc1⟩ := codeAt_split_qm (show CodeAt prog pc ([insLoadMem aAddr, insExt5MulMem bAddr] ++ [insExt5AddMem accAddr]) from hcode) (n := 2) rfl
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, he0, hm0⟩, hrun0'⟩ := exec_qm_mul2 ha hb hc2 fuel st0 hpc ⟨hr1, hA, hB⟩ hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_ext5AddMem (codeAt_head hc1) f0 s0 hpc0 trivial hrun0'
  exact ⟨f1, s1, by clear * - hf0 hf1; omega, by clear * - hs0 hs1; omega, by clear * - hpc1; omega,
    ⟨by simp only [hq1, hr1_0], by simp only [hq1, hr3_0],
     by simp only [hq1, hr1_0, zadd_qm hacc, he0, hm0, hAcc]; rfl,
     by simp only [hq1, hm0]⟩, hrun1⟩

/-- Helper: execute `[loadMem aAddr, ext5MulMem bAddr, ext5AddMem accAddr, storeMem accAddr]` (`4` instrs). -/
private theorem exec_qm_mulAddSt {pc aAddr bAddr accAddr : Nat} {va vb vacc : GoldilocksExt5}
    (ha : aAddr < 65536) (hb : bAddr < 65536) (hacc : accAddr < 65536)
    (hcode : CodeAt prog pc [insLoadMem aAddr, insExt5MulMem bAddr, insExt5AddMem accAddr, insStoreMem accAddr]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 4)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.mem aAddr = va ∧ st.mem bAddr = vb ∧ st.mem accAddr = vacc)
      (fun st0 st1 => st1.r1 = Goldilocks.ofNat 0 ∧ st1.r3 = st0.r3 ∧
        st1.mem = memWrite st0.mem accAddr ((va * vb) + vacc)) := by
  intro fuel st0 hpc ⟨hr1, hA, hB, hAcc⟩ hrun0
  have ⟨hc3, hc1⟩ := codeAt_split_qm (show CodeAt prog pc ([insLoadMem aAddr, insExt5MulMem bAddr, insExt5AddMem accAddr] ++ [insStoreMem accAddr]) from hcode) (n := 3) rfl
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, he0, hm0⟩, hrun0'⟩ := exec_qm_mulAdd ha hb hacc hc3 fuel st0 hpc ⟨hr1, hA, hB, hAcc⟩ hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨_, hq1⟩, hrun1⟩ := exec_storeMem (codeAt_head hc1) f0 s0 hpc0 trivial hrun0'
  exact ⟨f1, s1, by clear * - hf0 hf1; omega, by clear * - hs0 hs1; omega, by clear * - hpc1; omega,
    ⟨by simp only [hq1, hr1_0], by simp only [hq1, hr3_0],
     by simp only [hq1, hr1_0, zadd_qm hacc, he0, hm0]⟩, hrun1⟩

/-- Helper: execute `[movi 3, ext5MulR0, ext5AddMem S10, movToR0 3, movFromR0 1, storeMem k]` (`6` instrs). -/
private theorem exec_qm_wrapStore {pc outBase k : Nat} {eWrap eUnwrap : GoldilocksExt5}
    (hout : outBase + 5 < 65536) (hk : k < 5)
    (hcode : CodeAt prog pc [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10,
      insMovToR0 3, insMovFromR0 1, insStoreMem k]) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat outBase ∧
        st.e = eWrap ∧ st.mem StdRam.S10 = eUnwrap)
      (fun st0 st1 => st1.r3 = Goldilocks.ofNat outBase ∧
        st1.mem = memWrite st0.mem (outBase + k) (eUnwrap + GoldilocksExt5.embed (Goldilocks.ofNat 3) * eWrap)) := by
  intro fuel st0 hpc ⟨hr1, hr3, hE, hS10⟩ hrun0
  obtain ⟨f0, s0, hf0, hs0, hpc0, hq0, hrun0'⟩ := exec_moviNat 3 (codeAt_head hcode) fuel st0 hpc trivial hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_ext5MulR0 (codeAt_head (codeAt_tail hcode)) f0 s0 hpc0 trivial hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ := exec_ext5AddMem (codeAt_head (codeAt_tail (codeAt_tail hcode))) f1 s1 hpc1 trivial hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_movToR0 3 (by decide) (codeAt_head (codeAt_tail (codeAt_tail (codeAt_tail hcode)))) f2 s2 hpc2 trivial hrun2
  have hc2 := codeAt_tail (codeAt_tail (codeAt_tail (codeAt_tail hcode)))
  obtain ⟨f4, s4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_movFromR0 1 (by decide) (codeAt_head hc2) f3 s3 hpc3 trivial hrun3
  obtain ⟨f5, s5, hf5, hs5, hpc5, ⟨_, hq5⟩, hrun5⟩ := exec_storeMem (codeAt_head (codeAt_tail hc2)) f4 s4 hpc4 trivial hrun4
  have hComm : (eWrap.mul (GoldilocksExt5.embed (Goldilocks.ofNat 3))).add eUnwrap =
      eUnwrap + GoldilocksExt5.embed (Goldilocks.ofNat 3) * eWrap := by
    apply toModel_injective
    change (eWrap * GoldilocksExt5.embed (Goldilocks.ofNat 3) + eUnwrap).toModel = _
    simp only [ext5_toModel_add, ext5_toModel_mul]; ring
  exact ⟨f5, s5, by clear * - hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hs0 hs1 hs2 hs3 hs4 hs5; omega,
    by clear * - hpc5; omega,
    ⟨by simp only [hq5, hq4, hq3, hq2, hq1, hq0, VmState.setReg, hr3],
     by simp only [hq5, hq4, hq3, hq2, hq1, hq0, VmState.setReg, VmState.getReg, hr1, hr3, hE,
          zadd_qm (a := StdRam.S10) (by decide), hS10, add_qm (a := outBase) (b := k) (by omega), hComm]⟩, hrun5⟩

/-- Helper: execute `kBlock 0` (`23` instrs, `r1 = 0`, writes `outBase + 0`, touches only `S10, S11, outBase + 0`). -/
private theorem exec_qm_k0 {pc outBase : Nat} {a b : Fin 5 → GoldilocksExt5}
    (hout : outBase + 5 < 65536)
    (_hDisj : ∀ i < 5, ∀ j < 12, outBase + i ≠ StdRam.S0 + j)
    (hcode : CodeAt prog pc
      ([insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 0), insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S11] ++
       [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S11, insStoreMem StdRam.S11] ++
       [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S11, insStoreMem StdRam.S11] ++
       [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S11] ++
       [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 0])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 23)
      (fun st => st.r1 = Goldilocks.ofNat 0 ∧ st.r3 = Goldilocks.ofNat outBase ∧
        (∀ i : Fin 5, st.mem (StdRam.S0 + i.val) = a i) ∧
        (∀ j : Fin 5, st.mem (StdRam.S5 + j.val) = b j))
      (fun st0 st1 => st1.r3 = Goldilocks.ofNat outBase ∧
        st1.mem (outBase + 0) = quintMulSpec a b 0 ∧
        MemAgreeOn (fun x => x ≠ outBase + 0 ∧ x ≠ StdRam.S10 ∧ x ≠ StdRam.S11) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr1, hr3, hA, hB⟩ hrun0
  have ⟨p4, hcW, l4⟩ := codeAt_peel_qm hcode rfl (nx := 17) (ny := 6) rfl
  have ⟨p3, hcT4, l3⟩ := codeAt_peel_qm p4 l4 (nx := 14) (ny := 3) rfl
  have ⟨p2, hcT3, l2⟩ := codeAt_peel_qm p3 l3 (nx := 10) (ny := 4) rfl
  have ⟨p1, hcT2, l1⟩ := codeAt_peel_qm p2 l2 (nx := 6) (ny := 4) rfl
  have ⟨hcT0, hcT1, _⟩ := codeAt_peel_qm p1 l1 (nx := 3) (ny := 3) rfl
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, hm0⟩, hrun0'⟩ :=
    exec_qm_mulSt (va := a 0) (vb := b 0) (by decide) (by decide) (by decide) hcT0 fuel st0 hpc ⟨hr1, hA 0, hB 0⟩ hrun0
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨hr1_1, hr3_1, hm1⟩, hrun1⟩ :=
    exec_qm_mulSt (va := a 1) (vb := b 4) (by decide) (by decide) (by decide) hcT1 f0 s0 hpc0
      ⟨hr1_0, by rw [hm0, memWrite_ne (by decide)]; exact hA 1, by rw [hm0, memWrite_ne (by decide)]; exact hB 4⟩ hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨hr1_2, hr3_2, hm2⟩, hrun2⟩ :=
    exec_qm_mulAddSt (va := a 2) (vb := b 3) (vacc := a 1 * b 4) (by decide) (by decide) (by decide) hcT2 f1 s1 (by clear * - hpc1; omega)
      ⟨hr1_1, by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide)]; exact hA 2,
       by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide)]; exact hB 3,
       by rw [hm1, memWrite_same]⟩ hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, ⟨hr1_3, hr3_3, hm3⟩, hrun3⟩ :=
    exec_qm_mulAddSt (va := a 3) (vb := b 2) (vacc := a 2 * b 3 + a 1 * b 4) (by decide) (by decide) (by decide) hcT3 f2 s2 (by clear * - hpc2; omega)
      ⟨hr1_2, by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide)]; exact hA 3,
       by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide)]; exact hB 2,
       by rw [hm2, memWrite_same]⟩ hrun2
  obtain ⟨f4, s4, hf4, hs4, hpc4, ⟨hr1_4, hr3_4, he4, hm4⟩, hrun4⟩ :=
    exec_qm_mulAdd (va := a 4) (vb := b 1) (vacc := a 3 * b 2 + (a 2 * b 3 + a 1 * b 4)) (by decide) (by decide) (by decide) hcT4 f3 s3 (by clear * - hpc3; omega)
      ⟨hr1_3, by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide)]; exact hA 4,
       by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide)]; exact hB 1,
       by rw [hm3, memWrite_same]⟩ hrun3
  have hr3_4' : s4.r3 = Goldilocks.ofNat outBase := by rw [hr3_4, hr3_3, hr3_2, hr3_1, hr3_0, hr3]
  have hS10_4 : s4.mem StdRam.S10 = a 0 * b 0 := by
    rw [hm4, hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_same]
  obtain ⟨f5, s5, hf5, hs5, hpc5, ⟨hr3_5, hm5⟩, hrun5⟩ :=
    exec_qm_wrapStore hout (by decide) hcW f4 s4 (by clear * - hpc4; omega) ⟨hr1_4, hr3_4', he4, hS10_4⟩ hrun4
  have hEq0 : a 0 * b 0 + GoldilocksExt5.embed (Goldilocks.ofNat 3) * (a 4 * b 1 + (a 3 * b 2 + (a 2 * b 3 + a 1 * b 4))) =
      quintMulSpec a b 0 := by
    apply toModel_injective; simp only [quintMulSpec, Fin.val_zero, ext5_toModel_add, ext5_toModel_mul]; ring
  exact ⟨f5, s5, by clear * - hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hs0 hs1 hs2 hs3 hs4 hs5; omega,
    by clear * - hpc5; omega,
    ⟨hr3_5, by rw [hm5, memWrite_same, hEq0],
     fun x ⟨hx0, hx10, hx11⟩ => by rw [hm5, memWrite_ne hx0, hm4, hm3, memWrite_ne hx11, hm2, memWrite_ne hx11, hm1, memWrite_ne hx11, hm0, memWrite_ne hx10]⟩, hrun5⟩

/-- Helper: execute `kBlock 1` (`25` instrs). -/
private theorem exec_qm_k1 {pc outBase : Nat} {a b : Fin 5 → GoldilocksExt5}
    (hout : outBase + 5 < 65536)
    (hcode : CodeAt prog pc
      (emitSetReg 1 0 ++
       [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 1), insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S11] ++
       [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S11, insStoreMem StdRam.S11] ++
       [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S11] ++
       [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 1])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 25)
      (fun st => st.r3 = Goldilocks.ofNat outBase ∧
        (∀ i : Fin 5, st.mem (StdRam.S0 + i.val) = a i) ∧
        (∀ j : Fin 5, st.mem (StdRam.S5 + j.val) = b j))
      (fun st0 st1 => st1.r3 = Goldilocks.ofNat outBase ∧
        st1.mem (outBase + 1) = quintMulSpec a b 1 ∧
        MemAgreeOn (fun x => x ≠ outBase + 1 ∧ x ≠ StdRam.S10 ∧ x ≠ StdRam.S11) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hA, hB⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have ⟨p5, hcW, l5⟩ := codeAt_peel_qm hcode (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 19) (ny := 6) rfl
  have ⟨p4, hcT4, l4⟩ := codeAt_peel_qm p5 l5 (nx := 16) (ny := 3) rfl
  have ⟨p3, hcT3, l3⟩ := codeAt_peel_qm p4 l4 (nx := 12) (ny := 4) rfl
  have ⟨p2, hcT2, l2⟩ := codeAt_peel_qm p3 l3 (nx := 9) (ny := 3) rfl
  have ⟨p1, hcT1, l1⟩ := codeAt_peel_qm p2 l2 (nx := 5) (ny := 4) rfl
  have ⟨hcSR, hcT0, _⟩ := codeAt_peel_qm p1 l1 (nx := 2) (ny := 3) rfl
  obtain ⟨fs, ss, hfs, hss, hpcs, hqs, hruns⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  have hssEq : ss.r1 = Goldilocks.ofNat 0 ∧ ss.r3 = Goldilocks.ofNat outBase ∧ ss.mem = st0.mem := by
    simp only [hqs, VmState.setReg, hr3, and_self]
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, hm0⟩, hrun0'⟩ :=
    exec_qm_mulSt (va := a 0) (vb := b 1) (by decide) (by decide) (by decide) hcT0 fs ss hpcs ⟨hssEq.1, by rw [hssEq.2.2]; exact hA 0, by rw [hssEq.2.2]; exact hB 1⟩ hruns
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨hr1_1, hr3_1, hm1⟩, hrun1⟩ :=
    exec_qm_mulAddSt (va := a 1) (vb := b 0) (vacc := a 0 * b 1) (by decide) (by decide) (by decide) hcT1 f0 s0 (by clear * - hpc0; omega)
      ⟨hr1_0, by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 1,
       by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 0, by rw [hm0, memWrite_same]⟩ hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨hr1_2, hr3_2, hm2⟩, hrun2⟩ :=
    exec_qm_mulSt (va := a 2) (vb := b 4) (by decide) (by decide) (by decide) hcT2 f1 s1 (by clear * - hpc1; omega)
      ⟨hr1_1, by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 2,
       by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 4⟩ hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, ⟨hr1_3, hr3_3, hm3⟩, hrun3⟩ :=
    exec_qm_mulAddSt (va := a 3) (vb := b 3) (vacc := a 2 * b 4) (by decide) (by decide) (by decide) hcT3 f2 s2 (by clear * - hpc2; omega)
      ⟨hr1_2, by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 3,
       by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 3,
       by rw [hm2, memWrite_same]⟩ hrun2
  obtain ⟨f4, s4, hf4, hs4, hpc4, ⟨hr1_4, hr3_4, he4, hm4⟩, hrun4⟩ :=
    exec_qm_mulAdd (va := a 4) (vb := b 2) (vacc := a 3 * b 3 + a 2 * b 4) (by decide) (by decide) (by decide) hcT4 f3 s3 (by clear * - hpc3; omega)
      ⟨hr1_3, by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 4,
       by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 2,
       by rw [hm3, memWrite_same]⟩ hrun3
  have hr3_4' : s4.r3 = Goldilocks.ofNat outBase := by rw [hr3_4, hr3_3, hr3_2, hr3_1, hr3_0, hssEq.2.1]
  have hS10_4 : s4.mem StdRam.S10 = a 1 * b 0 + a 0 * b 1 := by
    rw [hm4, hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_same]
  obtain ⟨f5, s5, hf5, hs5, hpc5, ⟨hr3_5, hm5⟩, hrun5⟩ :=
    exec_qm_wrapStore hout (by decide) hcW f4 s4 (by clear * - hpc4; omega) ⟨hr1_4, hr3_4', he4, hS10_4⟩ hrun4
  have hEq1 : (a 1 * b 0 + a 0 * b 1) + GoldilocksExt5.embed (Goldilocks.ofNat 3) * (a 4 * b 2 + (a 3 * b 3 + a 2 * b 4)) =
      quintMulSpec a b 1 := by
    apply toModel_injective; simp only [quintMulSpec, Fin.val_one, ext5_toModel_add, ext5_toModel_mul]; ring
  exact ⟨f5, s5, by clear * - hfs hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hss hs0 hs1 hs2 hs3 hs4 hs5; omega,
    by clear * - hpc5; omega,
    ⟨hr3_5, by rw [hm5, memWrite_same, hEq1],
     fun x ⟨hx1, hx10, hx11⟩ => by rw [hm5, memWrite_ne hx1, hm4, hm3, memWrite_ne hx11, hm2, memWrite_ne hx11, hm1, memWrite_ne hx10, hm0, memWrite_ne hx10, hssEq.2.2]⟩, hrun5⟩

/-- Helper: execute `kBlock 2` (`25` instrs). -/
private theorem exec_qm_k2 {pc outBase : Nat} {a b : Fin 5 → GoldilocksExt5}
    (hout : outBase + 5 < 65536)
    (hcode : CodeAt prog pc
      (emitSetReg 1 0 ++
       [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 2), insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S11] ++
       [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S11] ++
       [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 2])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 25)
      (fun st => st.r3 = Goldilocks.ofNat outBase ∧
        (∀ i : Fin 5, st.mem (StdRam.S0 + i.val) = a i) ∧
        (∀ j : Fin 5, st.mem (StdRam.S5 + j.val) = b j))
      (fun st0 st1 => st1.r3 = Goldilocks.ofNat outBase ∧
        st1.mem (outBase + 2) = quintMulSpec a b 2 ∧
        MemAgreeOn (fun x => x ≠ outBase + 2 ∧ x ≠ StdRam.S10 ∧ x ≠ StdRam.S11) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hA, hB⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have ⟨p5, hcW, l5⟩ := codeAt_peel_qm hcode (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 19) (ny := 6) rfl
  have ⟨p4, hcT4, l4⟩ := codeAt_peel_qm p5 l5 (nx := 16) (ny := 3) rfl
  have ⟨p3, hcT3, l3⟩ := codeAt_peel_qm p4 l4 (nx := 13) (ny := 3) rfl
  have ⟨p2, hcT2, l2⟩ := codeAt_peel_qm p3 l3 (nx := 9) (ny := 4) rfl
  have ⟨p1, hcT1, l1⟩ := codeAt_peel_qm p2 l2 (nx := 5) (ny := 4) rfl
  have ⟨hcSR, hcT0, _⟩ := codeAt_peel_qm p1 l1 (nx := 2) (ny := 3) rfl
  obtain ⟨fs, ss, hfs, hss, hpcs, hqs, hruns⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  have hssEq : ss.r1 = Goldilocks.ofNat 0 ∧ ss.r3 = Goldilocks.ofNat outBase ∧ ss.mem = st0.mem := by
    simp only [hqs, VmState.setReg, hr3, and_self]
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, hm0⟩, hrun0'⟩ :=
    exec_qm_mulSt (va := a 0) (vb := b 2) (by decide) (by decide) (by decide) hcT0 fs ss hpcs ⟨hssEq.1, by rw [hssEq.2.2]; exact hA 0, by rw [hssEq.2.2]; exact hB 2⟩ hruns
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨hr1_1, hr3_1, hm1⟩, hrun1⟩ :=
    exec_qm_mulAddSt (va := a 1) (vb := b 1) (vacc := a 0 * b 2) (by decide) (by decide) (by decide) hcT1 f0 s0 (by clear * - hpc0; omega)
      ⟨hr1_0, by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 1,
       by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 1, by rw [hm0, memWrite_same]⟩ hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨hr1_2, hr3_2, hm2⟩, hrun2⟩ :=
    exec_qm_mulAddSt (va := a 2) (vb := b 0) (vacc := a 1 * b 1 + a 0 * b 2) (by decide) (by decide) (by decide) hcT2 f1 s1 (by clear * - hpc1; omega)
      ⟨hr1_1, by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 2,
       by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 0, by rw [hm1, memWrite_same]⟩ hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, ⟨hr1_3, hr3_3, hm3⟩, hrun3⟩ :=
    exec_qm_mulSt (va := a 3) (vb := b 4) (by decide) (by decide) (by decide) hcT3 f2 s2 (by clear * - hpc2; omega)
      ⟨hr1_2, by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 3,
       by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 4⟩ hrun2
  obtain ⟨f4, s4, hf4, hs4, hpc4, ⟨hr1_4, hr3_4, he4, hm4⟩, hrun4⟩ :=
    exec_qm_mulAdd (va := a 4) (vb := b 3) (vacc := a 3 * b 4) (by decide) (by decide) (by decide) hcT4 f3 s3 (by clear * - hpc3; omega)
      ⟨hr1_3, by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 4,
       by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 3,
       by rw [hm3, memWrite_same]⟩ hrun3
  have hr3_4' : s4.r3 = Goldilocks.ofNat outBase := by rw [hr3_4, hr3_3, hr3_2, hr3_1, hr3_0, hssEq.2.1]
  have hS10_4 : s4.mem StdRam.S10 = a 2 * b 0 + (a 1 * b 1 + a 0 * b 2) := by
    rw [hm4, hm3, memWrite_ne (by decide), hm2, memWrite_same]
  obtain ⟨f5, s5, hf5, hs5, hpc5, ⟨hr3_5, hm5⟩, hrun5⟩ :=
    exec_qm_wrapStore hout (by decide) hcW f4 s4 (by clear * - hpc4; omega) ⟨hr1_4, hr3_4', he4, hS10_4⟩ hrun4
  have hEq2 : (a 2 * b 0 + (a 1 * b 1 + a 0 * b 2)) + GoldilocksExt5.embed (Goldilocks.ofNat 3) * (a 4 * b 3 + a 3 * b 4) =
      quintMulSpec a b 2 := by
    apply toModel_injective; simp only [quintMulSpec, Fin.val_two, ext5_toModel_add, ext5_toModel_mul]; ring
  exact ⟨f5, s5, by clear * - hfs hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hss hs0 hs1 hs2 hs3 hs4 hs5; omega,
    by clear * - hpc5; omega,
    ⟨hr3_5, by rw [hm5, memWrite_same, hEq2],
     fun x ⟨hx2, hx10, hx11⟩ => by rw [hm5, memWrite_ne hx2, hm4, hm3, memWrite_ne hx11, hm2, memWrite_ne hx10, hm1, memWrite_ne hx10, hm0, memWrite_ne hx10, hssEq.2.2]⟩, hrun5⟩

/-- Helper: execute `kBlock 3` (`25` instrs). -/
private theorem exec_qm_k3 {pc outBase : Nat} {a b : Fin 5 → GoldilocksExt5}
    (hout : outBase + 5 < 65536)
    (hcode : CodeAt prog pc
      (emitSetReg 1 0 ++
       [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 3), insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 4)] ++
       [insMoviNat 3, insExt5MulR0, insExt5AddMem StdRam.S10, insMovToR0 3, insMovFromR0 1, insStoreMem 3])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 25)
      (fun st => st.r3 = Goldilocks.ofNat outBase ∧
        (∀ i : Fin 5, st.mem (StdRam.S0 + i.val) = a i) ∧
        (∀ j : Fin 5, st.mem (StdRam.S5 + j.val) = b j))
      (fun st0 st1 => st1.r3 = Goldilocks.ofNat outBase ∧
        st1.mem (outBase + 3) = quintMulSpec a b 3 ∧
        MemAgreeOn (fun x => x ≠ outBase + 3 ∧ x ≠ StdRam.S10) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hA, hB⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have ⟨p5, hcW, l5⟩ := codeAt_peel_qm hcode (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 19) (ny := 6) rfl
  have ⟨p4, hcT4, l4⟩ := codeAt_peel_qm p5 l5 (nx := 17) (ny := 2) rfl
  have ⟨p3, hcT3, l3⟩ := codeAt_peel_qm p4 l4 (nx := 13) (ny := 4) rfl
  have ⟨p2, hcT2, l2⟩ := codeAt_peel_qm p3 l3 (nx := 9) (ny := 4) rfl
  have ⟨p1, hcT1, l1⟩ := codeAt_peel_qm p2 l2 (nx := 5) (ny := 4) rfl
  have ⟨hcSR, hcT0, _⟩ := codeAt_peel_qm p1 l1 (nx := 2) (ny := 3) rfl
  obtain ⟨fs, ss, hfs, hss, hpcs, hqs, hruns⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  have hssEq : ss.r1 = Goldilocks.ofNat 0 ∧ ss.r3 = Goldilocks.ofNat outBase ∧ ss.mem = st0.mem := by
    simp only [hqs, VmState.setReg, hr3, and_self]
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, hm0⟩, hrun0'⟩ :=
    exec_qm_mulSt (va := a 0) (vb := b 3) (by decide) (by decide) (by decide) hcT0 fs ss hpcs ⟨hssEq.1, by rw [hssEq.2.2]; exact hA 0, by rw [hssEq.2.2]; exact hB 3⟩ hruns
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨hr1_1, hr3_1, hm1⟩, hrun1⟩ :=
    exec_qm_mulAddSt (va := a 1) (vb := b 2) (vacc := a 0 * b 3) (by decide) (by decide) (by decide) hcT1 f0 s0 (by clear * - hpc0; omega)
      ⟨hr1_0, by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 1,
       by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 2, by rw [hm0, memWrite_same]⟩ hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨hr1_2, hr3_2, hm2⟩, hrun2⟩ :=
    exec_qm_mulAddSt (va := a 2) (vb := b 1) (vacc := a 1 * b 2 + a 0 * b 3) (by decide) (by decide) (by decide) hcT2 f1 s1 (by clear * - hpc1; omega)
      ⟨hr1_1, by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 2,
       by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 1, by rw [hm1, memWrite_same]⟩ hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, ⟨hr1_3, hr3_3, hm3⟩, hrun3⟩ :=
    exec_qm_mulAddSt (va := a 3) (vb := b 0) (vacc := a 2 * b 1 + (a 1 * b 2 + a 0 * b 3)) (by decide) (by decide) (by decide) hcT3 f2 s2 (by clear * - hpc2; omega)
      ⟨hr1_2, by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 3,
       by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 0, by rw [hm2, memWrite_same]⟩ hrun2
  obtain ⟨f4, s4, hf4, hs4, hpc4, ⟨hr1_4, hr3_4, he4, hm4⟩, hrun4⟩ :=
    exec_qm_mul2 (va := a 4) (vb := b 4) (by decide) (by decide) hcT4 f3 s3 (by clear * - hpc3; omega)
      ⟨hr1_3, by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 4,
       by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 4⟩ hrun3
  have hr3_4' : s4.r3 = Goldilocks.ofNat outBase := by rw [hr3_4, hr3_3, hr3_2, hr3_1, hr3_0, hssEq.2.1]
  have hS10_4 : s4.mem StdRam.S10 = a 3 * b 0 + (a 2 * b 1 + (a 1 * b 2 + a 0 * b 3)) := by rw [hm4, hm3, memWrite_same]
  obtain ⟨f5, s5, hf5, hs5, hpc5, ⟨hr3_5, hm5⟩, hrun5⟩ :=
    exec_qm_wrapStore hout (by decide) hcW f4 s4 (by clear * - hpc4; omega) ⟨hr1_4, hr3_4', he4, hS10_4⟩ hrun4
  have hEq3 : (a 3 * b 0 + (a 2 * b 1 + (a 1 * b 2 + a 0 * b 3))) + GoldilocksExt5.embed (Goldilocks.ofNat 3) * (a 4 * b 4) =
      quintMulSpec a b 3 := by
    apply toModel_injective; simp only [quintMulSpec, fin5_val3, ext5_toModel_add, ext5_toModel_mul]; ring
  exact ⟨f5, s5, by clear * - hfs hf0 hf1 hf2 hf3 hf4 hf5; omega, by clear * - hss hs0 hs1 hs2 hs3 hs4 hs5; omega,
    by clear * - hpc5; omega,
    ⟨hr3_5, by rw [hm5, memWrite_same, hEq3],
     fun x ⟨hx3, hx10⟩ => by rw [hm5, memWrite_ne hx3, hm4, hm3, memWrite_ne hx10, hm2, memWrite_ne hx10, hm1, memWrite_ne hx10, hm0, memWrite_ne hx10, hssEq.2.2]⟩, hrun5⟩

/-- Helper: execute `kBlock 4` (`23` instrs). -/
private theorem exec_qm_k4 {pc outBase : Nat} {a b : Fin 5 → GoldilocksExt5}
    (hout : outBase + 5 < 65536)
    (hcode : CodeAt prog pc
      (emitSetReg 1 0 ++
       [insLoadMem (StdRam.S0 + 0), insExt5MulMem (StdRam.S5 + 4), insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 1), insExt5MulMem (StdRam.S5 + 3), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 2), insExt5MulMem (StdRam.S5 + 2), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 3), insExt5MulMem (StdRam.S5 + 1), insExt5AddMem StdRam.S10, insStoreMem StdRam.S10] ++
       [insLoadMem (StdRam.S0 + 4), insExt5MulMem (StdRam.S5 + 0), insExt5AddMem StdRam.S10] ++
       [insMovToR0 3, insMovFromR0 1, insStoreMem 4])) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 23)
      (fun st => st.r3 = Goldilocks.ofNat outBase ∧
        (∀ i : Fin 5, st.mem (StdRam.S0 + i.val) = a i) ∧
        (∀ j : Fin 5, st.mem (StdRam.S5 + j.val) = b j))
      (fun st0 st1 => st1.r3 = Goldilocks.ofNat outBase ∧
        st1.mem (outBase + 4) = quintMulSpec a b 4 ∧
        MemAgreeOn (fun x => x ≠ outBase + 4 ∧ x ≠ StdRam.S10) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hA, hB⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have ⟨p5, hcSt, l5⟩ := codeAt_peel_qm hcode (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 20) (ny := 3) rfl
  have ⟨p4, hcT4, l4⟩ := codeAt_peel_qm p5 l5 (nx := 17) (ny := 3) rfl
  have ⟨p3, hcT3, l3⟩ := codeAt_peel_qm p4 l4 (nx := 13) (ny := 4) rfl
  have ⟨p2, hcT2, l2⟩ := codeAt_peel_qm p3 l3 (nx := 9) (ny := 4) rfl
  have ⟨p1, hcT1, l1⟩ := codeAt_peel_qm p2 l2 (nx := 5) (ny := 4) rfl
  have ⟨hcSR, hcT0, _⟩ := codeAt_peel_qm p1 l1 (nx := 2) (ny := 3) rfl
  obtain ⟨fs, ss, hfs, hss, hpcs, hqs, hruns⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcSR fuel st0 hpc trivial hrun0
  have hssEq : ss.r1 = Goldilocks.ofNat 0 ∧ ss.r3 = Goldilocks.ofNat outBase ∧ ss.mem = st0.mem := by
    simp only [hqs, VmState.setReg, hr3, and_self]
  obtain ⟨f0, s0, hf0, hs0, hpc0, ⟨hr1_0, hr3_0, hm0⟩, hrun0'⟩ :=
    exec_qm_mulSt (va := a 0) (vb := b 4) (by decide) (by decide) (by decide) hcT0 fs ss hpcs ⟨hssEq.1, by rw [hssEq.2.2]; exact hA 0, by rw [hssEq.2.2]; exact hB 4⟩ hruns
  obtain ⟨f1, s1, hf1, hs1, hpc1, ⟨hr1_1, hr3_1, hm1⟩, hrun1⟩ :=
    exec_qm_mulAddSt (va := a 1) (vb := b 3) (vacc := a 0 * b 4) (by decide) (by decide) (by decide) hcT1 f0 s0 (by clear * - hpc0; omega)
      ⟨hr1_0, by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 1,
       by rw [hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 3, by rw [hm0, memWrite_same]⟩ hrun0'
  obtain ⟨f2, s2, hf2, hs2, hpc2, ⟨hr1_2, hr3_2, hm2⟩, hrun2⟩ :=
    exec_qm_mulAddSt (va := a 2) (vb := b 2) (vacc := a 1 * b 3 + a 0 * b 4) (by decide) (by decide) (by decide) hcT2 f1 s1 (by clear * - hpc1; omega)
      ⟨hr1_1, by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 2,
       by rw [hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 2, by rw [hm1, memWrite_same]⟩ hrun1
  obtain ⟨f3, s3, hf3, hs3, hpc3, ⟨hr1_3, hr3_3, hm3⟩, hrun3⟩ :=
    exec_qm_mulAddSt (va := a 3) (vb := b 1) (vacc := a 2 * b 2 + (a 1 * b 3 + a 0 * b 4)) (by decide) (by decide) (by decide) hcT3 f2 s2 (by clear * - hpc2; omega)
      ⟨hr1_2, by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 3,
       by rw [hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 1, by rw [hm2, memWrite_same]⟩ hrun2
  obtain ⟨f4, s4, hf4, hs4, hpc4, ⟨_, hr3_4, he4, hm4⟩, hrun4⟩ :=
    exec_qm_mulAdd (va := a 4) (vb := b 0) (vacc := a 3 * b 1 + (a 2 * b 2 + (a 1 * b 3 + a 0 * b 4))) (by decide) (by decide) (by decide) hcT4 f3 s3 (by clear * - hpc3; omega)
      ⟨hr1_3, by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hA 4,
       by rw [hm3, memWrite_ne (by decide), hm2, memWrite_ne (by decide), hm1, memWrite_ne (by decide), hm0, memWrite_ne (by decide), hssEq.2.2]; exact hB 0,
       by rw [hm3, memWrite_same]⟩ hrun3
  have hr3_4' : s4.r3 = Goldilocks.ofNat outBase := by rw [hr3_4, hr3_3, hr3_2, hr3_1, hr3_0, hssEq.2.1]
  obtain ⟨f5, s5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_movToR0 3 (by decide) (codeAt_head hcSt) f4 s4 (by clear * - hpc4; omega) trivial hrun4
  obtain ⟨f6, s6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_movFromR0 1 (by decide) (codeAt_head (codeAt_tail hcSt)) f5 s5 hpc5 trivial hrun5
  obtain ⟨f7, s7, hf7, hs7, hpc7, ⟨_, hq7⟩, hrun7⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcSt))) f6 s6 hpc6 trivial hrun6
  have hEq4 : a 4 * b 0 + (a 3 * b 1 + (a 2 * b 2 + (a 1 * b 3 + a 0 * b 4))) = quintMulSpec a b 4 := by
    apply toModel_injective; simp only [quintMulSpec, fin5_val4, ext5_toModel_add, ext5_toModel_mul]; ring
  exact ⟨f7, s7, by clear * - hfs hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7; omega, by clear * - hss hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7; omega,
    by clear * - hpc7; omega,
    ⟨by simp only [hq7, hq6, hq5, VmState.setReg, hr3_4'],
     by simp only [hq7, hq6, hq5, VmState.setReg, VmState.getReg, hr3_4', add_qm (a := outBase) (b := 4) (by omega), memWrite_same, he4, hEq4],
     fun x ⟨hx4, hx10⟩ => by
       simp only [hq7, hq6, hq5, VmState.setReg, VmState.getReg, hr3_4', add_qm (a := outBase) (b := 4) (by omega)]
       rw [memWrite_ne hx4, hm4, hm3, memWrite_ne hx10, hm2, memWrite_ne hx10, hm1, memWrite_ne hx10, hm0, memWrite_ne hx10, hssEq.2.2]⟩, hrun7⟩

/-- **Certified `sub_quint_mul` (`197` instrs, in-place aliasing safe!):**
Given `ARG0 = addrA`, `ARG1 = addrB`, `ARG2 = addrOut` (disjoint from `StdRam.S0..S15`, while
`addrOut` MAY freely alias `addrA` or `addrB`!), ANY accepting execution of `emitSubQuintMul`:
1. Writes `MEM[addrOut + k] = quintMulSpec a b k` (`== (coordMul 5 (basisTable Goldilocks) aArr bArr)[k]`)
   for every `k : Fin 5`,
2. Returns to `retPc`, and
3. Preserves all RAM outside `[addrOut .. addrOut + 5)` and `StdRam.S0..S15`! -/
theorem exec_subQuintMul {pc retPc addrA addrB addrOut : Nat} {a b : Fin 5 → GoldilocksExt5}
    (hret : retPc < Goldilocks.order)
    (hA : addrA + 5 < 65536) (hB : addrB + 5 < 65536) (hOut : addrOut + 5 < 65536)
    (hADisj : ∀ i < 5, ∀ j < 16, addrA + i ≠ StdRam.S0 + j)
    (hBDisj : ∀ i < 5, ∀ j < 16, addrB + i ≠ StdRam.S0 + j)
    (hOutDisj : ∀ i < 5, ∀ j < 16, addrOut + i ≠ StdRam.S0 + j)
    (hcode : CodeAt prog pc emitSubQuintMul) :
    ExecLeadsP prog pubIo memSize tape pc retPc
      (fun st => st.r3 = Goldilocks.ofNat retPc ∧
        (st.mem Ram.ARG0).c0 = Goldilocks.ofNat addrA ∧
        (st.mem Ram.ARG1).c0 = Goldilocks.ofNat addrB ∧
        (st.mem Ram.ARG2).c0 = Goldilocks.ofNat addrOut ∧
        (∀ i : Fin 5, st.mem (addrA + i.val) = a i) ∧
        (∀ j : Fin 5, st.mem (addrB + j.val) = b j))
      (fun st0 st1 =>
        (∀ k : Fin 5, st1.mem (addrOut + k.val) = quintMulSpec a b k) ∧
        MemAgreeOn (fun x => ¬ (addrOut ≤ x ∧ x < addrOut + 5) ∧ ¬ (StdRam.S0 ≤ x ∧ x < StdRam.S0 + 16)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hr3, hArg0, hArg1, hArg2, hMemA, hMemB⟩ hrun0
  have hSR : (emitSetReg 1 0).length = 2 := emitSetReg_10_len
  have hlen := emitSubQuintMul_length
  unfold emitSubQuintMul at hcode hlen
  have ⟨p8, hcEpi, l8⟩ := codeAt_peel_qm hcode hlen (nx := 192) (ny := 5) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p7, hcK4, l7⟩ := codeAt_peel_qm p8 l8 (nx := 169) (ny := 23) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p6, hcK3, l6⟩ := codeAt_peel_qm p7 l7 (nx := 144) (ny := 25) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p5, hcK2, l5⟩ := codeAt_peel_qm p6 l6 (nx := 119) (ny := 25) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p4, hcK1, l4⟩ := codeAt_peel_qm p5 l5 (nx := 94) (ny := 25) (by simp only [List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨p3, hcK0, l3⟩ := codeAt_peel_qm p4 l4 (nx := 71) (ny := 23) rfl
  have ⟨p2, hcLdO, l2⟩ := codeAt_peel_qm p3 l3 (nx := 69) (ny := 2) rfl
  have ⟨p1, hcBufB, l1⟩ := codeAt_peel_qm p2 l2 (nx := 37) (ny := 32) (by simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil, hSR])
  have ⟨hcPro, hcBufA, _⟩ := codeAt_peel_qm p1 l1 (nx := 5) (ny := 32) (by simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil, hSR])
  clear hcode hlen p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  -- 1. Prologue (`pc .. pc + 5`): save RA in `S15`:
  have ⟨hcProSR, hcPro3, _⟩ := codeAt_peel_qm hcPro (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 2) (ny := 3) rfl
  obtain ⟨fp0, sp0, hfp0, hsp0, hpcp0, hqp0, hrunp0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcProSR fuel st0 hpc trivial hrun0
  obtain ⟨fp1, sp1, hfp1, hsp1, hpcp1, hqp1, hrunp1⟩ := exec_movToR0 3 (by decide) (codeAt_head hcPro3) fp0 sp0 hpcp0 trivial hrunp0
  obtain ⟨fp2, sp2, hfp2, hsp2, hpcp2, hqp2, hrunp2⟩ := exec_ext5FromR0 (codeAt_head (codeAt_tail hcPro3)) fp1 sp1 hpcp1 trivial hrunp1
  obtain ⟨fp3, sp3, hfp3, hsp3, hpcp3, ⟨_, hqp3⟩, hrunp3⟩ := exec_storeMem (codeAt_head (codeAt_tail (codeAt_tail hcPro3))) fp2 sp2 hpcp2 trivial hrunp2
  have hsp3Eq : sp3.r1 = Goldilocks.ofNat 0 ∧ sp3.mem = memWrite st0.mem StdRam.S15 (GoldilocksExt5.embed (Goldilocks.ofNat retPc)) := by
    simp only [hqp3, hqp2, hqp1, hqp0, VmState.setReg, VmState.getReg, hr3, zadd_qm (a := StdRam.S15) (by decide), and_self]
  -- 2. Buffer `a` into `S0..S4` (`pc + 5 .. pc + 37`) & `b` into `S5..S9` (`pc + 37 .. pc + 69`):
  obtain ⟨fa, sa, hfa, hsa, hpca, ⟨hr1a, hS0a, hFra⟩, hruna⟩ :=
    exec_qm_buf5 (vals := a) (by decide) hA (by decide) (fun i hi j hj => (hADisj j hj i (by omega)).symm) hcBufA fp3 sp3 (by clear * - hpcp3; omega)
      ⟨hsp3Eq.1, by rw [hsp3Eq.2, memWrite_ne (by decide), hArg0],
       fun i => by rw [hsp3Eq.2, memWrite_ne (show addrA + i.val ≠ StdRam.S15 from hADisj i.val i.isLt 15 (by decide))]; exact hMemA i⟩ hrunp3
  obtain ⟨fb, sb, hfb, hsb, hpcb, ⟨hr1b, hS5b, hFrb⟩, hrunb⟩ :=
    exec_qm_buf5 (vals := b) (by decide) hB (by decide)
      (fun i hi j hj => fun h => hBDisj j hj (5 + i) (by omega) (by unfold StdRam.S0 StdRam.S5 at *; omega)) hcBufB fa sa hpca
      ⟨hr1a, by rw [hFra Ram.ARG1 (by unfold Ram.ARG1 StdRam.S0; omega), hsp3Eq.2, memWrite_ne (by decide), hArg1],
       fun j => by rw [hFra (addrB + j.val) (fun ⟨h1, h2⟩ => hBDisj j.val j.isLt (addrB + j.val - StdRam.S0) (by omega) (by omega)),
         hsp3Eq.2, memWrite_ne (show addrB + j.val ≠ StdRam.S15 from hBDisj j.val j.isLt 15 (by decide))]; exact hMemB j⟩ hruna
  -- 3. Load `addrOut` into `r3` (`pc + 69 .. pc + 71`):
  obtain ⟨fo0, so0, hfo0, hso0, hpco0, ⟨_, hqo0⟩, hruno0⟩ := exec_loadMem (codeAt_head hcLdO) fb sb hpcb trivial hrunb
  obtain ⟨fo1, so1, hfo1, hso1, hpco1, hqo1, hruno1⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcLdO)) fo0 so0 hpco0 trivial hruno0
  have hso1Eq : so1.r1 = Goldilocks.ofNat 0 ∧ so1.r3 = Goldilocks.ofNat addrOut ∧ so1.mem = sb.mem := by
    have hArg2b : (sb.mem Ram.ARG2).c0 = Goldilocks.ofNat addrOut := by
      rw [hFrb Ram.ARG2 (by unfold Ram.ARG2 StdRam.S5; omega), hFra Ram.ARG2 (by unfold Ram.ARG2 StdRam.S0; omega),
          hsp3Eq.2, memWrite_ne (by decide), hArg2]
    simp only [hqo1, hqo0, VmState.setReg, hr1b, zadd_qm (a := Ram.ARG2) (by decide), hArg2b, and_self]
  have hS0_o1 : ∀ i : Fin 5, so1.mem (StdRam.S0 + i.val) = a i := fun i => by
    rw [hso1Eq.2.2, hFrb _ (by unfold StdRam.S0 StdRam.S5; omega)]; exact hS0a i
  have hS5_o1 : ∀ j : Fin 5, so1.mem (StdRam.S5 + j.val) = b j := fun j => by rw [hso1Eq.2.2]; exact hS5b j
  -- 4. Execute `kBlock 0..4` (`pc + 71 .. pc + 192`):
  obtain ⟨fk0, sk0, hfk0, hsk0, hpck0, ⟨hr3_k0, hOut0, hFrk0⟩, hrunk0⟩ :=
    exec_qm_k0 hOut (fun i hi j hj => hOutDisj i hi j (by omega)) hcK0 fo1 so1 (by clear * - hpco1; omega)
      ⟨hso1Eq.1, hso1Eq.2.1, hS0_o1, hS5_o1⟩ hruno1
  have hS0_k0 : ∀ i : Fin 5, sk0.mem (StdRam.S0 + i.val) = a i := fun i => by
    rw [hFrk0 _ ⟨(hOutDisj 0 (by decide) i.val (by omega)).symm, by unfold StdRam.S0 StdRam.S10; omega, by unfold StdRam.S0 StdRam.S11; omega⟩]; exact hS0_o1 i
  have hS5_k0 : ∀ j : Fin 5, sk0.mem (StdRam.S5 + j.val) = b j := fun j => by
    rw [hFrk0 _ ⟨fun h => hOutDisj 0 (by decide) (5 + j.val) (by omega) (by unfold StdRam.S0 StdRam.S5 at *; omega), by unfold StdRam.S5 StdRam.S10; omega, by unfold StdRam.S5 StdRam.S11; omega⟩]; exact hS5_o1 j
  obtain ⟨fk1, sk1, hfk1, hsk1, hpck1, ⟨hr3_k1, hOut1, hFrk1⟩, hrunk1⟩ :=
    exec_qm_k1 hOut hcK1 fk0 sk0 hpck0 ⟨hr3_k0, hS0_k0, hS5_k0⟩ hrunk0
  have hS0_k1 : ∀ i : Fin 5, sk1.mem (StdRam.S0 + i.val) = a i := fun i => by
    rw [hFrk1 _ ⟨(hOutDisj 1 (by decide) i.val (by omega)).symm, by unfold StdRam.S0 StdRam.S10; omega, by unfold StdRam.S0 StdRam.S11; omega⟩]; exact hS0_k0 i
  have hS5_k1 : ∀ j : Fin 5, sk1.mem (StdRam.S5 + j.val) = b j := fun j => by
    rw [hFrk1 _ ⟨fun h => hOutDisj 1 (by decide) (5 + j.val) (by omega) (by unfold StdRam.S0 StdRam.S5 at *; omega), by unfold StdRam.S5 StdRam.S10; omega, by unfold StdRam.S5 StdRam.S11; omega⟩]; exact hS5_k0 j
  obtain ⟨fk2, sk2, hfk2, hsk2, hpck2, ⟨hr3_k2, hOut2, hFrk2⟩, hrunk2⟩ :=
    exec_qm_k2 hOut hcK2 fk1 sk1 hpck1 ⟨hr3_k1, hS0_k1, hS5_k1⟩ hrunk1
  have hS0_k2 : ∀ i : Fin 5, sk2.mem (StdRam.S0 + i.val) = a i := fun i => by
    rw [hFrk2 _ ⟨(hOutDisj 2 (by decide) i.val (by omega)).symm, by unfold StdRam.S0 StdRam.S10; omega, by unfold StdRam.S0 StdRam.S11; omega⟩]; exact hS0_k1 i
  have hS5_k2 : ∀ j : Fin 5, sk2.mem (StdRam.S5 + j.val) = b j := fun j => by
    rw [hFrk2 _ ⟨fun h => hOutDisj 2 (by decide) (5 + j.val) (by omega) (by unfold StdRam.S0 StdRam.S5 at *; omega), by unfold StdRam.S5 StdRam.S10; omega, by unfold StdRam.S5 StdRam.S11; omega⟩]; exact hS5_k1 j
  obtain ⟨fk3, sk3, hfk3, hsk3, hpck3, ⟨hr3_k3, hOut3, hFrk3⟩, hrunk3⟩ :=
    exec_qm_k3 hOut hcK3 fk2 sk2 hpck2 ⟨hr3_k2, hS0_k2, hS5_k2⟩ hrunk2
  have hS0_k3 : ∀ i : Fin 5, sk3.mem (StdRam.S0 + i.val) = a i := fun i => by
    rw [hFrk3 _ ⟨(hOutDisj 3 (by decide) i.val (by omega)).symm, by unfold StdRam.S0 StdRam.S10; omega⟩]; exact hS0_k2 i
  have hS5_k3 : ∀ j : Fin 5, sk3.mem (StdRam.S5 + j.val) = b j := fun j => by
    rw [hFrk3 _ ⟨fun h => hOutDisj 3 (by decide) (5 + j.val) (by omega) (by unfold StdRam.S0 StdRam.S5 at *; omega), by unfold StdRam.S5 StdRam.S10; omega⟩]; exact hS5_k2 j
  obtain ⟨fk4, sk4, hfk4, hsk4, hpck4, ⟨_, hOut4, hFrk4⟩, hrunk4⟩ :=
    exec_qm_k4 hOut hcK4 fk3 sk3 hpck3 ⟨hr3_k3, hS0_k3, hS5_k3⟩ hrunk3
  -- 5. Epilogue (`pc + 192 .. pc + 197`): restore RA from `S15` and `ret`:
  have ⟨hcEpiSR, hcEpi3, _⟩ := codeAt_peel_qm hcEpi (by simp only [List.length_append, List.length_cons, List.length_nil, hSR]) (nx := 2) (ny := 3) rfl
  obtain ⟨fe0, se0, hfe0, hse0, hpce0, hqe0, hrune0⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) hcEpiSR fk4 sk4 hpck4 trivial hrunk4
  obtain ⟨fe1, se1, hfe1, hse1, hpce1, ⟨_, hqe1⟩, hrune1⟩ := exec_loadMem (codeAt_head hcEpi3) fe0 se0 hpce0 trivial hrune0
  obtain ⟨fe2, se2, hfe2, hse2, hpce2, hqe2, hrune2⟩ := exec_movFromR0 3 (by decide) (codeAt_head (codeAt_tail hcEpi3)) fe1 se1 hpce1 trivial hrune1
  have hS15_k4 : sk4.mem StdRam.S15 = GoldilocksExt5.embed (Goldilocks.ofNat retPc) := by
    rw [hFrk4 _ ⟨fun h => hOutDisj 4 (by decide) 15 (by decide) (by unfold StdRam.S0 StdRam.S15 at *; omega), by decide⟩,
        hFrk3 _ ⟨fun h => hOutDisj 3 (by decide) 15 (by decide) (by unfold StdRam.S0 StdRam.S15 at *; omega), by decide⟩,
        hFrk2 _ ⟨fun h => hOutDisj 2 (by decide) 15 (by decide) (by unfold StdRam.S0 StdRam.S15 at *; omega), by decide, by decide⟩,
        hFrk1 _ ⟨fun h => hOutDisj 1 (by decide) 15 (by decide) (by unfold StdRam.S0 StdRam.S15 at *; omega), by decide, by decide⟩,
        hFrk0 _ ⟨fun h => hOutDisj 0 (by decide) 15 (by decide) (by unfold StdRam.S0 StdRam.S15 at *; omega), by decide, by decide⟩,
        hso1Eq.2.2, hFrb _ (by unfold StdRam.S15 StdRam.S5; omega), hFra _ (by unfold StdRam.S15 StdRam.S0; omega),
        hsp3Eq.2, memWrite_same]
  have hse2Eq : se2.r3 = Goldilocks.ofNat retPc ∧ se2.mem = sk4.mem := by
    simp only [hqe2, hqe1, hqe0, VmState.setReg, zadd_qm (a := StdRam.S15) (by decide), hS15_k4, GoldilocksExt5.embed, and_self]
  obtain ⟨fe3, se3, hfe3, hse3, hpce3, hqe3, hrune3⟩ :=
    exec_ret hret (codeAt_head (codeAt_tail (codeAt_tail hcEpi3))) fe2 se2 hpce2 hse2Eq.1 hrune2
  have hme3 : se3.mem = sk4.mem := by rw [hqe3, hse2Eq.2]
  exact ⟨fe3, se3,
    by clear * - hfp0 hfp1 hfp2 hfp3 hfa hfb hfo0 hfo1 hfk0 hfk1 hfk2 hfk3 hfk4 hfe0 hfe1 hfe2 hfe3; omega,
    by clear * - hsp0 hsp1 hsp2 hsp3 hsa hsb hso0 hso1 hsk0 hsk1 hsk2 hsk3 hsk4 hse0 hse1 hse2 hse3; omega,
    hpce3,
    ⟨fun k => by
      rw [hme3]
      fin_cases k
      · rw [hFrk4 _ ⟨by omega, hOutDisj 0 (by decide) 10 (by decide)⟩,
            hFrk3 _ ⟨by omega, hOutDisj 0 (by decide) 10 (by decide)⟩,
            hFrk2 _ ⟨by omega, hOutDisj 0 (by decide) 10 (by decide), hOutDisj 0 (by decide) 11 (by decide)⟩,
            hFrk1 _ ⟨by omega, hOutDisj 0 (by decide) 10 (by decide), hOutDisj 0 (by decide) 11 (by decide)⟩, hOut0]; rfl
      · rw [hFrk4 _ ⟨by omega, hOutDisj 1 (by decide) 10 (by decide)⟩,
            hFrk3 _ ⟨by omega, hOutDisj 1 (by decide) 10 (by decide)⟩,
            hFrk2 _ ⟨by omega, hOutDisj 1 (by decide) 10 (by decide), hOutDisj 1 (by decide) 11 (by decide)⟩, hOut1]; rfl
      · rw [hFrk4 _ ⟨by omega, hOutDisj 2 (by decide) 10 (by decide)⟩,
            hFrk3 _ ⟨by omega, hOutDisj 2 (by decide) 10 (by decide)⟩, hOut2]; rfl
      · rw [hFrk4 _ ⟨by omega, hOutDisj 3 (by decide) 10 (by decide)⟩, hOut3]; rfl
      · exact hOut4,
     fun x ⟨hxOut, hxS⟩ => by
      rw [hme3,
          hFrk4 x ⟨by omega, by unfold StdRam.S0 StdRam.S10 at *; omega⟩,
          hFrk3 x ⟨by omega, by unfold StdRam.S0 StdRam.S10 at *; omega⟩,
          hFrk2 x ⟨by omega, by unfold StdRam.S0 StdRam.S10 at *; omega, by unfold StdRam.S0 StdRam.S11 at *; omega⟩,
          hFrk1 x ⟨by omega, by unfold StdRam.S0 StdRam.S10 at *; omega, by unfold StdRam.S0 StdRam.S11 at *; omega⟩,
          hFrk0 x ⟨by omega, by unfold StdRam.S0 StdRam.S10 at *; omega, by unfold StdRam.S0 StdRam.S11 at *; omega⟩,
          hso1Eq.2.2,
          hFrb x (by unfold StdRam.S0 StdRam.S5 at *; omega),
          hFra x (by omega),
          hsp3Eq.2, memWrite_ne (by unfold StdRam.S0 StdRam.S15 at *; omega)]⟩, hrune3⟩

end QuintMulProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
