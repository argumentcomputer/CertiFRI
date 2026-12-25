import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMain
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain

/-!
# The batch, the column layout and the opened fixed traces of a key

The data of the concrete theorem that the key fixes:

* `keyCirc pk c`: the circuit of the `c`-th active circuit of the key's system;
* `keyK pk c`: its log trace height, the `c`-th log degree of the proof; it is the log height of
  the circuit's layer in the key's shape (`keyK_eq`);
* `keyCl pk c`: the column layout in width `keyW pk = max_c (mainWidth + stage2Width)`: the main
  columns `0, …, mainWidth - 1`, the lookup columns `mainWidth, …, mainWidth + stage2Width - 1`.
  The opened values of the honest engine and of a laid-out view (`honestOpened`, `viewVals`)
  read `cl` only through these two lists, so their rows have the widths `mainWidth` and
  `stage2Width` of the circuit, as the verifier's shape check `shapeOkZk` asks; the lists are
  duplicate-free and disjoint (`keyCl_nodup`, `keyCl_disj`);
* `keyFixed pk fv c j`: the interpolant on the trace domain of the values `fv c j` of fixed
  column `j`, mapped to the extension; its values on the trace domain are in the base field and
  its degree is below the trace height (`keyFixed_base`, `keyFixed_deg`);
* `keyData pk fv`: the batch of these;
* `keyPre pk fv`: the opened fixed traces, one entry per circuit with a fixed trace in the order
  of the circuits: for an active circuit the values of its fixed interpolants at `ζ` and at
  `g ζ`, `g` the generator of its trace domain; for an inactive one, one row of zeros. The sizes
  do not depend on the challenges (`keyPre_fixed`);
* `plainB`: the runnable check of `Circuit.PlainOk` (`plainOk_of_plainB`): the zeros, the
  multiplicities and the arguments of the lookups lie in the longest prefix of plain nodes.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Polynomial

/-! ## Plain circuits -/

/-- The runnable check of `PlainOk`. -/
def plainB {F : Type} (c : Circuit F) : Bool :=
  Admissible.circuitZerosPlainOk c && Admissible.circuitLookupsPlainOk c

theorem plainOk_of_plainB {F : Type} [FieldOps F] {c : Circuit F} (h : plainB c = true) :
    c.PlainOk := by
  unfold plainB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Admissible.plainPrefixLen c.graph.nodes, fun i hi node hget =>
    (Admissible.nodeIsPlain_iff node).mp (Admissible.plainPrefixLen_isPlain _ i hi node hget),
    fun z hz => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h1 z hz),
    fun l hl => ?_⟩
  unfold Admissible.circuitLookupsPlainOk at h2
  have hmem := Array.all_eq_true_iff_forall_mem.mp h2 l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.1, fun a ha => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hmem.2 a ha)⟩

/-! ## The batch of a key -/

section Data

variable (pk : ProvingKey)

/-- The circuit of the `c`-th active circuit. -/
def keyCirc (c : Fin (nOf pk)) : Circuit Goldilocks :=
  pk.pub.sys.circuits.getD ((activeIndices pk.pub.active).getD c 0) default

/-- The log trace height of the `c`-th active circuit. -/
def keyK (c : Fin (nOf pk)) : ℕ := pk.pub.logDegrees.getD c 0

theorem keyK_eq (c : Fin (nOf pk)) :
    keyK pk c = (keyShape pk.pub).logN ((keyShape pk.pub).lay c) :=
  (keyShape_logN_lay pk.pub c).symm

/-- The width of the batch: the widest main and lookup trace. -/
def keyW : ℕ :=
  Finset.univ.sup fun c : Fin (nOf pk) => (keyCirc pk c).mainWidth + (keyCirc pk c).stage2Width

theorem le_keyW (c : Fin (nOf pk)) :
    (keyCirc pk c).mainWidth + (keyCirc pk c).stage2Width ≤ keyW pk :=
  Finset.le_sup (f := fun c : Fin (nOf pk) => (keyCirc pk c).mainWidth +
    (keyCirc pk c).stage2Width) (Finset.mem_univ c)

/-- **The column layout of a key**: main columns first, then the lookup columns. -/
def keyCl (c : Fin (nOf pk)) : ColLayout (keyW pk) where
  main := List.ofFn fun j : Fin (keyCirc pk c).mainWidth =>
    ⟨j.val, by have := le_keyW pk c; omega⟩
  stage2 := List.ofFn fun j : Fin (keyCirc pk c).stage2Width =>
    ⟨(keyCirc pk c).mainWidth + j.val, by have := le_keyW pk c; omega⟩

theorem length_keyCl_main (c : Fin (nOf pk)) :
    (keyCl pk c).main.length = (keyCirc pk c).mainWidth := by
  simp [keyCl]

theorem length_keyCl_stage2 (c : Fin (nOf pk)) :
    (keyCl pk c).stage2.length = (keyCirc pk c).stage2Width := by
  simp [keyCl]

theorem keyCl_nodup (c : Fin (nOf pk)) : (keyCl pk c).stage2.Nodup := by
  refine List.nodup_ofFn.mpr fun a b h => Fin.ext ?_
  have := congrArg Fin.val h
  simp only at this
  omega

theorem keyCl_disj (c : Fin (nOf pk)) : ∀ i ∈ (keyCl pk c).stage2, i ∉ (keyCl pk c).main := by
  intro i hi hm
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨b, hb⟩ := List.mem_ofFn.mp hm
  have := congrArg Fin.val hb
  simp only at this
  omega

/-- The interpolant of fixed column `j` of circuit `c` on its trace domain, from the values
`fv c j`, in the extension. -/
noncomputable def keyFixed (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (c : Fin (nOf pk))
    (j : ℕ) : Fp3Model[X] :=
  (domInterp (keyK pk c) (fv c j)).map (algebraMap GoldilocksField Fp3Model)

theorem keyFixed_base (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (c : Fin (nOf pk))
    (j m : ℕ) : ∃ y : GoldilocksField, (keyFixed pk fv c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (keyK pk c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y :=
  ⟨(domInterp (keyK pk c) (fv c j)).eval (twoAdicGen (keyK pk c) ^ m), by
    rw [keyFixed, eval_map, eval₂_at_apply]⟩

theorem keyFixed_deg (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (c : Fin (nOf pk))
    (hk : keyK pk c ≤ 32) (j : ℕ) : (keyFixed pk fv c j).natDegree ≤ 2 * 2 ^ keyK pk c - 1 := by
  have h1 := natDegree_map_le (f := algebraMap GoldilocksField Fp3Model)
    (p := domInterp (keyK pk c) (fv c j))
  have h2 := natDegree_domInterp_lt hk (fv c j)
  unfold keyFixed
  omega

/-- **The batch of a key**, with the values `fv` of the fixed columns. -/
noncomputable def keyData (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) :
    NumData (nOf pk) (keyW pk) :=
  ⟨keyCirc pk, keyK pk, keyCl pk, keyFixed pk fv⟩

/-- The rows of the opened fixed trace of circuit `ci` at `ζ`. -/
noncomputable def preRows (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (ci : ℕ) (ζ : Fp3Model) :
    Array (Array Ext) :=
  let pw := (pk.pub.sys.circuits.getD ci default).preprocessedWidth
  if h : (activeIndices pk.pub.active).idxOf ci < nOf pk ∧ pk.pub.active.getD ci false = true then
    let c : Fin (nOf pk) := ⟨_, h.1⟩
    #[Array.ofFn fun j : Fin pw => eOf ((keyFixed pk fv c j).eval ζ),
      Array.ofFn fun j : Fin pw => eOf ((keyFixed pk fv c j).eval
        (algebraMap GoldilocksField Fp3Model (twoAdicGen (keyK pk c)) * ζ))]
  else #[Array.ofFn fun _ : Fin pw => GoldilocksExt3.zero]

/-- The circuits with a fixed trace, in order. -/
def preSlots : List ℕ :=
  (List.range pk.pub.sys.circuits.size).filter fun ci =>
    (pk.pub.sys.preprocessedIndices.getD ci none).isSome

/-- **The opened fixed traces of a key** at the challenges `ch`. -/
noncomputable def keyPre (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (ch : StarkChal) :
    Array (Array (Array Ext)) :=
  ((preSlots pk).map fun ci => preRows pk fv ci (GoldilocksExt3.toModel ch.zeta)).toArray

theorem sizes_preRows (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) (ci : ℕ) (ζ ζ' : Fp3Model) :
    (preRows pk fv ci ζ).map Array.size = (preRows pk fv ci ζ').map Array.size := by
  unfold preRows
  split <;> simp

theorem keyPre_fixed (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) : PreFixed (keyPre pk fv) := by
  intro ch
  simp only [keyPre, List.map_toArray, List.map_map]
  congr 1
  refine List.map_congr_left fun ci _ => ?_
  exact sizes_preRows pk fv ci _ _

end Data

end Cryptix.CertiFRI.Zk.WholeProof
