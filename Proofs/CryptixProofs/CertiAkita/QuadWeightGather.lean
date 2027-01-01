import CryptixProofs.CertiAkita.QuadWeightSpec
import CryptixProofs.CertiAkita.LinkBitsState

/-!
# Exact accumulation of weighted rows

The two nested loops for limbs and sign histograms have the same
structure. Each contributes one scalar to a designated bucket. The
lemma below charges exactly those loop iterations whose destination
equals the requested live bucket.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open QuadField (E L model model_add model_zero)
open QuadWire (Channel)

def scatter (addr : ℕ → ℕ) (val : ℕ → E) (a : Array E) (i : ℕ) :=
  a.modify (addr i) (· + val i)

private theorem scatter_get (addr : ℕ → ℕ) (val : ℕ → E) (a : Array E) (i k : ℕ)
    (live : k < a.size) :
    model ((scatter addr val a i).getD k 0) =
      model (a.getD k 0) + if addr i = k then model (val i) else 0 := by
  simp only [scatter,Array.getD_eq_getD_getElem?,Array.getElem?_modify,
    Array.getElem?_eq_getElem live]
  split
  · exact model_add ..
  · rw [add_zero]

def sweep (m : ℕ) (addr : ℕ → ℕ) (val : ℕ → E) (a : Array E) :=
  (List.range m).foldl (scatter addr val) a

theorem sweep_spec (m : ℕ) (addr : ℕ → ℕ) (val : ℕ → E) (a : Array E) :
    (sweep m addr val a).size = a.size ∧ ∀ k, k < a.size →
      model ((sweep m addr val a).getD k 0) = model (a.getD k 0) +
        ∑ i : Fin m, if addr i.val = k then model (val i.val) else 0 := by
  induction m with
  | zero => simp [sweep]
  | succ m ih =>
    have step : sweep (m+1) addr val a = scatter addr val (sweep m addr val a) m := by
      simp only [sweep,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step]
    refine ⟨by rw [scatter,Array.size_modify,ih.1],?_⟩
    intro k live
    rw [scatter_get _ _ _ _ _ (by rwa [ih.1]),ih.2 k live,Fin.sum_univ_castSucc,add_assoc]
    rfl

def gather (size n m : ℕ) (addr : ℕ → ℕ → ℕ) (val : ℕ → ℕ → E) :=
  (List.range n).foldl (fun a i => sweep m (addr i) (val i) a) (Array.replicate size 0)

theorem gather_spec (size n m : ℕ) (addr : ℕ → ℕ → ℕ) (val : ℕ → ℕ → E) :
    (gather size n m addr val).size = size ∧
    ∀ k, k < size → model ((gather size n m addr val).getD k 0) =
      ∑ i : Fin n, ∑ j : Fin m, if addr i.val j.val = k then model (val i.val j.val) else 0 := by
  induction n with
  | zero =>
    refine ⟨Array.size_replicate,?_⟩
    intro k live
    simp [gather,Array.getD_eq_getD_getElem?,live]
  | succ n ih =>
    have step : gather size (n+1) m addr val =
        sweep m (addr n) (val n) (gather size n m addr val) := by
      simp only [gather,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨count,read⟩ := sweep_spec m (addr n) (val n) (gather size n m addr val)
    rw [step]
    refine ⟨count.trans ih.1,?_⟩
    intro k live
    rw [read k (by rwa [ih.1]),ih.2 k live,Fin.sum_univ_castSucc]
    rfl

def octet (H : Channel) (seed : Digest64) (side i j : ℕ) :=
  ((H.signs seed side i)[j]?.getD 0).toNat

def histogram (H : Channel) (seed : Digest64) (side : ℕ) (ws : Array E) (n : ℕ) :=
  gather (256*88) n 88 (fun i j => 256*j + octet H seed side i j)
    (fun i _ => ws.getD i 0)

def limbs (tab ws : Array E) (axis : Array GoldilocksExt5) (n : ℕ) :=
  gather 5 n 5 (fun _ j => j) (fun i j =>
    let row := (axis.getD i GoldilocksExt5.zero).toBasis
    ws.getD i 0 * QuadKernel.bits tab (row.getD j .zero).toNat)

def total (ws : Array E) (n : ℕ) := (List.range n).foldl (fun x i => x + ws.getD i 0) 0

def readSigns (counts : Array E) (sum : E) :=
  Array.ofFn (n := LinkWire.reportCount) fun k =>
    let v := QuadKernel.selected counts k.val
    v + v - sum

private theorem fold_three {A B C : Type} (xs : List ℕ) (f : A → ℕ → A) (g : B → ℕ → B)
    (h : C → ℕ → C) (a : A) (b : B) (c : C) :
    xs.foldl (fun u i => (f u.1 i,g u.2.1 i,h u.2.2 i)) (a,b,c) =
      (xs.foldl f a,xs.foldl g b,xs.foldl h c) := by
  induction xs generalizing a b c with
  | nil => rfl
  | cons i xs ih => exact ih _ _ _

attribute [local irreducible] QuadKernel.bits QuadKernel.selected

theorem marginal_eq (H : Channel) (seed : Digest64) (side : ℕ) (tab ws : Array E)
    (axis : Array GoldilocksExt5) :
    QuadKernel.marginal H seed side tab ws axis =
      ⟨limbs tab ws axis axis.size,readSigns (histogram H seed side ws axis.size)
        (total ws axis.size)⟩ := by
  simp only [QuadKernel.marginal,LinkKernel.range_fold,pure_bind,Id.run_pure]
  let addSign := fun counts i => sweep 88 (fun j => 256*j + octet H seed side i j)
    (fun _ => ws.getD i 0) counts
  let addLimb := fun a i => sweep 5 id (fun j =>
    let row := (axis.getD i GoldilocksExt5.zero).toBasis
    ws.getD i 0 * QuadKernel.bits tab (row.getD j .zero).toNat) a
  exact congrArg (fun p : Array E × Array E × E =>
    QuadKernel.Marginal.mk p.2.1 (readSigns p.1 p.2.2))
    (fold_three (List.range axis.size) addSign addLimb (fun z i => z + ws.getD i 0)
      (Array.replicate (256*88) 0) (Array.replicate 5 0) 0)

end Cryptix.CertiAkita.QuadWeight
