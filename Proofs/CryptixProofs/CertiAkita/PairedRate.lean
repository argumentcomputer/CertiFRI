import CryptixProofs.CertiAkita.PairedFold
import CryptixProofs.CertiAkita.FoldPairCount

/-!
# Conditional paired-fold counting on the actual carrier equations

The key contains all partials. For each key and reference table, choose
one block in one component whose difference separates the allowed
challenge words if such a block exists. The proof charges a separate
event when no such block exists. It assumes no general invertibility
property of the ring.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128
open Fp128.QuadraticRoot (Partials Side)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open scoped Classical
set_option exponentiation.threshold 512

def component (es : Partials) (side : Side) (i : Fin 8) : Poly q 64 :=
  fun k => side.pick (es.get ⟨i.val*64+k.val,by omega⟩)

def gap (a b : Partials) (side : Side) (i : Fin 8) :=
  Poly.mix (-1) (component b side i) (component a side i)

/-- Injectivity only on the 128-bit challenge support, on one block of
one projection. The block is fixed independently of the answers. -/
def Separates (a b : Partials) : Prop :=
  ∃ side i, Function.Injective (fun u : Qrom.Word =>
    Poly.mul (Sparse.candidate u.val).get (gap a b side i))

def Agrees (a b : Partials) (v : Fin 8 → Digest64) : Prop :=
  ∀ side, FirstFold.foldPartials a (batch v) side =
    FirstFold.foldPartials b (batch v) side

private theorem as_sum (n : ℕ) (f : ℕ → F) :
    Poly.sum n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [Poly.sum]
  | succ n ih =>
    rw [Poly.sum,ih,Fin.sum_univ_castSucc]
    rfl

private theorem at_coeff (a : Partials) (side : Side) (v : Fin 8 → Digest64) (k : Fin 64) :
    (FirstFold.foldPartials a (batch v) side).get k =
      ∑ i : Fin 8, Poly.mul (FirstFold.sample (v i)).get (component a side i) k := by
  let A : RingMatrix q 64 1 8 := fun _ => QuadraticResponse.polys (batch v)
  refine (Poly.Packed.row_correct A (component a side) 0 k).trans ?_
  rw [Poly.action,Poly.addRows,as_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Poly.column,i.isLt,↓reduceDIte,A,QuadraticResponse.polys,batch,get_ofFn]

private theorem folded_zero {a b : Partials} {v : Fin 8 → Digest64}
    (hit : Agrees a b v) (side : Side) (k : Fin 64) :
    (∑ i : Fin 8, Poly.mul (FirstFold.sample (v i)).get (gap a b side i) k) = 0 := by
  have eq := congrArg (fun t => Vector.get t k) (hit side)
  rw [at_coeff,at_coeff] at eq
  simp only [gap, Poly.mul_mix, Poly.mix, neg_one_mul,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,eq,neg_add_cancel]

private theorem unique {a b : Partials} (side : Side) (i : Fin 8)
    (inj : Function.Injective (fun u : Qrom.Word =>
      Poly.mul (Sparse.candidate u.val).get (gap a b side i)))
    (x y : Fin 8 → Digest64) (hx : Agrees a b x) (hy : Agrees a b y)
    (same : ∀ j, j ≠ i → (Qrom.unpack (x j)).1 = (Qrom.unpack (y j)).1) :
    (Qrom.unpack (x i)).1 = (Qrom.unpack (y i)).1 := by
  apply inj
  funext k
  have eq := (folded_zero hx side k).trans (folded_zero hy side k).symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at eq
  have rest :
      ∑ j ∈ Finset.univ.erase i, Poly.mul (FirstFold.sample (x j)).get (gap a b side j) k =
      ∑ j ∈ Finset.univ.erase i, Poly.mul (FirstFold.sample (y j)).get (gap a b side j) k := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [FirstFold.sample,same j (Finset.mem_erase.mp hj).1]
  rw [rest] at eq
  exact add_left_cancel eq

def expected (g : Grid) (t : Ticket) := QuadraticRoot.partials g t.1.point

def hit (g : Grid) (t : Ticket) (h : Answers) :=
  Separates (expected g t) t.1.es ∧ work (h 16) = true ∧
    Agrees (expected g t) t.1.es (fun j => h ⟨j.val,by omega⟩) ∧
    Agrees (expected g t) t.1.es (fun j => h ⟨8+j.val,by omega⟩)

theorem hit_rate (g : Grid) (t : Ticket) :
    FractionLE (hit g t) (1 / 2^274) := by
  by_cases good : Separates (expected g t) t.1.es
  · obtain ⟨side,i,inj⟩ := good
    refine (FoldPairCount.rate (Agrees (expected g t) t.1.es) i
      (unique side i inj)).mono_left ?_
    rintro h ⟨_,work,x,y⟩
    exact ⟨x,y,of_decide_eq_true work⟩
  · exact (FractionLE.false.mono_left (fun _ h => good h.1)).mono_right (by positivity)

end Cryptix.CertiAkita.OuterAir.Paired
