import CryptixProofs.CertiAkita.BookScanWeightsActive

/-!
# Full A/B/D public-matrix sum over the field

A single base ring in the matrix is shared by A, B and D. Each
role contributes a scalar weight, and the coefficient contraction
is common to all three. All active intersections are in bounds by
the coverage proof. Inactive terms contribute zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookScan.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_add scalar_mul scalar_zero)
open BookOracle (Plan)
open BookOracle.Model (series)
open BookSetup (aColumns need)

def rowSum (p : Plan) (e : Book.Equation) (setup : Array F) (i : ℕ) :=
  series p.width fun j => scalar (cell setup (i*p.width+j)) * kernel p e j

def rowTerm (p : Plan) (e : Book.Equation) (setup : Array F) (i : ℕ) :=
  (a p e i + b p e i + d p e i) * rowSum p e setup i

def matrix (p : Plan) (e : Book.Equation) (setup : Array F) :=
  series (need p / p.width) (rowTerm p e setup)

theorem scalar_dot (p : Plan) (e : Book.Equation) (setup : Array F) (i : ℕ) :
    scalar (dot setup (prepare p e).kernel (i*p.width) p.width) = rowSum p e setup i := by
  apply scalar_scanSum
  intro j _
  rw [scalar_mul,scalar_kernel]

def columns (p : Plan) (e : Book.Equation) :=
  Array.ofFn (n := aColumns p) fun j => zColumn p (prepare p e) j.val

theorem scalar_contribution (p : Plan) (e : Book.Equation) (setup : Array F) (i : ℕ) :
    scalar (contribution p (prepare p e) (columns p e) setup i).total =
      rowTerm p e setup i := by
  simp only [contribution,Contributions.total,scalar_add,scalar_mul,scalar_dot,
    columns,scalar_aWeight,scalar_bWeight,scalar_dWeight,rowTerm,add_mul]

private theorem total_add (x y : Contributions) :
    scalar (add x y).total = scalar x.total + scalar y.total := by
  simp only [add,Contributions.total,scalar_add]
  ac_rfl

private theorem combine (f : ℕ → Contributions) (is : List ℕ) (v : Contributions) :
    scalar (is.foldl (fun x i => add x (f i)) v).total =
      scalar v.total + (is.map (fun i => scalar (f i).total)).sum := by
  induction is generalizing v with
  | nil => simp
  | cons i is ih => rw [List.foldl_cons,ih,total_add,List.map_cons,List.sum_cons,add_assoc]

theorem scalar_scan (p : Plan) (e : Book.Equation) (setup : Array F) :
    scalar (scan p (prepare p e) setup).total = matrix p e setup := by
  let f := contribution p (prepare p e) (columns p e) setup
  have h := combine f (List.range (need p / p.width)) zero
  have z : scalar zero.total = 0 := by simp only [zero,Contributions.total,scalar_zero,add_zero]
  rw [z,zero_add] at h
  refine h.trans ?_
  unfold matrix series
  exact congrArg List.sum (List.map_congr_left fun i _ => scalar_contribution p e setup i)

theorem scan_correct {profile : BookWire.Profile} {p : Plan} {e : Book.Equation}
    {setup : Array F} {r : Contributions}
    (selected : BookOracle.plan? profile e.index = some p) (ok : scan? setup p e = some r) :
    Covered p e setup ∧ scalar r.total = matrix p e setup := by
  unfold scan? at ok
  obtain ⟨_,test,done⟩ := Option.bind_eq_some_iff.mp ok
  have fit : fits p (prepare p e) setup = true := by
    unfold guard at test
    split at test
    · assumption
    · cases test
  obtain rfl := Option.some.inj done
  exact ⟨coverage selected fit,scalar_scan ..⟩

end Cryptix.CertiAkita.BookScan.Model
