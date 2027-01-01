import Cryptix.CertiAkita.BookReduced
import CryptixProofs.CertiAkita.BookOracle

/-!
# Field interpretation of the reduced structured relation

At each supported trace level the common role dimension is 64. The
negacyclic kernel pairs each challenge with the E and T coefficient
weights. The degree-one opening contributes the constant coefficient
of the same functional against the negative Z gadget.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookReduced

open Fp128 (F)
open Fp128.Ext (scalar)
open BookWire (Profile)
open BookSum (K scalar_add scalar_mul scalar_sub scalar_injective)
open BookOracle (Plan high)
open BookOracle.Model (series shift powers scalar_series scalar_kernel scalar_digits scalar_sum)
open BookRhs (basis scalar_weight)

namespace Model

def lane (e : Book.Equation) : ℕ → K :=
  shift false (scalar e.stage.prepared.alpha) 6 e.body.challenges

theorem scalar_functional (e : Book.Equation) (i : ℕ) (hi : i < 64) :
    scalar ((functional e).getD i 0) = lane e i :=
  scalar_kernel false _ 6 _ i hi

def challenge (e : Book.Equation) (c : BookSparse.Challenge) : K :=
  series 64 (fun i => lane e i * scalar (c.row.getD i 0))

theorem scalar_multiplier (e : Book.Equation) (c : BookSparse.Challenge) :
    scalar (multiplier (functional e) c) = challenge e c := by
  unfold multiplier challenge
  apply scalar_series
  intro i hi
  rw [scalar_mul,scalar_functional _ i hi]

def block (p : Plan) (tau lanes : Array F) (i : ℕ) : K :=
  let depth := p.shape.openDigits
  let radix := p.level.basis
  basis tau 0 * powers lanes (p.zLen/64+i*depth) depth radix +
    series p.innerRows (fun j => basis tau (1+j) *
      powers lanes ((p.zLen+p.eLen)/64+(i*p.innerRows+j)*depth) depth radix)

theorem scalar_cell (p : Plan) (tau lanes : Array F) (i : ℕ) :
    scalar (cell p tau lanes i) = block p tau lanes i := by
  simp only [cell,block,scalar_add,scalar_mul,scalar_weight,scalar_digits]
  apply congrArg (basis tau 0 *
    powers lanes (p.zLen/64+i*p.shape.openDigits) p.shape.openDigits p.level.basis + ·)
  apply scalar_series
  intro j _
  rw [scalar_mul,scalar_weight,scalar_digits]

def z (p : Plan) (input lanes : Array F) : K :=
  series (2^p.shape.positionBits) fun i =>
    basis (input.extract 6 (6+p.shape.positionBits)) i *
      powers lanes (i*p.shape.depth) p.shape.depth p.level.basis

theorem scalar_response (p : Plan) (input lanes : Array F) :
    scalar (response p input lanes) = z p input lanes := by
  simp only [response,z]
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_digits]

def structured (p : Plan) (e : Book.Equation) (cs : Array BookSparse.Challenge) : K :=
  let tau := e.stage.prepared.tau1
  let lanes := high e.body.challenges 6
  (cs.toList.zipIdx.map (fun pair => challenge e pair.1 * block p tau lanes pair.2)).sum -
    basis tau 0 * lane e 0 * z p e.input.point lanes

theorem scalar_evaluate (p : Plan) (e : Book.Equation) (cs : Array BookSparse.Challenge) :
    scalar (evaluate p e cs) = structured p e cs := by
  simp only [evaluate,structured,scalar_sub,scalar_mul,scalar_weight,scalar_response,
    scalar_functional e 0 (by decide),scalar_sum,List.map_map,Function.comp_def,
    scalar_multiplier,scalar_cell]

end Model

private theorem allowed (p : Plan) (xs ys : Array BookSparse.Challenge) :
    (guard (!p.level.packing && xs == ys) : Option Unit) = some () ↔
      p.level.packing = false ∧ xs = ys := by
  have h (b : Bool) : (guard b : Option Unit) = some () ↔ b = true := by cases b <;> decide
  rw [h,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]

theorem weight_iff (profile : Profile) (e : Book.Equation)
    (cs : Array BookSparse.Challenge) (x : F) :
    weight? profile e cs = some x ↔
      ∃ p, BookOracle.Inputs profile e p cs ∧ p.level.packing = false ∧
        Model.structured p e cs = scalar x := by
  constructor
  · intro ok
    obtain ⟨⟨p,rs⟩,ctx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨⟩,h,done⟩ := Option.bind_eq_some_iff.mp rest
    have hx : evaluate p e rs = x := Option.some.inj done
    obtain ⟨reduced,same⟩ := (allowed p rs cs).mp h
    rw [← same]
    exact ⟨p,BookOracle.context_iff.mp ctx,reduced,
      (Model.scalar_evaluate p e rs).symm.trans (congrArg scalar hx)⟩
  · rintro ⟨p,h,reduced,eq⟩
    refine Option.bind_eq_some_iff.mpr ⟨(p,cs),BookOracle.context_iff.mpr h,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),(allowed p cs cs).mpr ⟨reduced,rfl⟩,?_⟩
    exact congrArg some (scalar_injective ((Model.scalar_evaluate p e cs).trans eq))

end Cryptix.CertiAkita.BookReduced
