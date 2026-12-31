import CryptixProofs.CertiAkita.BindingReduction
import Cryptix.CertiAkita.FoldRows

/-!
# A single native-ring branch from a noninteractive byte opening

Canonical gadget paths and the bound on the decoded packing response
are charged separately. The branch uses the actual root signs and
the actual opening payload. This is not a tree of root challenges.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ} [NeZero q] (p : Params q) (tries : ℕ)

def rootSigns (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q) :
    FoldExtract.Challenge p :=
  let k := ((plan p tries).start f.commitment f.point f.value a.proof.opening).key
  fun i => FoldExtract.Sign.ofFin (signIndex (H k) i.val)

theorem root_coeff (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q) :
    FoldExtract.coeff p (rootSigns p tries H f a) = (CoinsAt p tries H f a).root := by
  let k := ((plan p tries).start f.commitment f.point f.value a.proof.opening).key
  change _ = signs q (H k) p.count
  funext i
  by_cases hi : i < p.count <;>
    simp only [k,rootSigns,FoldExtract.coeff,FoldExtract.extend,signs,hi,↓reduceDIte,↓reduceIte]

def cells (w : ℕ → Fin q) : FoldRows.Table p := fun j => w j.val

theorem read_cells (I : Rows p) {w : ℕ → Fin q} (h : certified p I w) :
    FoldRows.read p (cells p w) = w := by
  funext i
  unfold FoldRows.read
  split
  · rfl
  · next hi =>
    rw [Nat.pow_succ,Nat.pow_succ] at hi
    exact (certified_padding p I h i (by omega)).symm

def admissible (cap : ℕ) (w : ℕ → Fin q) : Prop :=
  FoldRows.Canonical p (cells p w) ∧
  ∀ j, FoldExtract.Small cap (FoldRows.response p (cells p w) j)

def branchFor (cap : ℕ) (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word)
    (w : ℕ → Fin q) : Prop :=
  FoldExtract.Branch p ⟨f.commitment,a.proof.opening,f.point,f.value,cap⟩
    (FoldRows.paths p (cells p w)) (rootSigns p tries H f a)
    (FoldRows.response p (cells p w))

/-- The comparison proof recovers all nine rows, in particular the
four evaluation points needed by the quotient-lifting theorem. -/
theorem to_branch (cap : ℕ) (f : Qrom.Frame q) (a : Opening q) (H : Key p tries → Word)
    (hq : 2 < q) (half third : Fin q) (hhalf : half+half = 1)
    (hthird : third+third+third = 1)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true)
    {w : ℕ → Fin q} (auth : authentic p tries f a H w) (adm : admissible p cap w)
    (alg : Algebraic p f a.proof (CoinsAt p tries H f a) w) :
    branchFor p tries cap f a H w := by
  have fit := opening_fits p tries H f a ok
  have cert := (of_authentic p tries H f a ok auth).1
  apply FoldRows.branch _ _ _ _ half third hhalf hthird
  refine ⟨hq,fit.1,fit.2.1,adm.1,adm.2,?_⟩
  intro i α _
  rw [root_coeff, read_cells p _ cert]
  exact alg.rows _ i.isLt α

def branchSuccess (cap : ℕ) (f : Qrom.Frame q) (a : Opening q)
    (H : Key p tries → Word) : Prop :=
  ∃ w, authentic p tries f a H w ∧ Algebraic p f a.proof (CoinsAt p tries H f a) w ∧
    branchFor p tries cap f a H w

def branchResidual (cap : ℕ) (f : Qrom.Frame q) (a : Opening q)
    (H : Key p tries → Word) : Prop :=
  (¬ ∃ w, authentic p tries f a H w ∧ admissible p cap w) ∨
    ambiguous p (rows p a.proof.images)

variable {W : Type} (frame : W → Qrom.Frame q) (cap : ℕ)
  (hq : 2 < q) (half third : Fin q) (hhalf : half+half = 1)
  (hthird : third+third+third = 1)

include hq hhalf hthird

theorem split_branch (out : W) (H : Key p tries → Word)
    (h : onAccept p tries frame (fun f a G => ¬branchSuccess p tries cap f a G) out H) :
    onAccept p tries frame (branchResidual p tries cap) out H ∨
    onAccept p tries frame (mismatch p tries (chosen p)) out H := by
  obtain ⟨acc,a,enc,fail⟩ := h
  by_cases bad : branchResidual p tries cap (frame out) a H
  · exact Or.inl ⟨acc,a,enc,bad⟩
  obtain ⟨w,auth,adm⟩ := of_not_not (fun h => bad (Or.inl h))
  have ok := verified p tries frame out H a acc enc
  obtain ⟨cert,carry⟩ := of_authentic p tries H _ a ok auth
  refine Or.inr ⟨acc,a,enc,?_⟩
  unfold mismatch
  dsimp only
  rw [chosen_eq p _ cert (fun h => bad (Or.inr h))]
  exact ⟨cert,carry,fun alg => fail ⟨w,auth,alg,
    to_branch p tries cap _ _ _ hq half third hhalf hthird ok auth adm alg⟩⟩

theorem branch_bound [Fintype W] (prime : Nat.Prime q)
    (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word)
    (hop : ∀ u, op u (0,0) = u) (x₀ : Key p tries) (Q : ℕ) :
    Qrom.probability A op Q (onAccept p tries frame (fun f a H => ¬branchSuccess p tries cap f a H)) ≤
      Qrom.probability A op Q (onAccept p tries frame (branchResidual p tries cap)) +
      algebraicError p Q :=
  (Qrom.probability_split A op Q _ _ _
    (split_branch p tries frame cap hq half third hhalf hthird)).trans
    (add_le_add le_rfl (mismatch_bound p tries frame prime A op hop x₀ Q (chosen p)))

end Cryptix.CertiAkita.OracleReplay.Tagged
