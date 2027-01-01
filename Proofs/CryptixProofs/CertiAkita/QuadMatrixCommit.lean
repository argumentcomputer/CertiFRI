import CryptixProofs.CertiAkita.QuadMatrixCommitShape
import CryptixProofs.CertiAkita.QuadMatrixCommitField

/-!
# Exact two-stage equations for the direct commitment

The existential table contains one 1024-coefficient image per source
block. Its entries are uniquely fixed by the inner equations. The
outer equations then determine all 256 output coefficients.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (F scalar scalar_injective)

structure Equations (setup cells : Array F) (m n : ℕ) (out : Array F)
    (T : Fin n → Fin 1024 → F) : Prop where
  first : ∀ b k, scalar (T b k) = innerValue setup cells m b.val k
  second : ∀ k : Fin 256, (out[k.val]?).map scalar = some (outerValue setup T k)

structure Receipt (setup cells : Array F) (m n : ℕ) (out : Array F) : Prop where
  shape : Shape setup cells m n
  size : out.size = 256
  rows : ∃ T, Equations setup cells m n out T

variable {setup cells out : Array F} {m n : ℕ} {T : Fin n → Fin 1024 → F}

theorem Equations.unique (h : Equations setup cells m n out T) :
    T = table setup cells m n := by
  funext b k
  exact scalar_injective ((h.first b k).trans (inner_formula setup cells m b.val k).symm)

attribute [local irreducible] outer innerValue outerValue

theorem computed (setup cells : Array F) (m n : ℕ) :
    Equations setup cells m n (outer setup (images setup cells m n) n).toArray
      (table setup cells m n) := by
  refine ⟨fun b k => inner_formula setup cells m b.val k,?_⟩
  intro k
  have live : k.val < (outer setup (images setup cells m n) n).toArray.size := by
    rw [Vector.size_toArray]
    exact k.isLt
  rw [Array.getElem?_eq_getElem live,Option.map_some,Vector.getElem_toArray,outer_formula]

theorem Equations.output (h : Equations setup cells m n out T) (len : out.size = 256) :
    (outer setup (images setup cells m n) n).toArray = out := by
  apply Array.ext ((Vector.size_toArray (outer setup (images setup cells m n) n)).trans len.symm)
  intro i hi hj
  let k : Fin 256 := ⟨i,hj.trans_eq len⟩
  have eq := h.second k
  change (out[i]?).map scalar = some (outerValue setup T k) at eq
  rw [Array.getElem?_eq_getElem hj,Option.map_some,h.unique] at eq
  rw [Vector.getElem_toArray]
  exact scalar_injective ((outer_formula setup cells m n k).trans (Option.some.inj eq).symm)

theorem commit?_iff (setup cells : Array F) (m n : ℕ) (out : Array F) :
    commit? setup cells m n = some out ↔ Receipt setup cells m n out := by
  rw [accepted]
  constructor
  · rintro ⟨shape,rfl⟩
    exact ⟨shape,Vector.size_toArray _,_,computed setup cells m n⟩
  · rintro ⟨shape,size,_,rows⟩
    exact ⟨shape,rows.output size⟩

end Cryptix.CertiAkita.QuadMatrixCommit
