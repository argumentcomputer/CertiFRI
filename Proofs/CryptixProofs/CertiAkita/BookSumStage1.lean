import CryptixProofs.CertiAkita.BookSumPrefix
import CryptixProofs.CertiAkita.BookSumFinish

/-!
# Complete scalar relation for Stage 1

This theorem requires the public level, the column-then-ring tau0
coordinates and the ordered transcript fields. It describes exactly
the scalar equations carried into Stage 2, before any soundness
argument about how these challenges or virtual data were obtained.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)


def Stage1 (nv index : ℕ) (tau0 : Array F) (nodes : Array Product)
    (p : Pass) (image : F) (norm : Option Direct) (out : Endpoint) : Prop :=
  ∃ level, (levels nv)[index]? = some level ∧
    ∃ st, Prefix level tau0 nodes st ∧ Finish level st p image norm out

variable {nv index : ℕ} {tau0 : Array F} {nodes : Array Product} {p : Pass}
    {image : F} {norm : Option Direct} {out : Endpoint} {level : Level}

theorem stage1_iff :
    stage1? nv index tau0 nodes p image norm = some out ↔
      Stage1 nv index tau0 nodes p image norm out := by
  simp only [stage1?,Option.bind_eq_bind,Option.bind_eq_some_iff,initial_iff,
    finish_iff,Stage1]

theorem stage1_at (selected : (levels nv)[index]? = some level) :
    Stage1 nv index tau0 nodes p image norm out ↔
      ∃ st, Prefix level tau0 nodes st ∧ Finish level st p image norm out := by
  rw [Stage1,selected]
  constructor
  · rintro ⟨_,eq,run⟩
    obtain rfl := Option.some.inj eq
    exact run
  · exact fun run => ⟨level,rfl,run⟩

theorem Stage1.unique {other : Endpoint} (h : Stage1 nv index tau0 nodes p image norm out)
    (g : Stage1 nv index tau0 nodes p image norm other) : out = other :=
  Option.some.inj ((stage1_iff.mpr h).symm.trans (stage1_iff.mpr g))

theorem Stage1.shape (h : Stage1 nv index tau0 nodes p image norm out)
    (selected : (levels nv)[index]? = some level) :
    tau0.size = level.rounds ∧ p.bodies.size = level.rounds ∧
    out.point.size = level.rounds ∧ out.point = p.challenges ∧
    out.image = image ∧ out.physical.isSome = level.cap.isSome := by
  obtain ⟨st,pre,done⟩ := (stage1_at selected).mp h
  obtain ⟨size,dim,pt,im,cap⟩ := done.shape
  exact ⟨pre.1,size,(congrArg Array.size pt).trans dim,pt,im,cap⟩

theorem Stage1.direct {d : Direct} {cap : ℕ} (h : Stage1 nv index tau0 nodes p image (some d) out)
    (selected : (levels nv)[index]? = some level) (route : level.cap = some cap) :
    ∃ st, Prefix level tau0 nodes st ∧ st.weights.length * 8 = level.basis ∧
      d.Bounds cap ∧ (scalar (Fin.ofNat q d.square)).val = d.square ∧
      scalar (st.claim + d.merge * Fin.ofNat q d.square) =
        scalar st.claim + scalar d.merge * (d.square : K) ∧
      out.physical.map scalar = some (scalar (d.virtuals.getD 0 0) * scalar d.eta) := by
  obtain ⟨st,pre,done⟩ := (stage1_at selected).mp h
  exact ⟨st,pre,pre.shape.2.1,done.physical route⟩

/-- On the public basis-eight route the generic implementation is
exactly the stand-alone root check, including all shape checks. -/
theorem stage1_root_iff (selected : (levels nv)[index]? = some level)
    (basis : level.basis = 8) (route : level.cap = none) :
    stage1? nv index tau0 #[] p image none = some ⟨p.challenges,image,none⟩ ↔
      root level.rounds level.lowBits tau0 p.bodies p.challenges image = true := by
  rw [stage1_iff,stage1_at selected]
  constructor
  · rintro ⟨st,⟨_,ar,plan,t,read,path⟩,done⟩
    rw [basis] at plan
    change some [] = some ar at plan
    obtain rfl := Option.some.inj plan
    change State.mk t 0 [1] = st at path
    subst st
    rw [← finish_iff] at done
    rw [root,read]
    simp only [finish?,route,leaf_singleton,checked_return] at done
    exact done.1
  · intro ok
    obtain ⟨t,_,read,_,_⟩ := root_iff.mp ok
    have size := (root_shape ok).2.2.1
    refine ⟨⟨t,0,[1]⟩,⟨size,[],by simp [basis,arities?],t,read,rfl⟩,?_⟩
    rw [← finish_iff]
    rw [root,read] at ok
    simp only [finish?,route,leaf_singleton,checked_return]
    exact ⟨ok,trivial⟩

end Cryptix.CertiAkita.BookSum
