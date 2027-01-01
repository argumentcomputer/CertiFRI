import CryptixProofs.CertiAkita.DirectForkBlock

/-!
# Recovering a table from one designated change per block

The family shares an anchor. The decoder needs one lane change for
each block. An honest response equation implies exact recovery. On
arbitrary input the decoder makes no assumption about consistency
of the other messages.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)

variable {n m : ℕ} {i : Fin n} {x y : Sample n m} {family : Fin n → Sample n m}

def Ready (x : Sample n m) (family : Fin n → Sample n m) : Prop :=
  ∀ i, Adjacent i x (family i) ∧ (inverse? (x.lanes i) ((family i).lanes i)).isSome

theorem single_change {A : Type} [AddCommGroup A] (f g : Fin n → A)
    (same : ∀ j, j ≠ i → f j = g j) :
    (∑ j, f j) - (∑ j, g j) = f i - g i := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ ne
  rw [same j ne,sub_self]

theorem isolate {A : Type} [AddCommGroup A] (near : Adjacent i x y)
    (f : Fin n → Challenge → A) :
    (∑ j, f j (x.lanes j)) - (∑ j, f j (y.lanes j)) =
      f i (x.lanes i) - f i (y.lanes i) :=
  single_change _ _ (fun j diff => congrArg (f j) (near.2 j diff))

def Honest (x : Sample n m) (t : Fin n → Columns 1024 m) :=
  ∀ j k, scalar (x.output j k) =
    ∑ b, convolution (raised (x.lanes b)) (lift (t b j)) k

theorem difference {t : Fin n → Columns 1024 m}
    (near : Adjacent i x y) (left : Honest x t) (right : Honest y t) :
    Equation i x y (t i) := by
  intro j
  funext k
  rw [step_eq,minus_left,Pi.sub_apply,Pi.sub_apply]
  change _ = scalar (x.output j k) - scalar (y.output j k)
  rw [left,right]
  exact (isolate near (fun b c => convolution (raised c) (lift (t b j)) k)).symm

theorem collect_exact {t : Fin n → Columns 1024 m}
    (ok : Ready x family) (base : Honest x t) (others : ∀ i, Honest (family i) t) :
    collect? x family = some t := by
  refine collect_iff.mpr fun i => characterized.mpr ?_
  exact ⟨(ok i).1,(ok i).2,difference (ok i).1 base (others i)⟩

theorem collect_some : (collect? x family).isSome ↔ Ready x family := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨t,ok⟩ i
    have read := characterized.mp (collect_iff.mp ok i)
    exact ⟨read.1,read.2.1⟩
  · intro ok
    have each (i : Fin n) : ∃ z, recover? i x (family i) = some z := by
      obtain ⟨k,inv⟩ := Option.isSome_iff_exists.mp (ok i).2
      exact ⟨_,recover_iff.mpr ⟨(ok i).1,k,inv,rfl⟩⟩
    choose t ht using each
    exact ⟨t,collect_iff.mpr ht⟩

theorem collect_solution {t : Fin n → Columns 1024 m} (ok : collect? x family = some t) :
    Ready x family ∧ ∀ i, Equation i x (family i) (t i) :=
  ⟨collect_some.mp (Option.isSome_iff_exists.mpr ⟨_,ok⟩),
   fun i => (characterized.mp (collect_iff.mp ok i)).2.2⟩

end Cryptix.CertiAkita.Direct.Fork
