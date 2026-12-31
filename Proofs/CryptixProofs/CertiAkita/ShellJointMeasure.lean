import CryptixProofs.CertiAkita.ShellJointConflict
import CryptixProofs.CertiAkita.ShellMatch

/-!
# Joint records on one measured parent

Run the counted two-response experiment once per live coordinate.
Keep its actual slot, both fresh digest values and both measured
responses. Each run must select its own prescribed lane at the same
site. The original oracle is common across runs. No projection onto a
known response is used. A product models fresh preparations across
coordinates, never a copy of the post-measurement state.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128 Fp128.UnitShell ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram (Slot)
open scoped Classical

/-- The index is supplied to the lane selector. Its selected site may
depend on the final packet. A mismatch with the measured lane fails. -/
structure Machine (p : Plan) (B W : Type) [Fintype W] where
  rows : ∀ v, Rows (atSite p v)
  limits : Site p → ℕ
  choose : Fin (2^64) → B → Lane p
  extra : B → ScalarProgram p Bool
  value : ∀ x : Lane p, B → (rows x.1).Value
  packet : W → B
  prover : Qrom.Prover (Lane p) Digest64 W
  Q : ℕ
  Nv : ℕ
  restore : Bool

abbrev Record {u : Profile} (s : Rows u) (Q : ℕ) :=
  Slot Q × Digest64 × Digest64 × s.Value × s.Value

def entry {u : Profile} {s : Rows u} {Q : ℕ} (z : Record s Q) : Pair u s.h s.n :=
  ⟨z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩

namespace Machine

variable {p : Plan} {B W : Type} [Fintype W] (M : Machine p B W)

def test (j : Fin (2^64)) :=
  ShellCost.rowCheck p M.rows M.limits (M.choose j) M.extra M.value

def Budget : Prop := ∀ j b, (M.test j b).QueryBound M.Nv

variable (H : ShellTicket.Table p) (v : Site p)

abbrev Log := Fin (M.rows v).m → Record (M.rows v) M.Q

def base := window p (keys p H) v (M.rows v).fit

def branch (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q) :=
  let x := lane p v (M.rows v).fit i
  ShellCost.result M.packet (M.choose x.2) (M.test x.2) M.value M.prover M.Q M.Nv
    M.restore H z.1 x (entry z).d (entry z).e (entry z).a (entry z).b

/-- Only distinct shell slots contribute. The three divisions are
uniform sampling of the second digest, the first digest and the slot. -/
def mass (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q) : ℝ :=
  if slot (atSite p v) (entry z).d = slot (atSite p v) (entry z).e then 0
  else M.branch H v i z / Fintype.card Digest64 / Fintype.card Digest64 / Fintype.card (Slot M.Q)

def joint (z : M.Log v) := ∏ i, M.mass H v i (z i)

theorem change_eq (i : Fin (M.rows v).m) (d : Digest64) :
    change (M.base H v) i d =
      window p (refresh p H (lane p v (M.rows v).fit i) d) v (M.rows v).fit := by
  apply Vector.ext
  intro k hk
  let j : Fin (M.rows v).m := ⟨k,hk⟩
  change (change _ _ _).get j = (window _ _ _ _).get j
  rw [change,get_ofFn,window_update]
  rfl

theorem mass_nonneg (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q) :
    0 ≤ M.mass H v i z := by
  unfold mass branch ShellCost.result
  dsimp only
  split
  · exact le_rfl
  · split <;> positivity

theorem joint_nonneg (z : M.Log v) : 0 ≤ M.joint H v z :=
  Finset.prod_nonneg (fun i _ => M.mass_nonneg H v i (z i))

variable (cost : M.Budget)
include cost

theorem support (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q)
    (present : M.mass H v i z ≠ 0) :
    let s := M.rows v
    let a := entry z
    slot (atSite p v) a.d ≠ slot (atSite p v) a.e ∧
    ∀ side, Bind.boundedCheck (atSite p v) s.h (M.limits v) s.A s.images
      (a.window (M.base H v) i side) (a.value side) = true := by
  have diff : slot (atSite p v) (entry z).d ≠ slot (atSite p v) (entry z).e :=
    fun eq => present (ite_eq_left eq)
  have branchNz : M.branch H v i z ≠ 0 := by
    intro zero
    apply present
    rw [mass,ite_eq_right diff,zero,zero_div,zero_div,zero_div]
  let x := lane p v (M.rows v).fit i
  have eq := ShellCost.result_eq M.packet (M.choose x.2) (M.test x.2) M.value
    M.prover M.Q M.Nv (cost x.2) M.restore H z.1 x (entry z).d (entry z).e
      (entry z).a (entry z).b
  have nz := right_ne_zero_of_mul (ne_of_eq_of_ne eq.symm branchNz)
  have hit := Quantum.DistinctProbe.pair_witness _ _ _
    (norm_ne_zero_iff.mp (fun zero => nz (congrArg (· ^ 2) zero |>.trans (by norm_num))))
  refine ⟨diff,?_⟩
  intro side
  dsimp only [Pair.window]
  rw [change_eq]
  cases side
  · exact ShellCost.from_pass p M.rows M.limits (M.choose x.2) M.extra M.value H x
      (entry z).d (entry z).a hit.1
  · exact ShellCost.from_pass p M.rows M.limits (M.choose x.2) M.extra M.value H x
      (entry z).e (entry z).b hit.2

theorem checked (z : M.Log v) (nz : M.joint H v z ≠ 0) :
    let s := M.rows v
    Checked s.A s.images (M.base H v) (M.limits v) (entry ∘ z) := by
  have all (i : Fin (M.rows v).m) := M.support H v cost i (z i)
    (fun e => nz (Finset.prod_eq_zero (Finset.mem_univ i) e))
  exact ⟨(M.rows v).positive,fun i => (all i).1,fun i => (all i).2⟩

theorem images (z : M.Log v) (nz : M.joint H v z ≠ 0) :
    Recover.publicImages (M.rows v).A (blocks (entry ∘ z)) = (M.rows v).images :=
  (M.checked H v cost z nz).opens

end Machine
end Cryptix.CertiAkita.Shallow.ShellJoint
