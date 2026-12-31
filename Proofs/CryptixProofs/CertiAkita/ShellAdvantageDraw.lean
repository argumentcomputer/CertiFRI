import CryptixProofs.CertiAkita.ShellAdvantage

/-!
# Fresh starts around one accepted packet

Run the prover once on the original table and retain its measured
packet, including the site it selects. For each coordinate, start a
new prover on the same table with one digest replaced. A trial must
select that same site, pass its check and change the sampled slot.
The original reply will serve as the first response at every index.

This experiment assumes the prover's initial preparation and fixed
operations can be run afresh. It never copies a measured state.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint
open ShellTicket (rate)
open Fp128.UnitShell (slot)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (proj)
open Qrom.Reprogram (before)
open scoped Classical

abbrev Packet (p : Plan) (W : Type) := ShellTicket.Register p W
abbrev Draw (p : Plan) (W : Type) := Digest64 × Packet p W

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
  (v : Site p) (H : ShellTicket.Table p)

def finalState := F.prover.step F.Q (before F.prover Qrom.xor H F.Q)

/-- Joint mass of observing this register and accepting at this site. -/
def anchor (w : Packet p W) :=
  ‖proj (fun t => F.indexed.event v t.2.2 H) (finalState F H) w‖^2

theorem anchor_nonneg (w : Packet p W) : 0 ≤ anchor F v H w := sq_nonneg _

theorem anchor_sum : ∑ w, anchor F v H w = F.indexed.acceptAt v H := rfl

theorem accepted {w : Packet p W} (nz : anchor F v H w ≠ 0) :
    F.indexed.event v w.2.2 H := by
  by_contra no
  apply nz
  rw [anchor,proj,ite_eq_right no,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

variable (i : Fin (F.rows v).m)

def lane := F.indexed.target v i

def switch (d : Digest64) := Function.update H (lane F v i) d

def kept (z : Draw p W) : ℝ :=
  if slot (atSite p v) (H (lane F v i)) = slot (atSite p v) z.1 then 0
  else anchor F v (switch F v H i z.1) z.2 / Fintype.card Digest64

def chance := ∑ z, kept F v H i z

def localRate := fiber (F.indexed.acceptAt v) (lane F v i) H

theorem kept_nonneg (z : Draw p W) : 0 ≤ kept F v H i z := by
  unfold kept
  split
  · exact le_rfl
  · exact div_nonneg (anchor_nonneg ..) (Nat.cast_nonneg _)

theorem retained {z : Draw p W} (nz : kept F v H i z ≠ 0) :
    slot (atSite p v) (H (lane F v i)) ≠ slot (atSite p v) z.1 ∧
    F.indexed.event v z.2.2.2 (switch F v H i z.1) := by
  have diff : slot (atSite p v) (H (lane F v i)) ≠ slot (atSite p v) z.1 :=
    fun h => nz (ite_eq_left h)
  exact ⟨diff,accepted F v _ (w := z.2)
    (fun zero => nz (by rw [kept,ite_eq_right diff,zero,zero_div]))⟩

theorem chance_eq :
    chance F v H i = avg fun d : Digest64 =>
      if slot (atSite p v) (H (lane F v i)) = slot (atSite p v) d then 0
      else F.indexed.acceptAt v (switch F v H i d) := by
  rw [chance,Fintype.sum_prod_type,avg,Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [kept]
  split
  · rw [Finset.sum_const_zero,zero_div]
  · rw [←Finset.sum_div,anchor_sum]

theorem chance_bounds : 0 ≤ chance F v H i ∧ chance F v H i ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun _ _ => kept_nonneg ..),?_⟩
  rw [chance_eq]
  refine (avg_mono fun d => ?_).trans (avg_const 1).le
  split
  · exact zero_le_one
  · exact (F.indexed.accept_bounds v _).2

/-- Full digest dependence is allowed in the prover. The discarded
mass is bounded only by the equality probability of decoded slots. -/
theorem discard : localRate F v H i ≤ chance F v H i + rate := by
  refine le_trans ?_ (add_le_add le_rfl (ShellTicket.rare (atSite p v) (H (lane F v i))))
  rw [chance_eq,←avg_add]
  refine avg_mono fun d => ?_
  split
  · rw [zero_add]
    exact (F.indexed.accept_bounds v _).2
  · rw [add_zero];exact le_rfl

end Cryptix.CertiAkita.Shallow.ShellAdvantage
