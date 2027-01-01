import CryptixProofs.CertiAkita.DirectExtractRepeatActive
import CryptixProofs.CertiAkita.DirectRangeFrame
import CryptixProofs.CertiAkita.DirectRangeShape
import CryptixProofs.CertiAkita.DirectTraceQrom
import CryptixProofs.CertiAkita.QuadShell

/-!
# Shared fresh attempts on either direct signed-shell domain

A site fixes a fold, profile and 64-byte seed. An acceptance predicate
may also bind any other desired prefix data. The prover runs afresh
on a one-entry-substituted full oracle, and must pass the same predicate
with a distinct decoded challenge. The theorem concerns obtaining the
neighbors. It does not assert descendant certification, compatible
source recovery or cheap preparation of the prover's state.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb measProb_nonneg measProb_le_one)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open DigitCheck (Edge)
open Qrom (Prover probability)
open scoped Classical


structure Site where
  edge : Edge
  profile : Profile
  seed : Digest64

def Site.width (v : Site) :=
  match v.edge with
  | .first => v.profile.width
  | .second => Second.blocks v.profile

def label : Edge → ByteArray
  | .first => laneTag
  | .second => "IX.Akita.PLane02".toUTF8

def Site.addr (v : Site) (i : Fin v.width) : Space :=
  ⟨label v.edge,framed [v.seed.toBytes,Fp128.le 8 i.val],by cases v.edge <;> rfl,by
    rw [DigitCheck.frame_size,DigitCheck.frame_size,Digest64.toBytes_size,
      Fp128.le_size,DigitCheck.frame_nil]
    decide⟩

theorem width_cap (v : Site) : 0 < v.width ∧ v.width ≤ 1024 := by
  obtain ⟨e,a,s⟩ := v
  cases e <;> cases a <;> simp only [Site.width,Second.blocks,Profile.width] <;> decide +kernel

theorem addr_inj (v : Site) : Function.Injective v.addr := by
  intro i j same
  have eq := DigitCheck.frame_inj (v.addr i).messageBound (congrArg Space.message same)
  simp only [List.cons.injEq] at eq
  exact Fin.ext (DigitCheck.layout_word
    (i.isLt.trans_le (width_cap v).2 |>.trans (by decide))
    (j.isLt.trans_le (width_cap v).2 |>.trans (by decide)) eq.2.1)

theorem actual (v : Site) (i : Fin v.width) :
    QuadShell.draw (blake (v.addr i)) =
      match v.edge with
      | .first => lane v.seed i.val
      | .second => Second.lane v.seed i.val := by
  obtain ⟨e,a,s⟩ := v
  cases e <;> rfl

theorem untouched (v : Site) (H : Hash) (i j : Fin v.width) (ne : j ≠ i) (d : Digest64) :
    Function.update H (v.addr i) d (v.addr j) = H (v.addr j) :=
  Function.update_of_ne (fun h => ne (addr_inj v h)) _ _

set_option exponentiation.threshold 512

def loss : ℝ := 1/2^267

theorem loss_pos : 0 < loss := by unfold loss;positivity

theorem rare (d : Digest64) :
    avg (fun y => if QuadShell.draw y = QuadShell.draw d then (1:ℝ) else 0) ≤ loss :=
  (div_le_iff₀ (by positivity : 0 < (Fintype.card Digest64:ℝ))).mpr
    (QuadShell.draw_rate (QuadShell.draw d)).sum_ite_le

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
  (v : Site) (P : W → Hash → Prop)

def acceptAt (H : Hash) :=
  measProb (fun a => P a.2.2 H) (A.step Q (Qrom.Reprogram.before A Qrom.xor H Q))

theorem average_accept :
    avg (acceptAt A Q P) = probability A Qrom.xor Q P := by
  rw [probability,avg,one_div_mul_eq_div]
  rfl

theorem bounds (H : Hash) : 0 ≤ acceptAt A Q P H ∧ acceptAt A Q P H ≤ 1 :=
  ⟨measProb_nonneg ..,measProb_le_one _ (Qrom.Reprogram.before_unit ..)⟩

/-- A substitution succeeds only if the verifier passes again and the
full 267-bit colex slot has changed. -/
def chance (H : Hash) (i : Fin v.width) :=
  avg fun y : Digest64 =>
    if QuadShell.draw y = QuadShell.draw (H (v.addr i)) then 0
    else acceptAt A Q P (Function.update H (v.addr i) y)

theorem chance_bounds (H : Hash) (i : Fin v.width) :
    0 ≤ chance A Q v P H i ∧ chance A Q v P H i ≤ 1 := by
  unfold chance
  constructor
  · refine avg_zero.symm.le.trans (avg_mono fun y => ?_)
    split
    · exact le_rfl
    · exact (bounds ..).1
  · refine (avg_mono fun y => ?_).trans (avg_const 1).le
    split
    · exact zero_le_one
    · exact (bounds ..).2

theorem discard (H : Hash) (i : Fin v.width) :
    fiber (acceptAt A Q P) (v.addr i) H ≤ chance A Q v P H i + loss := by
  refine le_trans ?_ (add_le_add le_rfl (rare (H (v.addr i))))
  rw [fiber,chance,←avg_add]
  refine avg_mono fun y => ?_
  split
  · rw [zero_add]
    exact (bounds ..).2
  · rw [add_zero]

def occupied := exposure (acceptAt A Q P) v.addr

/-- Each successful run uses one accepted anchor and a total of at
most R fresh preparations on that same anchoring table. -/
def neighbors (R : ℕ) :=
  avg fun H => acceptAt A Q P H * within R (chance A Q v P H)

attribute [local irreducible] loss acceptAt chance

theorem shared (R : ℕ) :
    (R:ℝ)*probability A Qrom.xor Q P ≤
      R*neighbors A Q v P R + (1+R*loss)*occupied A Q v P := by
  have paid := joint_lower (acceptAt A Q P) v.addr (chance A Q v P) loss R
    (fun H => (bounds ..).1) (chance_bounds A Q v P) (discard A Q v P) loss_pos
  rwa [average_accept] at paid

theorem upper : occupied A Q v P ≤ v.width := exposure_le _ _

theorem finite (R : ℕ) (pos : 0 < R) :
    probability A Qrom.xor Q P ≤ neighbors A Q v P R + (loss + 1/(R:ℝ))*occupied A Q v P := by
  have paid := shared A Q v P R
  have rp : (0:ℝ) < R := Nat.cast_pos.mpr pos
  have id : (R:ℝ)*(1/R) = 1 := by field_simp
  have eq := congrArg (fun t : ℝ => t*occupied A Q v P) id
  apply le_of_mul_le_mul_left _ rp
  linarith only [paid,eq]

end Cryptix.CertiAkita.Direct.Extract
