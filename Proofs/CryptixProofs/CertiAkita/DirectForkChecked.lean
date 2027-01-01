import CryptixProofs.CertiAkita.DirectForkOutput

/-!
# Applying the prefix reduction to checked labels

This trial receives all four measured labels. The second carried
column is the result of the private quotient computation. The
screen is used only to price the contribution of successful
histories. The verifier's acceptance event stays unchanged.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (F)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open TraceLine (Hash Claim)
open Cryptix.CertiAkita.Direct.Sequential (Public Packet)
open Product.Physical
open ExtractMeter (Strategy)
open ExtractRegistry (Trial World mass)
open DigitCheck (shape)
open Direct.Tail.Replay (Route Before)
open Direct.Tail.Check (base verify_iff)
open Qrom (probability xor)
open Meter (Cost)
open scoped Classical

variable {Z : Type} [Fintype Z] (x : Input) (s : Array F)
    (setupCert : QuadSetup.Receipt x.profile.capacity s)
    (front : Front) (input : Z → Packet) (cells first second : Z → Array F) (B : Strategy Z)

def screen (z : Z) (_ : Hash) (c : Claim) :=
  base (input z) s 8 (cells z) (first z) (second z) = true ∧ TraceLine.Correct (second z) c

def checkedTrial : Trial Z where
  verifier := reader front
  input := input
  later := screen s input cells first second
  decode e i := match e with
    | .first => first i.2.2
    | .second => second i.2.2
  wide := (shape .first x.profile).wide
  setup := s
  pinned := by rw [Pair.setup_width];exact setupCert
  radius := 8
  prover := B.prover
  queries := B.calls

def data (z : Z) : Pair.Observation :=
  ⟨input z,cells z,first z,second z⟩

theorem check_run :
    Pair.Run (checkedTrial x s setupCert front input cells first second B) x cells B
      (data input cells first second) := ⟨rfl,le_rfl,rfl,rfl,fun _ => rfl⟩

theorem no_missing :
    let T := checkedTrial x s setupCert front input cells first second B
    ExtractRegistry.mass B.prover B.calls (unfinished T front x cells) = 0 := by
  intro T
  apply Finset.sum_eq_zero
  intro ω _
  refine ite_eq_right ?_
  intro hit
  rcases Direct.Tail.Sign.earlier_split T front x cells rfl rfl (le_refl 8) ω hit with l|r
  · have setup := (QuadSetup.receipt_iff ..).mpr setupCert
    obtain ⟨_,⟨_,_,taken⟩,miss⟩ :=
      Direct.Tail.Check.base_failure T front x cells rfl rfl setup l
    exact miss taken.1
  · obtain ⟨_,_,_,good,_,wrong⟩ := r
    exact wrong good.2

def prefixCost (progs : Pair.Programs Z) (kernel hash : Cost → ℝ) :=
  let T := checkedTrial x s setupCert front input cells first second B
  kernel (progs.one.cost B) +
    Pair.charge T front x cells (Pair.rates progs B kernel hash) + Product.Physical.allowance B.calls

theorem checked (pin : Public) (fixed : pin.input = some x)
    (progs : Pair.Programs Z) (exec : progs.Implements front x s (data input cells first second))
    (kernel hash : Cost → ℝ) (rows : Pair.Games.KernelLimit s kernel)
    (hashes : Pair.Games.DigestLimit hash) :
    probability B.prover xor B.calls (failed pin front input (screen s input cells first second)) ≤
      prefixCost x s setupCert front input cells first second B progs kernel hash := by
  let T := checkedTrial x s setupCert front input cells first second B
  have run := check_run x s setupCert front input cells first second B
  have single := (Pair.Games.one B setupCert progs.one exec.single).trans
    (rows.single B progs.one _ (exec.single.bounded B))
  have pair := Pair.charge_mono T front x cells
    (Pair.job_limit setupCert B progs exec kernel hash rows hashes)
  have upper := (run.processed front).trans (add_le_add (add_le_add le_rfl single) pair)
  have empty : ExtractRegistry.mass T.prover T.queries (unfinished T front x cells) = 0 :=
    no_missing x s setupCert front input cells first second B
  rw [empty,zero_add] at upper
  rw [with_pin pin front input _ fixed]
  exact (Product.Physical.measured T front x cells rfl (le_refl 8)).trans (add_le_add upper (signed_le B.calls))

end Cryptix.CertiAkita.Direct.Fork.Tail
