import CryptixProofs.CertiAkita.QuadSuccessorSumJoint

/-!
# One oracle from the p275 request through both range sum-checks

The premise on the successor now consists of a registered vector,
its commitment, the fold equations and five terminal openings. The
two intermediate tables and the ideal residual evaluations are not
supplied. The remaining probabilities must still be bounded.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

structure PacketData where
  bundle : Bundle
  proof : ByteArray

def PacketData.run (p : PacketData) (x : WideAir.Public) (H : Hash) :=
  (p.bundle.run x H).bind (fun r => reduce (oracle H) r p.proof)

theorem concrete_run (p : PacketData) (x : WideAir.Public) :
    p.run x blake = evaluate? x p.bundle.packet p.bundle.extension p.proof := by
  rw [PacketData.run,Bundle.run,request_blake,oracle_blake]
  rfl

structure Game (W : Type) where
  refs : References
  statement : WideAir.Public
  bytes : W → PacketData
  ledger : Hash → Register
  later : W → Hash → Prop

namespace Game

variable {W : Type} (g : Game W)

def experiment : Experiment W where
  refs := g.refs
  statement := g.statement
  bytes := fun w => (g.bytes w).bundle
  later := fun w H => g.later w H ∧ ∃ last, (g.bytes w).run g.statement H = some last
  ledger := fun G => g.ledger (hide G)

def Wrong (w : W) (H : Hash) :=
  g.later w H ∧ ∃ r last, (g.bytes w).bundle.run g.statement H = some r ∧
    reduce (oracle H) r (g.bytes w).proof = some last ∧
    ¬QuadGame.Correct (g.refs.policy.source (QuadRootSplit.roots H)) r.issue.air r.issue.checked

theorem wrong_eq : g.Wrong = g.experiment.Wrong := by
  funext w H
  apply propext
  constructor
  · rintro ⟨later,r,last,issued,yes,bad⟩
    exact ⟨⟨later,last,Option.bind_eq_some_iff.mpr ⟨r,issued,yes⟩⟩,r,issued,bad⟩
  · rintro ⟨⟨later,last,hit⟩,r,issued,bad⟩
    obtain ⟨r',read,yes⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj (read.symm.trans issued)
    exact ⟨later,_,last,read,yes,bad⟩

structure Pending (w : W) (H : Hash) (r : Request) (k : QuadRoot.Key) (s : Array F) : Prop where
  size : (vector g.experiment.ledger H r).size = length r.header.profile
  payload : commit s r.header.profile (vector g.experiment.ledger H r) = r.header.row
  equations : Equations s k r.issue H (recovered g.experiment.ledger H r k)
  opening : ∃ last, reduce (oracle H) r (g.bytes w).proof = some last ∧
    Opened r.header.profile (vector g.experiment.ledger H r) last

def Missing (w : W) (H : Hash) :=
  ∃ r k s, g.experiment.Issued w H r k ∧ Anchored g.refs s k r.issue H ∧
    ¬ g.Pending w H r k s

def SumMiss (w : W) (H : Hash) :=
  lost g.ledger g.statement (g.bytes w).bundle (g.bytes w).proof H

theorem missing_cases (w : W) (H : Hash) (bad : g.experiment.Missing w H) :
    g.Missing w H ∨ g.SumMiss w H := by
  obtain ⟨r,k,s,issued,anchor,none⟩ := bad
  by_cases h : g.Pending w H r k s
  case neg => exact .inl ⟨r,k,s,issued,anchor,h⟩
  obtain ⟨last,yes,openings⟩ := h.opening
  exact .inr ⟨r,issued.2.1,last,yes,openings,
    fun good => none ⟨h.size,h.payload,h.equations,good⟩⟩

variable [Fintype W] (C : Prover Space Digest64 W) (Q : ℕ)

theorem reduction :
    probability C xor Q g.Wrong ≤ probability C xor Q g.experiment.Unanchored +
      probability C xor Q g.Missing + probability C xor Q g.experiment.Disputed +
      (QuadFold.cost Q + Nibble.Probes.price Q + price Q) := by
  have step := g.experiment.reduction C Q
  have mix := Qrom.probability_split C xor Q _ _ _ (g.missing_cases)
  have sum : probability C xor Q g.SumMiss ≤ price Q :=
    joint g.ledger g.statement (fun w => (g.bytes w).bundle)
      (fun w => (g.bytes w).proof) C Q
  rw [wrong_eq]
  linarith only [step,mix,sum]

theorem explicit_reduction (cap : Q+36 ≤ 2^64) :
    probability C xor Q g.Wrong ≤ probability C xor Q g.experiment.Unanchored +
      probability C xor Q g.Missing + probability C xor Q g.experiment.Disputed +
      (5/128 + 1/2^19 + 1/2^15) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  rw [add_mul,add_mul]
  exact (g.reduction C Q).trans
    (add_le_add le_rfl (add_le_add (add_le_add (QuadFold.cost_le Q cap)
      (Nibble.Probes.price_le Q)) (price_le Q)))

end Game
end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
