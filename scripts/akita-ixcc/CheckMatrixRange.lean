import Ix.Cert.Akita.MatrixRange
import CheckWideCertificate
import CryptixProofs.CertiAkita.QuadSuccessorSumReceipt

/-!
# Pinned receipt through the successor range sum-checks

The caller fixes the machine, key and expected digest before sampling
the oracle. The measured prover supplies the entire stdin byte string.
A successful check leaves five claims and the fold equations open.
The three unpriced terms are retained in the stored conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.MatrixRange

open Cryptix.CertiAkita
open Cryptix.CertiBlake2b (Digest64)
open QuadSuccessor (References)
open QuadSuccessor.Radix16 (Bundle Register)
open QuadSuccessor.Radix16.RangeSum (Claims PacketData Game Received)
open LinkPath (Hash)
open LinkDigest (Space blake)
open Qrom (Prover probability xor)
open scoped Classical

def Frame.sections (f : Frame) : PacketData :=
  ⟨⟨f.prior.bytes,f.extension⟩,f.proof⟩

def input? (m : Machine) (key d stdin : ByteArray) : Option PacketData :=
  (read? stdin).bind fun f =>
    if f.prior.mode = m ∧ f.prior.key = key ∧ f.prior.digest = d then some f.sections else none

def outcome (m : Machine) (key d : ByteArray) (x : WideAir.Public)
    (stdin : ByteArray) (H : Hash) :=
  (input? m key d stdin).bind fun p => p.run x H

variable {m : Machine} {key d : ByteArray} {x : WideAir.Public}

theorem concrete (fixed : statement? m key d = some x) (stdin : ByteArray) :
    (outcome m key d x stdin blake).isSome = true ↔
      checkRangeRequest stdin = true ∧ (input? m key d stdin).isSome = true := by
  unfold outcome input? checkRangeRequest
  cases read? stdin with
  | none => simp
  | some f =>
    by_cases ok : f.prior.mode = m ∧ f.prior.key = key ∧ f.prior.digest = d
    · simp only [Option.bind_some,ite_true,and_true,ok.1,ok.2.1,ok.2.2,Option.isSome_some,
        QuadSuccessor.Radix16.RangeSum.concrete_run,pending?,fixed,Option.bind_eq_bind]
      rfl
    · simp [ok]

structure Observation (W : Type) where
  refs : References
  ledger : Hash → Register
  stdin : W → ByteArray
  later : W → Hash → Prop

variable {W : Type} (o : Observation W)

def Observation.game (m : Machine) (key d : ByteArray) (x : WideAir.Public) : Game W where
  refs := o.refs
  statement := x
  ledger := o.ledger
  bytes := fun w => (input? m key d (o.stdin w)).getD
    ⟨⟨⟨.empty,.empty,.empty,.empty⟩,.empty⟩,.empty⟩
  later := fun w H => (input? m key d (o.stdin w)).isSome = true ∧ o.later w H

def Observation.Wrong (m : Machine) (key d : ByteArray) (x : WideAir.Public)
    (w : W) (H : Hash) :=
  o.later w H ∧ ∃ p r last, input? m key d (o.stdin w) = some p ∧
    p.bundle.run x H = some r ∧ outcome m key d x (o.stdin w) H = some last ∧
    ¬ QuadGame.Correct (o.refs.policy.source (QuadRootSplit.roots H)) r.issue.air r.issue.checked

theorem Observation.wrong_eq :
    o.Wrong m key d x = (o.game m key d x).Wrong := by
  funext w H
  apply propext
  constructor
  · rintro ⟨later,p,r,last,read,issued,yes,bad⟩
    rw [outcome,read,Option.bind_some,PacketData.run,issued,Option.bind_some] at yes
    unfold Game.Wrong
    simp only [game,read,Option.getD_some,Option.isSome_some,true_and]
    exact ⟨later,r,last,issued,yes,bad⟩
  · rintro ⟨⟨valid,later⟩,r,last,issued,yes,bad⟩
    obtain ⟨p,read⟩ := Option.isSome_iff_exists.mp valid
    simp only [game,read,Option.getD_some] at issued yes
    refine ⟨later,p,r,last,read,issued,?_,bad⟩
    rw [outcome,read,Option.bind_some,PacketData.run,issued,Option.bind_some]
    exact yes

def Bound (m : Machine) (key d : ByteArray) (x : WideAir.Public) : Prop :=
  (∀ stdin, (outcome m key d x stdin blake).isSome = true ↔
    checkRangeRequest stdin = true ∧ (input? m key d stdin).isSome = true) ∧
  ∀ {U : Type} [Fintype U] (obs : Observation U) (C : Prover Space Digest64 U)
    (Q : ℕ), Q+36 ≤ 2^64 →
    let g := obs.game m key d x
    probability C xor Q (obs.Wrong m key d x) ≤
      probability C xor Q g.experiment.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.experiment.Disputed +
      (5/128 + 1/2^19 + 1/2^15) * (((Q+36 : ℕ) : ℝ)/2^128)^2

theorem bound (fixed : statement? m key d = some x) : Bound m key d x := by
  refine ⟨concrete fixed,?_⟩
  intro U inst obs C Q cap
  rw [obs.wrong_eq]
  exact (obs.game m key d x).explicit_reduction C Q cap

theorem receipt (stdin : ByteArray) (yes : checkRangeRequest stdin = true) :
    ∃ f x last, read? stdin = some f ∧ encode f = stdin ∧
      statement? f.prior.mode f.prior.key f.prior.digest = some x ∧
      Certificate.Pinned f.prior.mode f.prior.key f.prior.digest x ∧
      outcome f.prior.mode f.prior.key f.prior.digest x stdin blake = some last ∧
      Received x f.sections last ∧ Bound f.prior.mode f.prior.key f.prior.digest x := by
  obtain ⟨f,x,last,read,bytes,fixed,ok⟩ := accepted yes
  refine ⟨f,x,last,read,bytes,fixed,Certificate.pinned fixed,?_,
    QuadSuccessor.Radix16.RangeSum.received x f.sections last ok,bound fixed⟩
  simp only [outcome,input?,read,Option.bind_some,ite_true,and_self,
    QuadSuccessor.Radix16.RangeSum.concrete_run]
  exact ok

end Ix.Cert.Akita.Wide.MatrixRange
