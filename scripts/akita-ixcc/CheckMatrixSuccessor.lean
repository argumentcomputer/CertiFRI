import CheckMatrixStdin
import CryptixProofs.CertiAkita.QuadSuccessorSecurity

/-!
# The private successor reduction for the actual stdin parser

Choose the machine, aggregation key and original output digest before
sampling the oracle. A measured prover can choose the entire frame.
The decoder checks it against those external choices. The public
checker still stops at the issue. A subsequent verifier must supply
authentication and its concrete security bounds.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Wide.MatrixStdin.Successor

open Cryptix.CertiAkita
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (blake2bWhirOracle)
open QuadRoot (Packet)
open QuadSuccessor (References Game)
open QuadField (F)
open LinkPath (Hash)
open LinkDigest (Space blake)
open Qrom (Prover probability xor)
open scoped Classical

def decode? (m : Machine) (key d stdin : ByteArray) : Option Packet :=
  (read? stdin).bind fun f =>
    if f.mode = m ∧ f.key = key ∧ f.digest = d then some f.bytes else none

def issue (m : Machine) (key d stdin : ByteArray) (H : Hash) :=
  (decode? m key d stdin).bind fun b => MatrixCertificate.request m key d b H

variable {m : Machine} {key d : ByteArray} {x : WideAir.Public}

/-- At concrete BLAKE2b-512 answers the event is exactly the existing
checker plus the caller's external frame pin. -/
theorem concrete (fixed : statement? m key d = some x) (stdin : ByteArray) :
    (issue m key d stdin blake).isSome = true ↔
      verify stdin = true ∧ (decode? m key d stdin).isSome = true := by
  unfold issue decode? verify
  cases read? stdin with
  | none => simp
  | some f =>
    by_cases ok : f.mode = m ∧ f.key = key ∧ f.digest = d
    · simp only [Option.bind_some,ite_true,(MatrixCertificate.channel_bound fixed).1,
        Option.isSome_some,and_true,ok.1,ok.2.1,ok.2.2,checkMatrixRequest]
    · simp [ok]

structure Observation (W : Type) where
  refs : References
  stdin : W → ByteArray
  later : W → Hash → Prop
  payload : W → Hash → ByteArray
  read : W → Hash → Option (Array F)

variable {W : Type} (o : Observation W)

def Observation.game (m : Machine) (key d : ByteArray) (x : WideAir.Public) : Game W where
  refs := o.refs
  air := blake2bWhirOracle
  statement := x
  bytes := fun w => (decode? m key d (o.stdin w)).getD ⟨.empty,.empty,.empty,.empty⟩
  later := fun w H => (decode? m key d (o.stdin w)).isSome = true ∧ o.later w H
  payload := o.payload
  read := o.read

def Observation.Wrong (m : Machine) (key d : ByteArray) (w : W) (H : Hash) :=
  o.later w H ∧ ∃ out, issue m key d (o.stdin w) H = some out ∧
    ¬QuadGame.Correct (o.refs.policy.source (QuadRootSplit.roots H)) out.air out.checked

theorem Observation.wrong_eq (fixed : statement? m key d = some x) :
    o.Wrong m key d = (o.game m key d x).Wrong := by
  funext w H
  have run (b : Packet) :
      MatrixCertificate.request m key d b H = QuadFold.issue blake2bWhirOracle H x b := by
    rw [MatrixCertificate.request,matrixWith,fixed]
    rfl
  simp only [Wrong,issue,Game.Wrong,game,QuadFold.Failure]
  cases decode? m key d (o.stdin w) <;> simp [run]

theorem framed_reduction [Fintype W] (fixed : statement? m key d = some x)
    (C : Prover Space Digest64 W) (Q : ℕ) (cap : Q+36 ≤ 2^64) :
    let g := o.game m key d x
    probability C xor Q (o.Wrong m key d) ≤
      probability C xor Q g.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.Disagreement + (5/128) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  rw [o.wrong_eq fixed]
  exact (o.game m key d x).explicit_reduction C Q cap

/-- Conditional security statement carried by the exported stdin receipt.
The payload and the later decision are supplied by the continuation. -/
def Bound (m : Machine) (key d : ByteArray) (x : WideAir.Public) : Prop :=
  (∀ input, (issue m key d input blake).isSome = true ↔
    verify input = true ∧ (decode? m key d input).isSome = true) ∧
  ∀ {U : Type} [Fintype U] (obs : Observation U) (C : Prover Space Digest64 U)
    (Q : ℕ), Q+36 ≤ 2^64 →
    let g := obs.game m key d x
    probability C xor Q (obs.Wrong m key d) ≤
      probability C xor Q g.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.Disagreement + (5/128) * (((Q+36 : ℕ) : ℝ)/2^128)^2

theorem bound_of_pinned (fixed : statement? m key d = some x) : Bound m key d x :=
  ⟨concrete fixed, fun obs C Q cap => framed_reduction obs fixed C Q cap⟩

/-- Constructing the witness on this receipt still requires the
actual source, setup and commitment obligations. -/
theorem receipt (stdin : ByteArray) (yes : verify stdin = true) :
    ∃ f x out k a, read? stdin = some f ∧ encode f = stdin ∧
      statement? f.mode f.key f.digest = some x ∧ Certificate.Pinned f.mode f.key f.digest x ∧
      issue f.mode f.key f.digest stdin blake = some out ∧
      QuadFold.Run blake2bWhirOracle x f.bytes blake out k a ∧
      Bound f.mode f.key f.digest x ∧
      ∀ s cells, QuadFold.SourceData s cells k out →
        QuadSetup.Receipt k.profile.capacity s ∧
        let w := QuadSuccessor.pack (QuadSuccessor.honest s cells k.profile out blake)
        QuadSuccessor.Accepts s k out blake w ∧
        ∃ cm, QuadSuccessor.Next.commit? s k.profile w = some cm := by
  obtain ⟨f,x,out,k,a,r,bytes,fixed,pin,issued,run,_,_,_,_,_,bound⟩ :=
    MatrixStdin.receipt stdin yes
  refine ⟨f,x,out,k,a,r,bytes,fixed,pin,?_,run,bound_of_pinned fixed,?_⟩
  · simp only [issue,decode?,r,Option.bind_some,ite_true,and_self,bound.1]
    exact issued
  · intro s cells h
    obtain ⟨setup,accepts⟩ := QuadSuccessor.complete run h
    exact ⟨setup,accepts,_,QuadSuccessor.Next.honest_commit cells out blake setup⟩

end Ix.Cert.Akita.Wide.MatrixStdin.Successor
