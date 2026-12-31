import CryptixProofs.CertiAkita.V7DuplexBits

/-!
# Ordered v7 tensor, commitment, and query segments

Each bad event is local to the corresponding typed answer, physical
state and request. The commitment loop uses the actual states reached
so far. It accounts separately for a positive grinding prefix before
the field challenge and the zero-difficulty shortcut.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiWHIR.Hop3Air
open V7Sample
open Cryptix.CertiFRI.Exec.Stark
variable {slots : ℕ} (init : Digest64) (f : Sponge slots)

def Fields (n : ℕ) (s : Typed) (c : State) :=
  FieldBad (answer init f s) s.nfields n c

def Draw (s : Typed) (c : State) := Fields init f 1 s c

theorem draw (s : Typed) (c : State) (clean : ¬ Draw init f s c) :
    (v7BatchChallenger.sampleExt c).1 = ((ideal init f).sampleExt s).1 ∧
      (v7BatchChallenger.sampleExt c).2.ok = true := by
  obtain ⟨field,_⟩ := (clean_succ (answer init f s) s.nfields 0 c).mp clean
  exact ((first_iff init f s c).mp field).symm

def ScheduleBad (W M : ℕ) (s : Typed) (c : State) :=
  let cols := tensorNumChallenges W
  let openings := tensorNumChallenges M
  Fields init f cols s c ∨
  Fields init f openings (sampleExtMany (ideal init f) cols s).2
    (sampleExtMany v7BatchChallenger cols c).2

attribute [local irreducible] v7BatchChallenger ideal

theorem many (n : ℕ) (s : Typed) (c : State)
    (clean : ¬ Fields init f n s c) :
    (sampleExtMany v7BatchChallenger n c).1 = (sampleExtMany (ideal init f) n s).1 ∧
    (sampleExtMany v7BatchChallenger n c).2.ok = true := by
  obtain ⟨_,live,eq⟩ := (fields_iff init f n s c).mp clean
  exact ⟨eq,by rw [advance];exact live⟩

theorem schedule (W M : ℕ) (s : Typed) (c : State)
    (clean : ¬ ScheduleBad init f W M s c) :
    (TensorSchedule.sample v7BatchChallenger c W M).1 =
      (TensorSchedule.sample (ideal init f) s W M).1 ∧
    (TensorSchedule.sample v7BatchChallenger c W M).2.ok = true := by
  obtain ⟨first,second⟩ := not_or.mp clean
  have cols := many init f _ _ _ first
  have openings := many init f _ _ _ second
  dsimp only [TensorSchedule.sample]
  rw [cols.1,openings.1]
  exact ⟨rfl,openings.2⟩

variable (p : ℕ) (roots : Array Digest64) (witnesses : Array Goldilocks)

def CommitBad (s : Typed) (c : State) : ℕ → Prop
  | 0 => c.ok = false
  | i+1 =>
    let last := commitPhase v7BatchChallenger p roots witnesses i c
    let host := commitPhase (ideal init f) p roots witnesses i s
    let a := v7BatchChallenger.observe last.2.2 (.digest (roots.getD i default))
    let b := (ideal init f).observe host.2.2 (.digest (roots.getD i default))
    let w := witnesses.getD i 0
    CommitBad s c i ∨ PowBad init f p w b a ∨
      Draw init f ((ideal init f).checkWitness b p w).2
        (v7BatchChallenger.checkWitness a p w).2

theorem commits (s : Typed) (c : State) (n : ℕ)
    (clean : ¬ CommitBad init f p roots witnesses s c n) :
    let actual := commitPhase v7BatchChallenger p roots witnesses n c
    let typed := commitPhase (ideal init f) p roots witnesses n s
    actual.1 = typed.1 ∧ actual.2.1 = typed.2.1 ∧ actual.2.2.ok = true := by
  induction n with
  | zero => exact ⟨rfl,rfl,Bool.eq_true_of_not_eq_false clean⟩
  | succ i ih =>
    rw [CommitBad] at clean
    dsimp only at clean
    obtain ⟨previous,final⟩ := not_or.mp clean
    obtain ⟨pow,field⟩ := not_or.mp final
    obtain ⟨betas,all,_⟩ := ih previous
    have check := pow_eq init f _ _ _ _ pow
    have beta := draw init f _ _ field
    dsimp only [commitPhase]
    rw [betas,all,check.1,beta.1]
    exact ⟨rfl,rfl,beta.2⟩

variable {IP CP : Type}

def TailBad (s : Typed) (c : State) (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ)
    (π : FriProof Goldilocks GoldilocksExt5 Digest64 IP CP) :=
  let W := maxWidth shape
  let M := maxOpeningsPerHeight params.logBlowup shape
  let a := (TensorSchedule.sample v7BatchChallenger c W M).2
  let b := (TensorSchedule.sample (ideal init f) s W M).2
  let pow := params.commitPowBits
  let ds := π.commitPhaseCommits
  let ws := π.commitPowWitnesses
  let n := arities.length
  let r := (commitPhase v7BatchChallenger pow ds ws n a).2.2
  let t := (commitPhase (ideal init f) pow ds ws n b).2.2
  let msg := finalMessageMulti arities π.finalPoly
  ScheduleBad init f W M s c ∨ CommitBad init f pow ds ws b a n ∨
    QueryBad init f params.queryPowBits π.queryPowWitness
      (logMaxHeight params.logBlowup shape) params.numQueries
      ((ideal init f).observeAll t msg) (v7BatchChallenger.observeAll r msg)

theorem tail (s : Typed) (c : State) (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ)
    (π : FriProof Goldilocks GoldilocksExt5 Digest64 IP CP)
    (clean : ¬ TailBad init f s c params shape arities π) :
    transcriptTailTensorMulti v7BatchChallenger c params shape arities π =
      transcriptTailTensorMulti (ideal init f) s params shape arities π := by
  obtain ⟨sched,later⟩ := not_or.mp clean
  obtain ⟨folds,last⟩ := not_or.mp later
  have values := schedule init f _ _ s c sched
  have rounds := commits init f _ _ _ _ _ _ folds
  have bits := query init f _ _ _ _ _ _ last
  dsimp only [transcriptTailTensorMulti]
  rw [values.1,rounds.1,rounds.2.1,bits.1,bits.2]

open Cryptix.Merkle.Blake2b8Way

abbrev Opening := FriProof Goldilocks GoldilocksExt5 Digest64
    v7InputMmcs.MultiProof v7FriMmcs.MultiProof
abbrev Claims := Array (CommitmentOpening GoldilocksExt5 Digest64)

def OpeningBad (s : Typed) (c : State) (params : FriParams) (claims : Claims) (π : Opening) :=
  let msg := (claimValues claims).toList.map Observation.ext
  let shape := claimShape claims
  TailBad init f ((ideal init f).observeAll s msg) (v7BatchChallenger.observeAll c msg)
    params shape (scheduleOfShape params shape) π

theorem opening (s : Typed) (c : State) (params : FriParams) (claims : Claims) (π : Opening)
    (clean : ¬ OpeningBad init f s c params claims π) :
    verifyClaimsFromTensorMultiArity v7InputMmcs v7FriMmcs v7BatchChallenger c params claims π =
    verifyClaimsFromTensorMultiArity v7InputMmcs v7FriMmcs (ideal init f) s params claims π := by
  unfold OpeningBad at clean
  dsimp only at clean
  unfold verifyClaimsFromTensorMultiArity verifyFromTensorMultiArity verifyFromTensorWithSchedule
    transcriptFromTensorMulti
  rw [tail init f _ _ _ _ _ _ clean]

end Cryptix.CertiAkita.V7Duplex
