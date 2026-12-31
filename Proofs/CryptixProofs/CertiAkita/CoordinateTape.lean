import CryptixProofs.CertiAkita.CoordinateHonest
import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamirZk

/-!
# An interactive nine-probe tape for the fp128 root equations

The common prefix fixes the statement, inputs, message and partials.
Each readout gives the actual folded response. Probe zero retains all
eight independent words. Probe i+1 adds one modulo the word size at
coordinate i only. The probes are correlated but every position has
the exact single-batch marginal.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track

open Fp128 OuterAir
open QuadraticResponse (Challenges Response)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program

abbrev Seed := Fin 8 → Qrom.Word
abbrev History := Fin 9 → Response

structure Prefix where
  setup : FirstFold.Setup
  cm : Commitment
  request : Request
  point : QuadraticRoot.Point
  msg : QuadraticRoot.Message
  inputs : FirstFold.Blocks
  partials : QuadraticRoot.Partials

def Prefix.opening (pub : Prefix) (z : Response) : FirstFold.Opening :=
  ⟨pub.msg,pub.inputs,pub.partials,z⟩

def sample (c : Seed) : Challenges :=
  Vector.ofFn fun i => Sparse.candidate (c i).val

def check (pub : Prefix) (c : Seed) (z : Response) : Prop :=
  FirstFold.checkRows pub.setup pub.cm pub.request pub.point (pub.opening z) (sample c) = true

def shift (i : Fin 8) : Equiv.Perm Seed :=
  Equiv.addRight (fun j => if j = i then 1 else 0)

def position (j : Fin 9) : Equiv.Perm Seed :=
  Fin.cases (Equiv.refl _) shift j

def probe (c : Seed) (j : Fin 9) := position j c

theorem anchor (c : Seed) : probe c 0 = c := rfl

theorem neighbor (c : Seed) (i j : Fin 8) :
    probe c i.succ j = c j + if j = i then 1 else 0 := rfl

theorem marginal (i : Fin 9) (f : Seed → ℝ) :
    avg (fun c => f (probe c i)) = avg f :=
  avg_equiv (position i) f

abbrev Tail := Fin 8 → Qrom.Word × Qrom.Word × Qrom.Word

def words : (Fin 8 → Digest64) ≃ Seed × Tail :=
  (Equiv.arrowCongr (Equiv.refl _) Qrom.words).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem deployed (ds : Fin 8 → Digest64) : Paired.batch ds = sample (words ds).1 := rfl

/-- The prover may depend on all eight sampled words. No assumption
of independence between the challenges at different positions enters. -/
theorem digest_marginal (f : Seed → ℝ) :
    avg (fun ds => f (words ds).1) = avg f := by
  rw [avg_equiv words (fun p => f p.1),avg_prod]
  simp only [avg_const]

theorem batch_marginal (i : Fin 9) (f : Challenges → ℝ) :
    avg (fun c => f (sample (probe c i))) = avg (fun ds => f (Paired.batch ds)) := by
  simp only [deployed]
  exact (marginal i (fun c => f (sample c))).trans
    (digest_marginal (fun c => f (sample c))).symm

theorem sample_valid (c : Seed) (i : Fin 8) : Sparse.Valid ((sample c).get i) := by
  rw [sample,get_ofFn]
  exact Sparse.candidate_valid _ (c i).isLt

theorem distinct (a b : Qrom.Word) :
    Sparse.candidate a.val ≠ Sparse.candidate b.val ↔ a ≠ b := by
  constructor
  · exact fun ne eq => ne (eq ▸ rfl)
  · intro ne eq
    have h := congrArg Sparse.encodeCandidate eq
    rw [Sparse.encode_candidate _ a.isLt,Sparse.encode_candidate _ b.isLt] at h
    exact ne (Fin.ext h)

theorem vary (c : Seed) (i j : Fin 8) :
    (sample c).get j ≠ (sample (probe c i.succ)).get j ↔ j = i := by
  rw [sample,sample,get_ofFn,get_ofFn,distinct,neighbor]
  by_cases h : j = i
  · rw [ite_eq_left h]
    exact iff_of_true (Ne.symm (add_ne_left.mpr (by decide))) h
  · simp [h]

def neighbors (c : Seed) (z : History) : Coordinate.Neighbors :=
  Vector.ofFn fun i => (sample (probe c i.succ),z i.succ)

theorem fork (pub : Prefix) (c : Seed) (z : History)
    (ok : ∀ i, check pub (probe c i) (z i)) :
    Coordinate.Fork pub.setup pub.cm pub.request pub.point (pub.opening (z 0))
      (sample c) (neighbors c z) := by
  refine ⟨sample_valid c,ok 0,?_,?_,?_⟩
  · intro i
    rw [neighbors,get_ofFn]
    exact sample_valid _ i
  · intro i j
    rw [neighbors,get_ofFn]
    exact vary c i j
  · intro i
    rw [neighbors,get_ofFn]
    exact ok i.succ

def recover (c : Seed) (z : History) : Option Grid :=
  Coordinate.opening? (sample c) (z 0) (neighbors c z)

def Opened (pub : Prefix) (c : Seed) (z : History) : Prop :=
  ∃ g, recover c z = some g ∧ commit pub.setup g = pub.cm ∧
    pub.inputs = CommitBinding.blocks pub.setup g ∧
    pub.partials = QuadraticRoot.partials g pub.point ∧
    pub.request.value = eval pub.request.point (packed 9 (asTrace g))

def Recode (c : Seed) (z : History) : Prop :=
  recover c z = none ∧
    Coordinate.canonical (Coordinate.restore (sample c) (z 0) (neighbors c z)) = false

theorem outcome (pub : Prefix) (c : Seed) (z : History)
    (ok : ∀ i, check pub (probe c i) (z i)) : Opened pub c z ∨ Recode c z := by
  have h := fork pub c z ok
  rcases h.output_or_recode with ⟨g,hit,_⟩ | no
  · exact .inl ⟨g,hit,h.opened hit⟩
  · exact .inr no

theorem disjoint (pub : Prefix) (c : Seed) (z : History)
    (ok : Opened pub c z) (bad : Recode c z) : False := by
  obtain ⟨g,hit,_⟩ := ok
  cases hit.symm.trans bad.1

end Cryptix.CertiAkita.Quantum.Track
