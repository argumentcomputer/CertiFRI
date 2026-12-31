import CryptixProofs.CertiAkita.V7DrawPinsBalanceChecks

/-!
# Local circuit obligation after pinning and lookup success

The missing condition concerns individual active circuits at the
actual stage roots. Each needs a tuple of polynomials with agreement
on a common fraction of the evaluation domain, the actual pin values,
and the circuit identities. No compatibility of log openings is
postulated. The committed-row interpretation is explicit throughout.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open Polynomial

abbrev Tuple (sys : System5) (p : ℕ × ℕ) :=
  Fin (w12 (sys.circuits.getD p.1 default)) → Fp5Model[X]

def FitsPair (sys : System5) (com : Rows) (θ : ℝ) (a : V7.Sponge.Attempt) (i : ℕ)
    (hdr : Header) (π : Shard) (z β γ : GoldilocksExt5)
    (p : ℕ × ℕ) (v : Tuple sys p) : Prop :=
  InBall starkModel sys com π.active π.logDegrees hdr.stage1Commit π.stage2Commit
    π.quotientCommit θ p v ∧
  PinOk sys z.toModel (pinVals starkModel (a.pinned.getD i #[])) p (tupleAt v) ∧
  ¬ CircCFail starkModel sys π.logDegrees β.toModel γ.toModel
    (claimsAccumulator β γ hdr.claims).2.toModel
    (π.intermediateAccumulators.map GoldilocksExt5.toModel) p
    (colsOfTuple (sys.circuits.getD p.1 default)
      (qwOf starkModel (sys.circuits.getD p.1 default)) v)

def Failure (sys : System5) (com : Rows) (θ : ℝ) (a : V7.Sponge.Attempt) (i : ℕ)
    (hdr : Header) (π : Shard) (z β γ : GoldilocksExt5) :=
  ConstraintFailJW starkModel sys (PinOk sys z.toModel (pinVals starkModel (a.pinned.getD i #[])))
    θ com π.active π.logDegrees π.stage1Commit π.stage2Commit π.quotientCommit
    β.toModel γ.toModel (claimsAccumulator β γ hdr.claims).2.toModel
    (π.intermediateAccumulators.map GoldilocksExt5.toModel)

def LocalTuples (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (com : Rows) (θ : ℝ) : Prop :=
  ∀ (i : ℕ) (hdr : Header) (π : Shard),
    a.batch.preamble.headers[i]? = some hdr → a.batch.proofs[i]? = some π →
    ∀ p ∈ (activeIndices π.active).zipIdx, ∃ v : Tuple sys p,
      FitsPair sys com θ a i hdr π (first sys vk a H) (second sys vk a H) (third sys vk a H) p v

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : V7.Sponge.Attempt}
    {H : WireHash.Table} {com : Rows} {θ : ℝ} {z β γ : GoldilocksExt5}

theorem local_iff {i : ℕ} {hdr : Header} {π : Shard} (root : hdr.stage1Commit = π.stage1Commit) :
    (∀ p ∈ (activeIndices π.active).zipIdx, ∃ v : Tuple sys p,
      FitsPair sys com θ a i hdr π z β γ p v) ↔ ¬ Failure sys com θ a i hdr π z β γ := by
  constructor
  · rintro found ⟨p,mem,bad⟩
    obtain ⟨v,close,pin,valid⟩ := found p mem
    rw [root] at close
    exact valid (bad v close pin)
  · intro ok p mem
    by_contra no
    apply ok
    refine ⟨p,mem,?_⟩
    intro v close pin
    by_contra valid
    rw [←root] at close
    exact no ⟨v,close,pin,valid⟩

open Cryptix.CertiFRI.Qrom (BatchHasWitness)

private theorem height (prepared : Profile.prepared sys b = true) :
    (Profile.capped sys).maxLogDegree + (Profile.capped sys).fri.logBlowup ≤
      TwoAdicOps.twoAdicity (F := Goldilocks) := by
  have schedule := ((Profile.prepared_iff ..).mp prepared).1
  change (Profile.schedule sys).maximum + sys.fri.logBlowup ≤ 32
  rw [schedule.1,Schedule.maximum_eq]
  exact Schedule.height_le _

theorem sampled_witness (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (safe : ActualSafe (Profile.capped sys) vk a H com θ)
    (tuples : LocalTuples (Profile.capped sys) vk a H com θ) :
    BatchHasWitness starkModel (Profile.capped sys) a := by
  obtain ⟨sizes,_,parts,msgs,zero⟩ := sampled_checks yes
  have rules := FixedKey.facts _ _ key
  let s := Profile.capped sys
  have found := exists_balanced_of_pinnedChecks (M := starkModel) (com := com) (θ := θ)
    (pre := a.batch.preamble) (proofs := a.batch.proofs) (z0 := first s vk a H)
    (β := second s vk a H) (γ := third s vk a H)
    Fp5Model.two_ne_zero rules.plain a.pinned sizes
    (fun i hdr π head proof => by
      obtain ⟨shape,active,stage,logs,claims⟩ := parts i hdr π head proof
      exact ⟨shape,active,stage,logs,claims,
        (logMaxHeight_starkShape_le rules.height shape _).trans (height prepared),
        (local_iff stage).mp (tuples i hdr π head proof)⟩) safe msgs zero
  obtain ⟨w,fields,pinned,balance⟩ := found
  exact ⟨w,(first s vk a H).toModel,(second s vk a H).toModel,(third s vk a H).toModel,
    fun q hq => ⟨(fields q hq).1.1,(fields q hq).2⟩,pinned,balance⟩

/-- Under the pin and lookup conditions, absence of a batch witness
requires an actual checked shard with a local circuit failure. -/
theorem sampled_remaining (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (safe : ActualSafe (Profile.capped sys) vk a H com θ)
    (missing : ¬ BatchHasWitness starkModel (Profile.capped sys) a) :
    let s := Profile.capped sys
    ∃ i hdr π, a.batch.preamble.headers[i]? = some hdr ∧ a.batch.proofs[i]? = some π ∧
      Stark.shapeOk s π = true ∧ hdr.active = π.active ∧ hdr.stage1Commit = π.stage1Commit ∧
      hdr.logDegrees = π.logDegrees ∧
      (claimsAccumulator (second s vk a H) (third s vk a H) hdr.claims).1 = true ∧
      Failure s com θ a i hdr π (first s vk a H) (second s vk a H) (third s vk a H) := by
  by_contra none
  apply missing
  apply sampled_witness prepared key yes safe
  intro i hdr π head proof
  obtain ⟨shape,active,stage,logs,claims⟩ := (sampled_checks yes).2.2.1 i hdr π head proof
  apply (local_iff stage).mpr
  intro fail
  exact none ⟨i,hdr,π,head,proof,shape,active,stage,logs,claims,fail⟩

end Cryptix.CertiAkita.V7.DrawPins
