import CryptixProofs.CertiAkita.V7DrawPinsBalanceRounds

/-!
# The two pre-draw contexts of a sampled v7 shard

These are transitions out of the pinned Johnson failure predicates.
Before α the pin values, both lookup challenges, the stage-two root
and the intermediate accumulators are fixed. Before ζ we additionally
know α and the quotient root. The committed-row interpretation remains
explicit. Each event reads only the rows named by that stage.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainRate

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)

structure Context where
  hdr : Header
  z : GoldilocksExt5
  beta : GoldilocksExt5
  gamma : GoldilocksExt5
  pins : Array (Array GoldilocksExt5)
  stage2 : Digest64
  accs : Array GoldilocksExt5

def ofShard (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (i : ℕ) (hdr : Header) (π : Shard) : Context :=
  ⟨hdr, DrawPins.first sys vk a H, DrawPins.second sys vk a H, DrawPins.third sys vk a H,
    a.pinned.getD i #[], π.stage2Commit, π.intermediateAccumulators⟩

section Events

variable (sys : System5) (com : Rows) (θ : ℝ) (c : Context) (quot : Digest64)

def failure :=
  ConstraintFailJW starkModel sys (PinOk sys c.z.toModel (pinVals starkModel c.pins))
    θ com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 quot
    c.beta.toModel c.gamma.toModel (claimsAccumulator c.beta c.gamma c.hdr.claims).2.toModel
    (c.accs.map GoldilocksExt5.toModel)

def folded (α : Fp5Model) :=
  AlphaFailJW starkModel sys (PinOk sys c.z.toModel (pinVals starkModel c.pins))
    θ com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 quot
    c.beta.toModel c.gamma.toModel (claimsAccumulator c.beta c.gamma c.hdr.claims).2.toModel
    (c.accs.map GoldilocksExt5.toModel) α

def checked (α ζ : Fp5Model) :=
  ZetaFailJW starkModel sys (PinOk sys c.z.toModel (pinVals starkModel c.pins))
    θ com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 quot
    c.beta.toModel c.gamma.toModel (claimsAccumulator c.beta c.gamma c.hdr.claims).2.toModel
    (c.accs.map GoldilocksExt5.toModel) α ζ ∧
    OffCosets starkModel sys c.hdr.active c.hdr.logDegrees ζ

/-- The argument for the unused quotient slot is filled from the context.
`alpha_at` proves the same predicate for *every* quotient commitment. -/
def alphaMiss (α : Fp5Model) :=
  failure sys com θ c c.stage2 ∧ ¬folded sys com θ c c.stage2 α

def zetaMiss (α ζ : Fp5Model) :=
  folded sys com θ c quot α ∧ ¬checked sys com θ c quot α ζ

end Events

variable {sys : System5} {com com' : Rows} {θ : ℝ} {c : Context} {q q' : Digest64}
    {α ζ : Fp5Model}

structure SameRows (sys : System5) (c : Context) (com com' : Rows) : Prop where
  main : com c.hdr.stage1Commit = com' c.hdr.stage1Commit
  lookup : com c.stage2 = com' c.stage2
  fixed : ∀ root, sys.preprocessedCommit = some root → com root = com' root

theorem failure_congr (rows : SameRows sys c com com') :
    failure sys com θ c q ↔ failure sys com' θ c q' := by
  unfold failure ConstraintFailJW
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun v =>
    imp_congr_left (inBall_quot_congr rows.main rows.lookup rows.fixed)

theorem folded_congr (rows : SameRows sys c com com') :
    folded sys com θ c q α ↔ folded sys com' θ c q' α := by
  unfold folded AlphaFailJW
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun v =>
    imp_congr_left (inBall_quot_congr rows.main rows.lookup rows.fixed)

theorem alpha_at (q : Digest64) :
    alphaMiss sys com θ c α ↔ failure sys com θ c q ∧ ¬folded sys com θ c q α :=
  have same : SameRows sys c com com := ⟨rfl,rfl,fun _ _ => rfl⟩
  and_congr (failure_congr same) (not_congr (folded_congr same))

theorem alpha_congr (rows : SameRows sys c com com') :
    alphaMiss sys com θ c α ↔ alphaMiss sys com' θ c α :=
  and_congr (failure_congr rows) (not_congr (folded_congr rows))

theorem checked_congr (rows : SameRows sys c com com') (quot : com q = com' q) :
    checked sys com θ c q α ζ ↔ checked sys com' θ c q α ζ := by
  have hw : ∀ p i,
      circWord starkModel sys com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 q p i =
      circWord starkModel sys com' c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 q p i := by
    intro p i
    unfold circWord
    split_ifs
    · cases h : sys.preprocessedCommit with
      | none => rfl
      | some root =>
        simp only
        unfold StarkModel.colWord
        rw [rows.fixed root h]
    · unfold StarkModel.colWord; rw [rows.main]
    · unfold StarkModel.colWord; rw [rows.lookup]
    · unfold StarkModel.colWord; rw [quot]
  simp only [checked,ZetaFailJW,InBall,hw]

theorem zeta_congr (rows : SameRows sys c com com') (quot : com q = com' q) :
    zetaMiss sys com θ c q α ζ ↔ zetaMiss sys com' θ c q α ζ :=
  and_congr (folded_congr rows) (not_congr (checked_congr rows quot))

variable {vk : Digest64} {a : V7.Sponge.Attempt} {H : WireHash.Table}
    {i : ℕ} {hdr : Header} {π : Shard}

attribute [local irreducible] DrawPins.first DrawPins.second DrawPins.third claimsAccumulator

theorem alpha_iff (active : hdr.active = π.active) (root : hdr.stage1Commit = π.stage1Commit)
    (logs : hdr.logDegrees = π.logDegrees) :
    alphaMiss sys com θ (ofShard sys vk a H i hdr π) α ↔
      DrawPins.Failure sys com θ a i hdr π (DrawPins.first sys vk a H)
        (DrawPins.second sys vk a H) (DrawPins.third sys vk a H) ∧
      ¬DrawPins.Alpha sys vk a H com θ i hdr π α := by
  rw [alpha_at π.quotientCommit]
  simp only [failure,folded,ofShard,active,root,logs,DrawPins.Failure,DrawPins.Alpha]

theorem zeta_iff (active : hdr.active = π.active) (root : hdr.stage1Commit = π.stage1Commit)
    (logs : hdr.logDegrees = π.logDegrees) :
    zetaMiss sys com θ (ofShard sys vk a H i hdr π) π.quotientCommit α ζ ↔
      DrawPins.Alpha sys vk a H com θ i hdr π α ∧ ¬DrawPins.Zeta sys vk a H com θ i hdr π α ζ := by
  simp only [zetaMiss,folded,checked,ofShard,active,root,logs,DrawPins.Alpha,DrawPins.Zeta]

end Cryptix.CertiAkita.V7.MainRate
