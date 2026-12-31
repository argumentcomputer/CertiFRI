import Cryptix.CertiAkita.ParamCertShape
import Cryptix.CertiAkita.ParamCertMeter

/-!
# AFQ2 transcript, challenge slots and shared coefficient stream

The two responses use disjoint groups of eight lanes. Each lane
decodes the first 128-bit slot, and the work-only lane tests the
fourth slot. AIR uses the third slot for its base work and the
fourth slot for the additional mixing and batching requirement.
-/

namespace Cryptix.CertiAkita.ParamCert

open Cryptix.CertiBlake2b Fp128 OuterAir
open Fp128.CommitBinding (Stage)

open Fp128.QuadraticResponse (Challenges)

theorem dimensions :
    reference.shape.commitment = [⟨52,512,512⟩,⟨344,64,4⟩,⟨2048,32,1⟩,⟨256,16,1⟩] ∧
    reference.shape.dLimb = [⟨344,64,4⟩,⟨256,32,1⟩,⟨256,16,1⟩] ∧
    reference.shape.setupScalars = 65536 ∧ reference.shape.fits = true := by decide +kernel

theorem setup_seed :
    reference.publicInput.seed = le 32 0xdeadbeefcafebabe ∧
    reference.publicInput.seed.size = 32 ∧ reference.publicInput.commitment = Example.commitment ∧
    reference.publicInput.context = Example.context := by
  exact ⟨rfl,by change (le 32 0xdeadbeefcafebabe).size = 32;decide +kernel,rfl,rfl⟩

theorem commitment (s : Vector F reference.shape.setupScalars) (g : CommitBinding.Grid) :
    commit s g = CommitBinding.last s (CommitBinding.first s
      (CommitBinding.stack s (CommitBinding.blocks s g))) :=
  CommitBinding.commit_eq s g

theorem limb (s : Vector F reference.shape.setupScalars) (x : QuadraticRoot.LimbDigits) :
    QuadraticRoot.limb s x =
      let raw := image s x (by decide)
      let first : Vector F 32 := Fp128.compress (n := 256) s raw (by decide) (by decide) (by decide)
      Fp128.compress (n := 256) s first (by decide) (by decide) (by decide) := rfl

theorem quadratic : reference.shape.modulus = 0xffffffffffffffffffffffff95dc7fe1 ∧
    reference.shape.extension = 2 ∧ Ext.u * Ext.u =
      Ext.embed (Fin.ofNat q reference.shape.nonresidue) := by decide +kernel

theorem exact_work :
    reference.transcript.airWork = 12 ∧ reference.transcript.extraWork = 3 ∧
    reference.transcript.foldWork = 18 ∧ reference.transcript.workLane = 16 ∧
    reference.folding.responses = 2 ∧ reference.folding.blocks = 8 ∧
    reference.folding.maxAbs = 8 * (sparse.units + 2*sparse.doubles) * Stage.a.radius := by
  decide +kernel

theorem fold_work (d : Digest64) : Paired.work d = true ↔
    (Qrom.unpack d).2.2.2.val < 2^(128-reference.transcript.foldWork) :=
  by rw [Paired.work,decide_eq_true_eq];rfl

theorem strict_work (d : Digest64) : Work.passes d = true ↔
    (Qrom.unpack d).2.2.2.val < 2^(128-reference.transcript.extraWork) :=
  by rw [Work.passes,decide_eq_true_eq];rfl

theorem air_work (d : Digest64) : (OuterRound.draw? d).isSome = true ↔
    (Qrom.unpack d).2.2.1.val < 2^(128-reference.transcript.airWork) ∧
    (Qrom.unpack d).1.val < reference.shape.modulus ∧
    (Qrom.unpack d).2.1.val < reference.shape.modulus := by
  change (OuterRound.draw? d).isSome = true ↔ (Qrom.unpack d).2.2.1.val < 2^116 ∧
    (Qrom.unpack d).1.val < q ∧ (Qrom.unpack d).2.1.val < q
  unfold OuterRound.draw?
  dsimp only
  split
  · split
    · split <;> simp_all
    · simp_all;omega
  · simp_all;omega

theorem domain (k : OuterAir.Key 9) :
    Work.domain k ∈ reference.transcript.domains ∧ Work.domain k ≠ Paired.personal := by
  have choices : Work.domain k = Work.freshPersonal ∨ Work.domain k = OuterAir.personal ∨
      Work.domain k = OuterGkr.V2.personal := by
    unfold Work.domain
    split
    · exact Or.inl rfl
    · cases k <;> simp [OuterAir.Key.domain]
  rcases choices with e | e | e <;> rw [e] <;> decide +kernel

/-- Decoding the signed support and re-encoding it recovers exactly
the word supplied by that particular lane. -/
def FromLane (v : Vector F 64) (d : Digest64) :=
  Sparse.Valid v ∧ Sparse.encodeCandidate v = (Qrom.unpack d).1.val

theorem lanes (h : Paired.Answers) (i : Fin 8) :
    FromLane ((Paired.left h).get i) (h ⟨i.val,by omega⟩) ∧
    FromLane ((Paired.right h).get i) (h ⟨8+i.val,by omega⟩) := by
  have one (f : Fin 8 → Digest64) : FromLane ((Paired.batch f).get i) (f i) := by
    refine ⟨Paired.valid f i,?_⟩
    rw [Paired.batch,get_ofFn]
    exact FirstFold.sampled_word _
  exact ⟨one _,one _⟩

theorem lane_keys (x : Paired.Ticket) {i j : Fin 17} (distinct : i ≠ j) :
    Paired.input (x,i) ≠ Paired.input (x,j) :=
  fun eq => distinct (congrArg Prod.snd (Paired.input_injective eq))

end Cryptix.CertiAkita.ParamCert
