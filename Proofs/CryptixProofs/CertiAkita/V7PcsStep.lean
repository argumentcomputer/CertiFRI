import CryptixProofs.CertiAkita.V7PcsStepRestore

/-!
# Pinned PCS residual of the physical singleton batch

At the same sampled table and the original shard, a failure of the
pinned PCS claims is equivalent to an accepted multi-arity run with
failing claims and at least one of the five local alternatives. The
result is deterministic. In particular no probability bound for any
of the five alternatives is assumed.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsStep

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle Oracle.MerkleRO PcsRbr
open P3.Pruned

namespace Frame

/-- The binary model of the opening statement used by
`PinnedClaimsFail`, expressed at the opening claims' own shape. -/
def BinaryAt (f : Frame) (s : ClaimShape) (com : Rows) (θ : ℝ) :=
  ∃ h : logMaxHeight f.params.logBlowup s ≤ TwoAdicOps.twoAdicity (F := Goldilocks),
    let P := modelParams starkModel.toFieldModel f.params s
      (starkModel.wellFormed _ _ h)
    ClaimsFail P.ldt P.shift θ
      (P.claims (view starkModel.toFieldModel f.params s
        (firstMessage f.roots f.points f.values)) com)

def Binary (f : Frame) := f.BinaryAt f.shape

def Event (f : Frame) (com : Rows) (θ : ℝ) :=
  ∃ ok : f.Shape, f.Restored ok ∧ (f.actual ok).Residual com θ

variable {f : Frame} {com : Rows} {θ : ℝ}

theorem binary_iff (ok : f.Shape) (upper : θ ≤ 1) :
    f.Binary com θ ↔ (f.actual ok).BadClaims com θ := by
  have geo := f.geometry ok
  have eq := claimsFailMulti_iff_claimsFail starkModel.toFieldModel f.params f.shape
    f.arities (starkModel.wellFormed _ _ geo.2.1) geo.2.2
    (firstMessage f.roots f.points f.values) com upper
  exact ⟨fun ⟨_,bad⟩ => eq.mpr bad,fun bad => ⟨geo.2.1,eq.mp bad⟩⟩

theorem event_iff (passed : f.Passed) (upper : θ ≤ 1) :
    f.Event com θ ↔ f.Binary com θ := by
  constructor
  · rintro ⟨ok,_,bad,_⟩
    exact (binary_iff ok upper).mpr bad
  · intro bad
    obtain ⟨ok,checked⟩ := f.passed passed
    have restore := f.restored ok checked
    exact ⟨ok,restore,(f.actual ok).split com θ ((binary_iff ok upper).mp bad)
      restore.final restore.range⟩

end Frame

def frame (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt) (H : WireHash.Table)
    (i : ℕ) (π : Shard) : Frame :=
  let main := DrawPins.main sys vk a H i π
  let claims := openingClaimsPinned sys π main.zeta (DrawPins.first sys vk a H)
    (a.pinned.getD i #[])
  ⟨H,sys.fri,main.state,claims,π⟩

def Event (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (com : Rows) (θ : ℝ) :=
  ∃ (hdr : Header) (π : Shard),
    a.batch.preamble.headers[0]? = some hdr ∧ a.batch.proofs[0]? = some π ∧
    (frame sys vk a H 0 π).Event com θ

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : V7.Sponge.Attempt}
    {H : WireHash.Table} {com : Rows} {θ : ℝ} {i : ℕ} {hdr : Header} {π : Shard}

attribute [local irreducible] Physical.challenger Physical.start WireHash.trees claimsAccumulator

section AtShard

variable (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[i]? = some hdr) (hp : a.batch.proofs[i]? = some π)

include yes hh hp

theorem passed : (frame sys vk a H i π).Passed := by
  unfold WireHash.execute at yes
  simp only [verifyBatchPinned,Bool.and_eq_true,List.all_eq_true] at yes
  have pair : ((hdr,π),i) ∈ (a.batch.preamble.headers.toList.zip a.batch.proofs.toList).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_zip_eq_some,Array.getElem?_toList,Array.getElem?_toList]
    exact ⟨hh,hp⟩
  have h := yes.2.1.2 _ pair
  simp only [shardOkPinned,checkAfterChallengesPinned,Bool.and_eq_true,↓reduceIte] at h
  exact h.2.2.1.2

theorem shape (fixed : sys.FixedOk) :
    (frame sys vk a H i π).shape =
      starkShapePinned sys starkModel.extData.d π.active π.logDegrees := by
  obtain ⟨_,layout,checked,_⟩ := DrawPins.sampled_checks yes
  obtain ⟨ok,active,_,_,_⟩ := checked i hdr π hh hp
  simp only [pinsOk,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at layout
  have valid : i < a.pinned.size := by
    rw [layout.1]
    exact (Array.getElem?_eq_some_iff.mp hh).choose
  have pair : (hdr,a.pinned.getD i #[]) ∈ a.batch.preamble.headers.toList.zip a.pinned.toList := by
    refine List.mem_iff_getElem?.mpr ⟨i,?_⟩
    rw [List.getElem?_zip_eq_some,Array.getElem?_toList,Array.getElem?_toList,
      Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem valid,Option.getD_some]
    exact ⟨hh,rfl⟩
  have pins := layout.2 _ pair
  rw [active] at pins
  rw [starkModel.degree_eq]
  exact claimShape_openingClaimsPinned sys π ok fixed _ _ _ pins

theorem at_shard (fixed : sys.FixedOk) (upper : θ ≤ 1) :
    (frame sys vk a H i π).Event com θ ↔
      PinnedClaimsFail starkModel sys θ com π (DrawPins.main sys vk a H i π).zeta
        (DrawPins.first sys vk a H) (a.pinned.getD i #[]) := by
  rw [Frame.event_iff (passed yes hh hp) upper,Frame.Binary,shape yes hh hp fixed]
  rfl

end AtShard

section Single

variable (key : FixedKey.check (Profile.capped sys) b = true) (one : b.shards = 1)
    (covered : Profile.covered sys b a = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)

include key one covered yes

theorem event_iff (upper : θ ≤ 1) :
    Event (Profile.capped sys) vk a H com θ ↔
      DrawPins.PcsBad (Profile.capped sys) vk a H com θ := by
  have fixed := (FixedKey.facts _ _ key).fixed
  constructor
  · rintro ⟨hdr,π,hh,hp,hit⟩
    exact (MainRate.at_zero one covered yes hh hp).mpr ((at_shard yes hh hp fixed upper).mp hit)
  · rintro ⟨i,hdr,π,hh,hp,_,_,_,_,_,bad⟩
    have bound := (Array.getElem?_eq_some_iff.mp hh).choose
    have size := (PinDraw.preamble sys b vk a one covered yes).one
    have zero : i = 0 := by omega
    subst i
    exact ⟨hdr,π,hh,hp,(at_shard yes hh hp fixed upper).mpr bad⟩

end Single

/-- The deterministic reduction uses only the upper endpoint. Preparation
is explicit here for compatibility with the sampled verifier policy. -/
theorem reduce (_prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true) (one : b.shards = 1)
    (covered : Profile.covered sys b a = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (bad : DrawPins.PcsBad (Profile.capped sys) vk a H com (Profile.schedule sys).theta) :
    Event (Profile.capped sys) vk a H com (Profile.schedule sys).theta := by
  exact (event_iff key one covered yes (Profile.schedule sys).theta_range.2).mpr bad

end Cryptix.CertiAkita.V7.PcsStep
