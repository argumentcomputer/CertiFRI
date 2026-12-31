import CryptixProofs.CertiAkita.V7RecoverLayoutSize

/-!
# Layout and size guarantees for a sampled pinned v7 opening

The actual header and proof reads at index zero, the fixed key and
sampled verifier acceptance suffice. No coverage condition on the
other shards and no hypothesis about the query distribution is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverLayout

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard)
open PcsStep (Frame frame)

structure Bounds (f : Frame) (s : System5) : Prop where
  positive : 0 < f.values.size
  tensor : 0 < tensorNumChallenges (maxWidth f.shape) +
    tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape)
  tensorCap : tensorNumChallenges (maxWidth f.shape) +
    tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape) ≤ 32
  rounds : f.arities.length ≤ 32
  count : f.values.size ≤ countCap s
  fit : 72 + (valueBytes f).size ≤ cap s

theorem Bounds.nonempty {f : Frame} {s : System5} (h : Bounds f s) :
    (valueBytes f).size ≠ 0 := by
  rw [bytes_size]
  exact Nat.ne_of_gt (Nat.mul_pos (by decide) h.positive)

theorem Bounds.address {f : Frame} {s : System5} (h : Bounds f s) (r : UInt64) (d : Digest64) :
    (Physical.initialized (.absorb r d (valueBytes f))).2.size ≤ cap s := by
  change (Physical.payload (.absorb r d (valueBytes f))).size ≤ _
  rw [Physical.absorb_size]
  exact h.fit

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : V7.Sponge.Attempt}
    {H : WireHash.Table} {hdr : Header} {π : Shard}

attribute [local irreducible] Physical.challenger Physical.start WireHash.trees claimsAccumulator

theorem tensor_cap (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) :
    let f := frame sys vk a H 0 π
    tensorNumChallenges (maxWidth f.shape) +
      tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape) ≤ 32 := by
  unfold WireHash.execute at yes
  simp only [verifyBatchPinned,Bool.and_eq_true,List.all_eq_true] at yes
  have pair : ((hdr,π),0) ∈ (a.batch.preamble.headers.toList.zip a.batch.proofs.toList).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_zip_eq_some,Array.getElem?_toList,Array.getElem?_toList]
    exact ⟨hh,hp⟩
  have h := yes.2.1.2 _ pair
  simp only [shardOkPinned,checkAfterChallengesPinned,Bool.and_eq_true,tensorCapOk,
    decide_eq_true_eq] at h
  exact h.2.2.1.1.2.2

theorem rounds {f : Frame} (ok : f.Shape) : f.arities.length ≤ 32 := by
  have geo := f.geometry ok
  exact (scheduleOfShape_length_le_logMaxHeight geo.1).trans geo.2.1

theorem sizes (fixed : sys.FixedOk) (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) :
    Bounds (frame sys vk a H 0 π) sys := by
  obtain ⟨ok,active,_,_,_⟩ := (DrawPins.sampled_checks yes).2.2.1 0 hdr π hh hp
  have layout := recover fixed yes hh hp
  have shape := PcsStep.shape yes hh hp fixed
  have values := claimValues_openingClaimsPinned_ne_nil sys π ok
    (starkModel.degree_eq ▸ starkModel.extData.d_pos)
    (DrawPins.main sys vk a H 0 π).zeta (DrawPins.first sys vk a H) (a.pinned.getD 0 #[])
  have length := List.length_pos_of_ne_nil values
  rw [Array.length_toList] at length
  simp only [Stark.shapeOk,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  have act : π.active.size = sys.circuits.size := ok.1.1.1.1.1.1.1.1.1.1.2
  have existsActive : ¬(activeIndices π.active).isEmpty = true :=
    Bool.eq_false_iff.mp ok.1.1.1.1.1.1.1.1.1.2
  have count' := layout.length_eq.le.trans (count_le sys hdr (by rw [active,act]))
  refine ⟨length,?_,tensor_cap yes hh hp,rounds (Frame.passed _ (PcsStep.passed yes hh hp)).1,count',?_⟩
  · rw [shape]
    exact pos_tensorChallenges_starkShapePinned sys _ existsActive _
  · rw [bytes_size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ count') _

theorem bounds (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) :
    Bounds (frame (Profile.capped sys) vk a H 0 π) (Profile.capped sys) :=
  sizes (FixedKey.facts _ _ key).fixed yes hh hp

end Cryptix.CertiAkita.V7.RecoverLayout
