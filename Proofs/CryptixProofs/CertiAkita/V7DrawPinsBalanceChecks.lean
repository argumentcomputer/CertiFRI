import CryptixProofs.CertiAkita.V7DrawPinsBalance

/-!
# Pinned-batch checks of the actual sampled verifier

The sampled challenges use the two physical domains of the same hash
table as the verifier. The simultaneous checks include agreement of
every stage-one commitment with its header, the successful claims and
messages accumulators and the aggregate residual equation.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open Polynomial

abbrev Shard := V7Duplex.Shard
abbrev Header := DrawLabel.Header

def first (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt) (H : WireHash.Table) :=
  let f := WireHash.transcriptPart H
  (V7Duplex.zDraw (Physical.challenger f) (Physical.start f sys vk) sys a).1

def second (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt) (H : WireHash.Table) :=
  let f := WireHash.transcriptPart H
  (V7Duplex.shared (Physical.challenger f) (Physical.start f sys vk) sys a).1

def third (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt) (H : WireHash.Table) :=
  let f := WireHash.transcriptPart H
  (V7Duplex.shared (Physical.challenger f) (Physical.start f sys vk) sys a).2.1

def ActualSafe (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (com : Rows) (θ : ℝ) :=
  Safe sys com θ a (first sys vk a H).toModel (second sys vk a H).toModel (third sys vk a H).toModel

def Checks (sys : System5) (a : V7.Sponge.Attempt) (β γ : GoldilocksExt5) : Prop :=
  let acc := messagesAccumulator β γ
    (a.batch.preamble.messages.toList.map fun m => (m.args,m.multiplicity))
  a.batch.preamble.headers.size = a.batch.proofs.size ∧
  pinsOk sys a.batch.preamble a.pinned = true ∧
  (∀ (i : ℕ) (hdr : Header) (π : Shard),
    a.batch.preamble.headers[i]? = some hdr → a.batch.proofs[i]? = some π →
    Stark.shapeOk sys π = true ∧ hdr.active = π.active ∧
    hdr.stage1Commit = π.stage1Commit ∧ hdr.logDegrees = π.logDegrees ∧
    (claimsAccumulator β γ hdr.claims).1 = true) ∧
  acc.1 = true ∧
  (a.batch.proofs.foldl (fun total proof => total + Stark.residual proof) acc.2 == 0) = true

variable {sys : System5} {vk : Digest64} {a : V7.Sponge.Attempt} {H : WireHash.Table}

attribute [local irreducible] Physical.challenger Physical.start WireHash.trees
  messagesAccumulator claimsAccumulator checkAfterChallengesPinned

theorem sampled_checks (yes : WireHash.execute sys vk a H = true) :
    Checks sys a (second sys vk a H) (third sys vk a H) := by
  have pin := pinned yes
  unfold WireHash.execute at yes
  have sizes := (V7Degree.lengths yes).2
  simp only [verifyBatchPinned,Bool.and_eq_true] at yes
  refine ⟨sizes,pin,?_,yes.2.1.1,yes.2.2⟩
  intro i hdr π hh hp
  have pair : ((hdr,π),i) ∈ (a.batch.preamble.headers.toList.zip a.batch.proofs.toList).zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_zip_eq_some,Array.getElem?_toList,Array.getElem?_toList]
    exact ⟨hh,hp⟩
  have check := List.all_eq_true.mp yes.2.1.2 _ pair
  simp only [shardOkPinned,Bool.and_eq_true,beq_iff_eq] at check
  exact ⟨check.1.1.1.1,check.1.1.1.2,check.1.1.2,check.1.2,check.2.1⟩

end Cryptix.CertiAkita.V7.DrawPins
