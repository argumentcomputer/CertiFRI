import CryptixProofs.CertiAkita.QuadSuccessorRadixCases

/-!
# Single-oracle bound for the extended p275 request

The five residuals and the fold claims share one interpreted vector.
Only one range charge is needed. No extra probability for prefix
alignment or for a second auxiliary opening occurs in this statement.
The computational terms and authentication of evaluations are open.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open scoped Classical

open Qrom (Prover probability xor)
open Nibble (Tracked View Mark Clear value sample)

open Cryptix.CertiWHIR (blake2bWhirOracle)
open QuadFold (issue base LinkFault Predicted selected)
open QuadRootSplit (roots)

namespace Experiment

variable {W : Type} [Fintype W] (g : Experiment W) (C : Prover Space Digest64 W) (Q : ℕ)

theorem prior_bound : probability C xor Q g.Prior ≤ QuadFold.cost Q := by
  have link : probability C xor Q (fun w => LinkFault g.refs.policy blake2bWhirOracle
      g.statement (g.bytes w).packet) ≤ QuadDraw.cost Q :=
    QuadRootSplit.joint g.refs.policy.source blake2bWhirOracle g.statement
      (fun w => (base (g.bytes w).packet).link) C Q
  have hits := QuadFold.predicted_bound blake2bWhirOracle g.statement g.refs.book
    (fun w => (g.bytes w).packet) C Q
  exact (Qrom.probability_split C xor Q _ _ _ (fun _ _ h => h)).trans (add_le_add link hits)

theorem reduction :
    probability C xor Q g.Wrong ≤
      probability C xor Q g.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.Disputed + (QuadFold.cost Q + Nibble.Probes.price Q) := by
  let missing := fun w H => g.Unanchored w H ∨ g.Missing w H
  let unresolved := fun w H => missing w H ∨ g.Disputed w H
  let test := fun w H => g.Prior w H ∨ g.RangeMiss w H
  have m := Qrom.probability_split C xor Q missing g.Unanchored g.Missing (fun _ _ h => h)
  have left := (Qrom.probability_split C xor Q unresolved missing g.Disputed
    (fun _ _ h => h)).trans (add_le_add m le_rfl)
  have right := (Qrom.probability_split C xor Q test g.Prior g.RangeMiss
    (fun _ _ h => h)).trans (add_le_add (g.prior_bound C Q)
      (joint_bound g.ledger (fun w => (g.bytes w).chosen) C Q))
  exact (Qrom.probability_split C xor Q _ _ _ g.split).trans (add_le_add left right)

theorem explicit_reduction (cap : Q+36 ≤ 2^64) :
    probability C xor Q g.Wrong ≤
      probability C xor Q g.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.Disputed +
      (5/128 + 1/2^19) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  rw [add_mul]
  exact (g.reduction C Q).trans
    (add_le_add le_rfl (add_le_add (QuadFold.cost_le Q cap) (Nibble.Probes.price_le Q)))

end Experiment

theorem issued {x : WideAir.Public} {b : Packet} {raw : ByteArray} {r : Request}
    (yes : request? x b raw = some r) :
    ∃ k ax, QuadFold.Run blake2bWhirOracle x b blake r.issue k ax ∧
      r.header.packet = b ∧ r.header.bytes = raw ∧ r.header.profile = k.profile ∧
      raw.size = extra k.profile ∧ b.size + raw.size < 100000 ∧
      r.point.length = dimension k.profile ∧
      (program r.header).run blake = some (r.point.map model) ∧
      ∀ s cells, QuadFold.SourceData s cells k r.issue →
        let v := pack (QuadSuccessor.honest s cells k.profile r.issue blake)
        let u := expand k.profile v
        commit? s k.profile u = some (commit s k.profile u) ∧
        compact k.profile u = v ∧ ZeroTest k.profile u r.point ∧
        Equations s k r.issue blake (unpack k.profile v) := by
  rw [← request_blake] at yes
  obtain ⟨parsed,ok,draw⟩ := (request_iff ..).mp yes
  obtain ⟨k,ax,run⟩ := QuadFold.run ok
  obtain ⟨packet,bytes,l,read,profile⟩ := (parse_iff ..).mp parsed
  have same := profile.trans (congrArg QuadRoot.Key.profile (QuadRoot.key_unique read run.source.key))
  refine ⟨k,ax,run,packet,bytes,same,?_,?_,?_,?_,?_⟩
  · rw [← bytes,bytes_size,same]
  · rw [← packet,← bytes,bytes_size];exact r.header.cap
  · rw [collect_length draw,same,List.length_nil,zero_add]
  · have replay := sampling r.header blake (dimension r.header.profile) []
    rw [draw,Option.map_some] at replay
    exact replay
  · intro s cells h
    obtain ⟨commitment,exactDigits,clear,eq⟩ := honest run h
    rw [exactDigits] at eq
    exact ⟨commitment,exactDigits,fun _ => by simp [value,clear _ _],eq⟩

end Cryptix.CertiAkita.QuadSuccessor.Radix16
