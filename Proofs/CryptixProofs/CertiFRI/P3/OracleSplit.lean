import CryptixProofs.CertiFRI.P3.HonestRunOracleSampler

/-!
# Splitting the byte-level oracle into its transcript and Merkle parts

The keyed inputs of transcript hashes (`tq b`) and of Merkle hashes (leaves and nodes) are
distinct (`HashCall.input_injective`). So an oracle `G` is the combination `mix GM GT` of the
oracle `GT` on transcript inputs and the oracle `GM` on every other input, and:

* `transcriptOf_mix`: the transcript hash of `mix GM GT` is that of `GT`;
* `baseHasherOf_mix`, `ext3HasherOf_mix`: the Merkle hashers of `mix GM GT` are those of `GM`;
* `challengerOf_mix`: the challenger of `mix GM GT` is that of `GT`.

The honest prover's commitments then depend on `GM` alone and its challenges on `GT`, which is
how its run against a random oracle is written as an oracle computation over `GT` for every
fixed `GM`.
-/

namespace Cryptix.CertiFRI.P3.OracleSplit

open Encoding ByteOracle HonestRunOracle

/-- The keyed input `x` is the input of a transcript hash. -/
def IsTq (x : DomainSep.KeyedInput) : Prop := ∃ b : ByteArray, x = tq b

open Classical in
/-- The oracle answering transcript inputs with `GT` and every other input with `GM`. -/
noncomputable def mix (GM GT : DomainSep.KeyedInput → Digest) (x : DomainSep.KeyedInput) :
    Digest :=
  if IsTq x then GT x else GM x

theorem isTq_tq (b : ByteArray) : IsTq (tq b) := ⟨b, rfl⟩

theorem mix_tq (GM GT : DomainSep.KeyedInput → Digest) (b : ByteArray) :
    mix GM GT (tq b) = GT (tq b) := by
  unfold mix
  simp only [isTq_tq, ↓reduceIte]

theorem mix_of_not_isTq (GM GT : DomainSep.KeyedInput → Digest) {x : DomainSep.KeyedInput}
    (hx : ¬ IsTq x) : mix GM GT x = GM x := by
  unfold mix
  simp only [hx, ↓reduceIte]

/-- A leaf hash is not a transcript hash. -/
theorem not_isTq_leaf (row : Array Goldilocks) : ¬ IsTq ((HashCall.leaf row).input .v6Batch) := by
  rintro ⟨b, hb⟩
  have h : HashCall.leaf row = HashCall.transcript b := HashCall.input_injective .v6Batch hb
  cases h

/-- A node hash is not a transcript hash. -/
theorem not_isTq_node (a c : Digest) : ¬ IsTq ((HashCall.node a c).input .v6Batch) := by
  rintro ⟨b, hb⟩
  have h : HashCall.node a c = HashCall.transcript b := HashCall.input_injective .v6Batch hb
  cases h

theorem transcriptOf_mix (GM GT : DomainSep.KeyedInput → Digest) :
    transcriptOf .v6Batch (mix GM GT) = transcriptOf .v6Batch GT := by
  funext b
  show (mix GM GT (tq b)).toBytes = (GT (tq b)).toBytes
  rw [mix_tq]

theorem baseHasherOf_mix (GM GT : DomainSep.KeyedInput → Digest) :
    baseHasherOf .v6Batch (mix GM GT) = baseHasherOf .v6Batch GM := by
  have hrows : (fun row : Array Goldilocks => mix GM GT ((HashCall.leaf row).input .v6Batch)) =
      fun row => GM ((HashCall.leaf row).input .v6Batch) :=
    funext fun row => mix_of_not_isTq GM GT (not_isTq_leaf row)
  have hnode : (fun a c : Digest => mix GM GT ((HashCall.node a c).input .v6Batch)) =
      fun a c => GM ((HashCall.node a c).input .v6Batch) :=
    funext fun a => funext fun c => mix_of_not_isTq GM GT (not_isTq_node a c)
  unfold baseHasherOf
  rw [hrows, hnode]

theorem ext3HasherOf_mix (GM GT : DomainSep.KeyedInput → Digest) :
    ext3HasherOf .v6Batch (mix GM GT) = ext3HasherOf .v6Batch GM := by
  have hrows : (fun row : Array GoldilocksExt3 =>
        mix GM GT ((HashCall.leaf (flatten3 row)).input .v6Batch)) =
      fun row => GM ((HashCall.leaf (flatten3 row)).input .v6Batch) :=
    funext fun row => mix_of_not_isTq GM GT (not_isTq_leaf (flatten3 row))
  have hnode : (fun a c : Digest => mix GM GT ((HashCall.node a c).input .v6Batch)) =
      fun a c => GM ((HashCall.node a c).input .v6Batch) :=
    funext fun a => funext fun c => mix_of_not_isTq GM GT (not_isTq_node a c)
  unfold ext3HasherOf
  rw [hrows, hnode]

theorem challengerOf_mix (GM GT : DomainSep.KeyedInput → Digest) :
    challengerOf .v6Batch (mix GM GT) = challengerOf .v6Batch GT := by
  unfold challengerOf
  rw [transcriptOf_mix]

/-- Every oracle is the combination of itself on both parts. -/
theorem mix_self (G : DomainSep.KeyedInput → Digest) : mix G G = G := by
  funext x
  unfold mix
  split <;> rfl

end Cryptix.CertiFRI.P3.OracleSplit
