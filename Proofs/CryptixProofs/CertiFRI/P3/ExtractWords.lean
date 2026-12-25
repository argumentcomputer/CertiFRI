import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtract

/-!
# The committed rows of the byte-level log are those of the field-level log

The byte-level extractor (`P3/VerifyBytesPinnedExtract.lean`) reads the committed rows of the
Merkle entries of the byte-level log, as field-level Merkle entries (`merkleLogOf`). In a state the
transcript simulator (`P3/TranscriptSim.lean`) reaches, the Merkle entries of the byte-level log
and the Merkle entries of a field-level log `L` that carries the coordinate log, and holds no query
without a coordinate there, are the same: same queries, same answers (`SimMerkle.Reach.merkle`).
So the committed rows of `merkleLogOf l` and of `L` are the same function
(`spongeCommittedRow_merkleLogOf`).

The field-level verification after the simulated adversary extends `L` to a log `L''`. Under a
root that is a digest of `L` (`SpongeMerklePresent`), an extension without a Merkle hit opens no
new row (`spongeCommittedRow_append_of_present`).

## Results

* `spongeHashLookup_merkleLogOf`: the Merkle lookups of `merkleLogOf l` are those of `l`.
* `spongeHashLookup_eq_merkleLogOf`: in a reached state, the Merkle lookups of `L` are those of
  `merkleLogOf l`.
* `spongeCommittedRow_congr_lookup`, `spongeCommittedRow_merkleLogOf`: the committed rows.
* `spongeCommittedRow_append_of_present`: the committed rows under a present root survive an
  extension of the log without a joint hit.
* `present_of_dlookup_other`: the answer of a Merkle entry is present.
-/

namespace Cryptix.CertiFRI.P3.ExtractWords

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim VerifyBytesPinnedExtract

variable {fslots slots : ℕ}

/-! ## Lookups -/

theorem merkleLogOf_cons (e : Sigma ByteAns) (l : Log ByteAns) :
    merkleLogOf (fslots := fslots) (slots := slots) (e :: l) =
      ((merkleQ .v6Batch e.1).map fun q =>
        (⟨.other q, e.2⟩ : Sigma (ByteLinkHybrid.IdealAns fslots slots 64))).toList ++
        merkleLogOf (fslots := fslots) (slots := slots) l := by
  unfold merkleLogOf
  rw [List.filterMap_cons]
  cases merkleQ .v6Batch e.1 <;> rfl

theorem spongeHashLookup_merkleLogOf_cons (e : Sigma ByteAns) (l : Log ByteAns)
    (q : HashQuery Fp3Model Digest) :
    spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) (e :: l)) q =
      if merkleQ .v6Batch e.1 = some q then some (e.2 : Digest)
      else spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) q := by
  rw [merkleLogOf_cons]
  cases hq : merkleQ .v6Batch e.1 with
  | none => simp
  | some q' =>
    by_cases h : q' = q
    · subst h
      simp only [Option.map_some, Option.toList_some, List.singleton_append, ite_true]
      unfold spongeHashLookup
      exact List.dlookup_cons_eq _ _ _
    · simp only [Option.map_some, Option.toList_some, List.singleton_append, Option.some.injEq,
        h, ite_false]
      unfold spongeHashLookup
      exact List.dlookup_cons_ne _ _ fun h' => h (by cases h'; rfl)

/-- **The Merkle lookups of `merkleLogOf l`** are the answers of `l` to the byte-level Merkle
queries that read as them. -/
theorem spongeHashLookup_merkleLogOf (l : Log ByteAns) (q : HashQuery Fp3Model Digest)
    (y : Digest) :
    spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) q = some y ↔
      ∃ x, merkleQ .v6Batch x = some q ∧ l.dlookup x = some y := by
  induction l with
  | nil => simp [merkleLogOf, spongeHashLookup]
  | cons e l ih =>
    rw [spongeHashLookup_merkleLogOf_cons]
    split_ifs with hq
    · constructor
      · intro h
        exact ⟨e.1, hq, by rw [List.dlookup_cons_eq]; exact h⟩
      · rintro ⟨x, hx, hxy⟩
        obtain rfl := merkleQ_injective .v6Batch hx hq
        rwa [List.dlookup_cons_eq] at hxy
    · rw [ih]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hne : x ≠ e.1 := fun h => hq (h ▸ hx)
        exact ⟨x, hx, by rw [List.dlookup_cons_ne _ _ hne]; exact hxy⟩
      · rintro ⟨x, hx, hxy⟩
        have hne : x ≠ e.1 := fun h => hq (h ▸ hx)
        exact ⟨x, hx, by rwa [List.dlookup_cons_ne _ _ hne] at hxy⟩

variable [NeZero fslots] [NeZero slots] {W : Digest ≃ (Fin 4 → UInt64)} {G : Grammar}
  {s₀ : Digest}

/-- **In a reached state, the Merkle lookups of a field-level log that carries the coordinate log
and holds no query without a coordinate there are those of `merkleLogOf l`.** -/
theorem spongeHashLookup_eq_merkleLogOf {l : Log ByteAns} {st : St fslots slots}
    {l' : CLog fslots slots} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hr : Reach W .v6Batch G s₀ l st l') (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hkeys : ∀ x, L.dlookup x ≠ none → ∃ i, l'.dlookup ⟨x, i⟩ ≠ none) :
    spongeHashLookup L = spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) := by
  have hfwd : ∀ q y, spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) q =
      some y → spongeHashLookup L q = some y := by
    intro q y h
    obtain ⟨x, hx, hxy⟩ := (spongeHashLookup_merkleLogOf l q y).mp h
    have h₁ := (Reach.merkle W .v6Batch G s₀ hr).1 x q y hx hxy
    obtain ⟨y', hy', hyd⟩ := hco (.other q) ⟨0, Nat.one_pos⟩ y h₁
    unfold spongeHashLookup
    rw [hy']
    exact congrArg some hyd
  funext q
  cases hm : spongeHashLookup (merkleLogOf (fslots := fslots) (slots := slots) l) q with
  | some y => exact hfwd q y hm
  | none =>
    cases hL : spongeHashLookup L q with
    | none => rfl
    | some y =>
      exfalso
      obtain ⟨i, hi⟩ := hkeys (.other q) fun h => by unfold spongeHashLookup at hL; rw [h] at hL; cases hL
      have hi0 : (⟨.other q, i⟩ : Σ x : IdealQ, Fin (idealN fslots slots x)) = otherQ q := by
        have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst this
        rfl
      rw [hi0] at hi
      obtain ⟨x, hx, hxl⟩ := (Reach.merkle W .v6Batch G s₀ hr).2 q hi
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hxl
      have := (spongeHashLookup_merkleLogOf (fslots := fslots) (slots := slots) l q y').mpr
        ⟨x, hx, hy'⟩
      rw [hm] at this
      cases this

/-! ## Committed rows -/

section Rows

variable {Msg : Type} {Chal : ℕ → Type} {T D : Type}
  [DecidableEq (SpongeQuery Msg D (HashQuery T D))]

/-- The committed rows of a sponge log only read its Merkle lookups. -/
theorem spongeCommittedRow_congr_lookup {l l' : Log (SpongeMerkleAnswer Msg Chal T D)}
    (h : spongeHashLookup l = spongeHashLookup l') :
    spongeCommittedRow l = spongeCommittedRow l' := by
  have hH : spongeLogHasher l = spongeLogHasher l' := by
    unfold spongeLogHasher
    rw [h]
  funext root dims m i
  unfold spongeCommittedRow SpongeShowsRow SpongeOpens
  rw [hH]

/-- A digest a Merkle entry answers is present. -/
theorem present_of_dlookup_other {stepDigestsOf : ℕ → Msg → List D} {r : ℕ}
    {l : Log (SpongeMerkleAnswer Msg Chal T D)} {q : HashQuery T D} {y : D}
    (h : spongeHashLookup l q = some y) : SpongeMerklePresent stepDigestsOf r l y := by
  have hmem := List.of_mem_dlookup h
  refine ⟨_, hmem, ?_⟩
  cases q <;> simp [spongeEntryDigests, spongeChalDigests, spongeHashDigests]

/-- **The committed rows under a present root survive an extension without a joint hit.** -/
theorem spongeCommittedRow_append_of_present {s₀ : D} {stepDigestsOf : ℕ → Msg → List D}
    {r : ℕ} {l t : Log (SpongeMerkleAnswer Msg Chal T D)} {root : D}
    (hroot : SpongeMerklePresent stepDigestsOf r l root)
    (hno : ¬ HasBad (JointHit s₀ stepDigestsOf r) (l ++ t)) :
    spongeCommittedRow (l ++ t) root = spongeCommittedRow l root := by
  have hno' : ¬ HasBadFrom (SpongeMerkleHit stepDigestsOf r) l.length (l ++ t) := by
    rintro ⟨l₁, e, l₂, he, -, hb⟩
    exact hno ⟨l₁, e, l₂, he, Nat.zero_le _, jointHit_of_spongeMerkleHit hb⟩
  have hopens : ∀ dims, SpongeOpens (l ++ t) root dims = SpongeOpens l root dims :=
    fun dims => funext fun index => funext fun rows =>
      propext (spongeOpens_append_iff_of_not_merkleHit hroot hno')
  funext dims m i
  unfold spongeCommittedRow SpongeShowsRow
  rw [hopens]

end Rows

/-- **In a reached state, the committed rows of the Merkle entries of the byte-level log are
those of the field-level log.** -/
theorem spongeCommittedRow_merkleLogOf {l : Log ByteAns} {st : St fslots slots}
    {l' : CLog fslots slots} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    (hr : Reach W .v6Batch G s₀ l st l') (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hkeys : ∀ x, L.dlookup x ≠ none → ∃ i, l'.dlookup ⟨x, i⟩ ≠ none) :
    spongeCommittedRow L = spongeCommittedRow (merkleLogOf (fslots := fslots) (slots := slots) l) :=
  spongeCommittedRow_congr_lookup (spongeHashLookup_eq_merkleLogOf hr hco hkeys)

end Cryptix.CertiFRI.P3.ExtractWords
