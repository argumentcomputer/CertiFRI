import CryptixProofs.CertiAkita.V7SupportPaths
import CryptixProofs.CertiAkita.V7Support

/-!
# Base-row support in the multi-arity comparison

Input rows come from the actual proof's mapped Goldilocks arrays.
Every commitment row is the concatenation of the base coordinates
of the computed extension values. This covers the path reconstruction
and the separate verifier walk, including early failures.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)
open scoped Classical
namespace Rows

open GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Oracle.MerkleRO

abbrev LogicalKey := Logical Goldilocks GoldilocksExt5 Digest64 Fp5Model
abbrev Raw := RawMsg Goldilocks GoldilocksExt5 Digest64
abbrev Msg5 := SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64
abbrev Shard := Proof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64) (PrunedPaths Digest64)

def Good : LogicalKey → Prop
  | .chal _ _ m => (digestsIn m.chunk).length ≤ 1
  | .other (.rows xs) => Base xs
  | .other (.node _ _) => True

theorem short {q : LogicalKey} (h : Good q) : Short q := by
  cases q with
  | chal => exact h
  | other => trivial

variable {nr ns w : ℕ}

theorem hash {α : Type} {c : H α} (ok : Only Query c) :
    Only Good (mapHashToSponge c :
      OracleComp (STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model nr ns w) α) := by
  induction c with
  | pure => trivial
  | queryBind q k ih =>
    cases q with
    | chal _ m => exact Empty.elim m
    | other q =>
      rw [mapHashToSponge]
      refine ⟨?_,fun y => ih y (ok.2 y)⟩
      cases q <;> exact ok.1

private theorem steps (sc : SpongeChain Goldilocks GoldilocksExt5 Digest64 Fp5Model nr ns w)
    (cs : List Msg5) (one : ∀ s ∈ cs, (digestsIn s.chunk).length ≤ 1) :
    Only Good (deriveSpongeSteps sc cs) := by
  induction cs generalizing sc with
  | nil => trivial
  | cons c cs ih =>
    rw [deriveSpongeSteps]
    exact ⟨one c List.mem_cons_self,fun _ => ih _ (List.forall_mem_cons.mp one).2⟩

private theorem adaptive (init : Digest64)
    (next : ∀ i, Transcript Raw (UTensorChal Fp5Model nr ns w) i → Raw)
    (cap : ℕ → ℕ) (n : ℕ) : Only Good (deriveSpongeA init next cap n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [deriveSpongeA]
    apply Only.bind ih
    rintro (_ | ⟨sc,t⟩)
    · trivial
    · dsimp only
      split
      · apply Only.bind (steps sc _ (chunk _))
        intro a
        trivial
      · trivial

theorem verify (P : Compiled.MultiParams Fp5Model) (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : Compiled.MultiProof Fp5Model Digest64 P.batches P.queries)
    (msg : ℕ → Compiled.Msg Fp5Model Digest64 P.batches) (r : PcsRbr.TensorChal Fp5Model W M)
    (β : ℕ → Fp5Model) (index : Fin P.queries → ℕ)
    (base : ∀ b i, Plain (pf.inputRows b i).toList)
    (encoded : ∀ xs, Base (P.encRow xs)) :
    Only Query (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      W M coord pf msg r β index) := by
  unfold Compiled.MultiParams.verifyWithTensor
  apply Only.bind
  · apply allOnly
    intro u hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
    exact openings (opened_fn _ (base b)) _ _ _ _
  · intro ok
    split
    · apply allOnly
      intro u hu
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact openings (opened_fn _ (fun _ => single (encoded _))) _ _ _ _
    · trivial

variable (init : Digest64) (sys : System5) (B : Bounds)

attribute [local irreducible] deriveSpongeA mapHashToSponge OracleComp.bind

theorem shard (π : Shard) (m pm mid : Raw) (pins : Array (Array GoldilocksExt5)) :
    Only Good (shardCompPinnedMultiSponge (fslots := nr) (slots := ns) (width := w)
      init starkModel sys B π m pm mid pins) := by
  unfold shardCompPinnedMultiSponge
  by_cases pos : 0 < sys.fri.maxLogArity
  · rw [dite_eq_left pos]
    split
    · dsimp only
      apply Only.bind (adaptive ..)
      rintro (_ | ⟨sc,t⟩)
      · trivial
      · apply Only.bind
        · apply hash
          unfold restorePinnedPathsMultiHashM
          dsimp only
          apply Only.bind
          · apply mapOnly
            intro i _
            exact restore (opened_fn _ (fun _ => input _)) _ _ _
          · intro paths
            apply Only.bind
            · apply mapOnly
              intro i _
              exact restore (opened_fn _ (fun _ => single (commit _))) _ _ _
            · intro com
              split <;> trivial
        · rintro (_ | ⟨inPaths,comPaths⟩)
          · trivial
          · apply hash
            exact verify _ _ _ _ _ _ _ _ _ (fun _ _ => input _) (fun _ => commit _)
    · trivial
  · rw [dite_eq_right pos]
    trivial

theorem shards (m pm : Raw) (pins : Array (Array (Array GoldilocksExt5)))
    (proofs : List Shard) (i : ℕ) :
    Only Good (shardsCompPinnedSponge (fslots := nr) (slots := ns) (width := w)
      init starkModel sys B true m pm pins proofs i) := by
  induction proofs generalizing i with
  | nil => trivial
  | cons π tail ih =>
    rw [shardsCompPinnedSponge]
    apply Only.bind (shard ..)
    intro result
    exact Only.bind (ih (i+1)) fun _ => trivial

theorem batch (a : V7.Sponge.Attempt) :
    Only Good (batchComp (fslots := nr) (slots := ns) (width := w)
      init starkModel sys B true a) :=
  shards init sys B _ _ _ _ _

end Rows

end Cryptix.CertiAkita.V7.Support
