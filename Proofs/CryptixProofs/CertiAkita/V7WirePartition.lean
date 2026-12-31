import CryptixProofs.CertiAkita.V7WireExecution
import CryptixProofs.CertiAkita.OracleRestriction

/-!
# Exact partition of the whole byte oracle

The left summand is precisely the APQ2 encoded image. Its complement
retains every other byte key, including unused personalizations and
both v7 hash roles. The prover can address the two parts coherently.
No collision or distinguishing advantage is assumed in this partition.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

open Qrom.Restriction (Extra partition)
open Meter (Word)

variable (sys : System5) (extra : ℕ)

abbrev Rest := Extra (outer sys extra)

scoped instance restFinite : Fintype (Rest sys extra) :=
  inferInstanceAs (Fintype ↥((Set.range (outer sys extra))ᶜ : Set (Box (limit sys extra))))

abbrev Full := Public.Domain ⊕ Rest sys extra

scoped instance fullTags : DecidableEq (Full sys extra) := by
  let _ : DecidableEq Public.Domain := inferInstance
  let _ : DecidableEq (Rest sys extra) := inferInstance
  exact inferInstanceAs (DecidableEq (Public.Domain ⊕ Rest sys extra))

def reorder : Full sys extra ≃ Box (limit sys extra) := partition (outer sys extra)

def oracle (outside : Table) (H : Full sys extra → Reply) :=
  extend outside (H ∘ (reorder sys extra).symm)

def specialize : Full sys extra → Reply := fun x => concrete (reorder sys extra x).val

theorem oracle_concrete :
    oracle sys extra concrete (specialize sys extra) = concrete := by
  have eq : specialize sys extra ∘ (reorder sys extra).symm =
      (fun x : Box (limit sys extra) => concrete x.val) := by
    funext x
    simp only [Function.comp_apply,specialize,Equiv.apply_symm_apply]
  rw [oracle,eq,extend_concrete]

theorem public_oracle (outside : Table) (H : Full sys extra → Reply) :
    publicPart (oracle sys extra outside H) = H ∘ Sum.inl := by
  rw [oracle,outside_independent]
  exact funext fun x => congrArg H (Qrom.Restriction.recover _ x)

abbrev InnerKey := Merkle.Query ⊕ Physical.Key

def rest (x : InnerKey) (ok : (label (.inr x)).2.size ≤ limit sys extra) : Rest sys extra := by
  let v : Box (limit sys extra) := ⟨label (.inr x),ok⟩
  have free : v ∉ Set.range (outer sys extra) := by
    rintro ⟨u,hu⟩
    have h : label (.inl u) = label (.inr x) := congrArg Subtype.val hu
    cases injective h
  exact ⟨v,free⟩

theorem on_right (x : InnerKey) (ok) :
    reorder sys extra (.inr (rest sys extra x ok)) =
      (⟨label (.inr x),ok⟩ : Box (limit sys extra)) := rfl

def only (outside : Table) (G : Rest sys extra → Reply) :=
  oracle sys extra outside (Sum.elim (fun _ => default) G)

variable (outside : Table) (H : Full sys extra → Reply)

theorem inner_only (x : InnerKey) :
    oracle sys extra outside H (label (.inr x)) =
      only sys extra outside (H ∘ Sum.inr) (label (.inr x)) := by
  unfold only oracle extend
  split
  · next ok =>
    have e := (reorder sys extra).symm_apply_apply (.inr (rest sys extra x ok))
    rw [on_right] at e
    simp only [Function.comp_apply,e,Sum.elim_inr]
  · rfl

theorem execute_inner (vk : Digest64) (a : Sponge.Attempt) :
    execute sys vk a (oracle sys extra outside H) =
      execute sys vk a (only sys extra outside (H ∘ Sum.inr)) := by
  have tree : merklePart (oracle sys extra outside H) =
      merklePart (only sys extra outside (H ∘ Sum.inr)) :=
    funext fun q => congrArg toP3Digest (inner_only sys extra outside H (.inl q))
  have chal : transcriptPart (oracle sys extra outside H) =
      transcriptPart (only sys extra outside (H ∘ Sum.inr)) :=
    funext fun q => congrArg toP3Digest (inner_only sys extra outside H (.inr q))
  have same : trees (oracle sys extra outside H) =
      trees (only sys extra outside (H ∘ Sum.inr)) := by unfold trees;rw [tree]
  rw [execute,execute,same,chal]

variable {W : Type} [Fintype W] (A : Qrom.Prover (Box (limit sys extra)) Reply W) (Q : ℕ)

/-- Every event on the full byte table has exactly the same probability
in the tagged basis, regardless of unobserved or repeated addresses. -/
theorem probability_eq (P : W → Table → Prop) :
    Qrom.probability A Qrom.xor Q (fun w G => P w (extend outside G)) =
      Qrom.probability (Qrom.InputEquiv.simulator (reorder sys extra).symm A) Qrom.xor Q
        (fun w G => P w (oracle sys extra outside G)) :=
  Qrom.InputEquiv.probability_eq (reorder sys extra).symm A Qrom.xor Q _

end Cryptix.CertiAkita.V7.WireHash
