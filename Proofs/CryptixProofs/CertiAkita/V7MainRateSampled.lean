import CryptixProofs.CertiAkita.V7MainRate

/-!
# Actual sampled indices and the two main-draw predicates

Coverage and the sampled shape checks supply all header conditions.
The estimates vary the new challenge only, holding the earlier
transcript fixed. In the singleton case the pointwise events of the
accepted verifier are exactly the two events at the unique index.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainRate

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle (FractionLE)

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : V7.Sponge.Attempt}
    {H : WireHash.Table} {com : Rows} {i : ℕ} {hdr : Header} {π : Shard}

attribute [local irreducible] DrawPins.first DrawPins.second DrawPins.third DrawPins.main
  claimsAccumulator

theorem header (covered : Profile.covered sys b a = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[i]? = some hdr)
    (hp : a.batch.proofs[i]? = some π) : HeaderOk (Profile.capped sys) b.toBounds hdr := by
  have fit := (Checked.coverage sys b a covered).covered.claims hdr (Array.mem_of_getElem? hh)
  obtain ⟨shape,active,_,degree,_⟩ := (DrawPins.sampled_checks yes).2.2.1 i hdr π hh hp
  exact headerOk_of_shardOkS _ _ shape active degree fit.1 fit.2

section Indexed

variable (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (covered : Profile.covered sys b a = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[i]? = some hdr)
    (hp : a.batch.proofs[i]? = some π)

include prepared key covered yes hh hp

theorem sampled_alpha :
    let s := Profile.capped sys
    let θ := (Profile.schedule sys).physicalTheta
    FractionLE (fun α =>
      DrawPins.Failure s com θ a i hdr π (DrawPins.first s vk a H)
        (DrawPins.second s vk a H) (DrawPins.third s vk a H) ∧
      ¬DrawPins.Alpha s vk a H com θ i hdr π α) (alphaRate sys) := by
  obtain ⟨_,active,root,logs,_⟩ := (DrawPins.sampled_checks yes).2.2.1 i hdr π hh hp
  exact (alpha_rate (com := com) (c := ofShard (Profile.capped sys) vk a H i hdr π)
    prepared key (header covered yes hh hp)).mono_left fun _ => (alpha_iff active root logs).mpr

theorem sampled_zeta (α : Fp5Model) :
    let s := Profile.capped sys
    let θ := (Profile.schedule sys).physicalTheta
    FractionLE (fun ζ => DrawPins.Alpha s vk a H com θ i hdr π α ∧
      ¬DrawPins.Zeta s vk a H com θ i hdr π α ζ) (zetaRate sys) := by
  obtain ⟨_,active,root,logs,_⟩ := (DrawPins.sampled_checks yes).2.2.1 i hdr π hh hp
  exact (zeta_rate (com := com) (c := ofShard (Profile.capped sys) vk a H i hdr π)
    (q := π.quotientCommit) (α := α) prepared key (header covered yes hh hp)).mono_left
    fun _ => (zeta_iff active root logs).mpr

end Indexed

section Singleton

variable (one : b.shards = 1) (covered : Profile.covered sys b a = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr)
    (hp : a.batch.proofs[0]? = some π)
    {θ : ℝ}

include one covered yes hh hp

theorem at_zero {P : ℕ → Header → Shard → Prop} :
    DrawPins.AtShard (Profile.capped sys) vk a H P ↔ P 0 hdr π := by
  constructor
  · rintro ⟨j,h,p,head,proof,_,_,_,_,_,hit⟩
    have positive := (Array.getElem?_eq_some_iff.mp head).choose
    have height := (PinDraw.preamble sys b vk a one covered yes).one
    have index : j = 0 := by omega
    subst j
    obtain rfl := Option.some.inj (hh.symm.trans head)
    obtain rfl := Option.some.inj (hp.symm.trans proof)
    exact hit
  · intro hit
    obtain ⟨shape,active,root,logs,claims⟩ := (DrawPins.sampled_checks yes).2.2.1 0 hdr π hh hp
    exact ⟨0,hdr,π,hh,hp,shape,active,root,logs,claims,hit⟩

theorem alpha_bad_iff :
    let s := Profile.capped sys
    DrawPins.AlphaBad s vk a H com θ ↔
      alphaMiss s com θ (ofShard s vk a H 0 hdr π) (DrawPins.main s vk a H 0 π).alpha.toModel := by
  obtain ⟨_,active,root,logs,_⟩ := (DrawPins.sampled_checks yes).2.2.1 0 hdr π hh hp
  dsimp only [DrawPins.AlphaBad]
  rw [at_zero one covered yes hh hp]
  exact (alpha_iff active root logs).symm

theorem zeta_bad_iff :
    let s := Profile.capped sys
    let draws := DrawPins.main s vk a H 0 π
    DrawPins.ZetaBad s vk a H com θ ↔
      zetaMiss s com θ (ofShard s vk a H 0 hdr π) π.quotientCommit
        draws.alpha.toModel draws.zeta.toModel := by
  obtain ⟨_,active,root,logs,_⟩ := (DrawPins.sampled_checks yes).2.2.1 0 hdr π hh hp
  dsimp only [DrawPins.ZetaBad]
  rw [at_zero one covered yes hh hp]
  exact (zeta_iff active root logs).symm

end Singleton

end Cryptix.CertiAkita.V7.MainRate
