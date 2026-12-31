import CryptixProofs.CertiAkita.InputEmbed
import CryptixProofs.CertiAkita.V7SupportLimit
import CryptixProofs.CertiAkita.V7DuplexAddress
import CryptixProofs.CertiAkita.V7PortScript
import CryptixProofs.CertiAkita.V7Tagged

/-!
# Restrict the v7 oracle to chunks containing at most one digest

Only the addressed lanes of the smaller register can carry amplitude.
An extended table may use arbitrary answers on every other key. The
accepting trace and both challenge layouts are unchanged. The measured
matrix script will be charged on the original smaller interface.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Narrow

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open OuterAir
open Meter (Cost Word)
open Meter.Compile.APQ2 (Processor)

variable (sys : System5) (b : BatchBounds)

abbrev Domain := Public.Domain ⊕ Support.Small sys b
abbrev Hash := Domain sys b → Checked.D

scoped instance tags : DecidableEq (Domain sys b) := by
  let _ : DecidableEq Public.Domain := inferInstance
  let _ : DecidableEq (Support.Small sys b) := inferInstance
  exact inferInstanceAs (DecidableEq (Public.Domain ⊕ Support.Small sys b))

def embedding : Domain sys b ↪ Combined.Domain sys b :=
  (Function.Embedding.refl Public.Domain).sumMap ⟨Subtype.val,Subtype.val_injective⟩

def expand (G : Hash sys b) : Combined.Hash sys b :=
  Sum.elim (G ∘ Sum.inl) (Support.extend sys b (G ∘ Sum.inr))

theorem section_eq (G : Hash sys b) : expand sys b G ∘ embedding sys b = G := by
  funext x
  cases x with
  | inl x => rfl
  | inr y =>
    exact congrFun (Support.restrict_extend sys b (G ∘ Sum.inr)) y

theorem on_outer (H : Combined.Hash sys b) :
    expand sys b (H ∘ embedding sys b) ∘ Sum.inl = H ∘ Sum.inl := rfl

theorem on_inner (H : Combined.Hash sys b) (x : Support.Small sys b) :
    expand sys b (H ∘ embedding sys b) (.inr x.val) = H (.inr x.val) :=
  congrFun (Support.restrict_extend sys b (H ∘ embedding sys b ∘ Sum.inr)) x

variable (init : Digest64) (prepared : Profile.prepared sys b = true)
  (fixed : FixedKey.check (Profile.capped sys) b = true)

include prepared fixed in
theorem packed (counts : Sponge.X (Profile.capped sys) b → ℕ)
    (H : Combined.Hash sys b) (a : Sponge.Attempt) (fit : Profile.covered sys b a = true) :
    let verify := fun T : Combined.Hash sys b =>
      batchPinnedPrunedSpongeAccepts init starkModel (Profile.capped sys) true
        (V7Duplex.Pack.source counts (toP3Digest ∘ (T ∘ Sum.inr))) a
    verify (expand sys b (H ∘ embedding sys b)) = verify H := by
  have ok := FixedKey.facts _ _ fixed
  have ad := ((Profile.prepared_iff ..).mp prepared).1
  intro verify
  refine Support.accept_congr (Profile.capped sys) b init (Nat.lt_trans (by decide) ad.multi)
    ok.fixed ok.main (Checked.coverage sys b a fit) ?_
  intro x
  have row : Function.curry (toP3Digest ∘ (expand sys b (H ∘ embedding sys b) ∘ Sum.inr)) x.val =
      Function.curry (toP3Digest ∘ (H ∘ Sum.inr)) x.val := by
    funext j
    exact congrArg toP3Digest (on_inner sys b H ⟨(x.val,j),x.property⟩)
  unfold V7Duplex.Pack.blocks
  rw [row]

variable {W : Type} [Fintype W] (A : Qrom.Prover (Domain sys b) Checked.D W) (Q : ℕ)

theorem probability_eq (P : W → Combined.Hash sys b → Prop)
    (stable : ∀ w T, P w (expand sys b (T ∘ embedding sys b)) ↔ P w T) :
    Qrom.probability A Qrom.xor Q (fun w G => P w (expand sys b G)) =
      Qrom.probability (Qrom.InputEmbed.simulator (embedding sys b) A) Qrom.xor Q P := by
  rw [Qrom.InputEmbed.probability_eq (embedding sys b)]
  simp only [stable]

abbrev format := Port.format (Support.embedding sys b)
abbrev Strategy := Port.Strategy (Support.Small sys b) (Support.width sys b+1)
abbrev Output := Port.OutputWord (Support.width sys b+1)

end Cryptix.CertiAkita.V7.Narrow
