import CryptixProofs.CertiAkita.LinkCoinSecurity
import CryptixProofs.CertiAkita.LinkCoinCallsStable

/-!
# A finite support for an accepted linked opening

Agreement on this finite set preserves the entire accepted result,
including the values used for Akita verification. All sixteen trials
are included even for a sampler that stops early. The count covers
only the seven linked hash families.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiWHIR (WhirHashOracle)
open WideAir (Public Obligations)
open LinkPath (Hash)
open LinkCheck (Packet)
open LinkWire (Transcript)
open LinkDigest (Space)
open Calls (support blocks)

variable {H H' : Hash} {A : WhirHashOracle} {x : Public} {b : Packet}
    {o : Obligations} {t : Transcript} {c : Book.Checked} {a : LinkAxis.Axes}

attribute [local irreducible] LinkCombined.mle LinkCombined.atWeight probes
  LinkKernel.final? LinkCheck.verifyAt? LinkAxis.axes?

theorem Run.stable (h : Run H A x b o t c a)
    (same : ∀ q ∈ support h.receipt, H' q = H q) : Run H' A x b o t c a := by
  refine ⟨h.first,Calls.replay_stable h.receipt same,h.axes,?_,h.opened⟩
  unfold check
  rw [Calls.probes_stable h.receipt same]
  exact h.endpoint

def Supported (H : Hash) (A : WhirHashOracle) (x : Public) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) : Prop :=
  ∃ a, ∃ h : Run H A x b o t c a, ∃ xs : Finset Space,
    Calls.Covers h.receipt xs ∧ xs.card ≤ 262819 ∧
    (∑ q ∈ xs, blocks q) ≤ 271154 ∧
    (o.pcs.nv = 30 → xs.card ≤ 131713 ∧ (∑ q ∈ xs, blocks q) ≤ 140048) ∧
    ∀ G : Hash, (∀ q ∈ xs, G q = H q) → Run G A x b o t c a

theorem supported (ok : Accept H A x b o t c) :
    Supported H A x b o t c := by
  obtain ⟨a,h⟩ := ok
  obtain ⟨count,work,small⟩ := Calls.budget h.receipt
  exact ⟨a,h,support h.receipt,Calls.covered h.receipt,count,work,small,fun _ same => h.stable same⟩

end Cryptix.CertiAkita.LinkCoin
