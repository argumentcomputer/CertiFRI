import CryptixProofs.CertiAkita.DirectProductSamples

/-!
# Measured recovery through both product arguments

A successful decoder only needs to certify the first successor
evaluation and the final packed opening, along with the two weak
commitments. The conclusion is evaluated on the actual measured
arrays. It includes both signed alphabets, ten range claims,
the evaluation before the line and both matrix identities.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Readout

variable {κ : Type} [ShellTape κ]

open QuadField (E F L)
open DigitCheck (Edge Shape Ready Ticket Register)
open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Record Book Ran)
open ExtractRegistry (World Trial Samples Matches Conflict born mass marginal born_nonneg)
open TraceLine (Hash)
open Qrom (Prover probability xor)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)

def accepted (w : W) (H : Hash) :=
  (T.input w).x = x ∧ ∃ r, Ran (pipeline front) (T.input w) H r ∧ T.later w H r.output

def localChecks (ω : World W) (r : Record) :=
  let v := T.input ω.2.2.2
  r.left.wide = T.wide ∧ r.right.wide = T.wide ∧
  T.held .first ω ∧ T.held .second ω ∧
  (∃ p, Sequential.first (pipeline front) v ω.1 = some p ∧
    TraceLine.Original (T.read .first ω) p) ∧
  TraceLine.Correct (T.read .second ω) r.output

def missing (ω : World W) :=
  (T.input ω.2.2.2).x = x ∧ ∃ r, T.takes ω r ∧ ¬localChecks T front ω r

def identified (ω : World W) (r : Record) :=
  DigitCheck.Ranged r.left.schema (T.read .first ω) ∧
  DigitCheck.Ranged r.right.schema (T.read .second ω) ∧
  DigitCheck.Opened r.left.schema (T.read .first ω) r.firstValues ∧
  DigitCheck.Opened r.right.schema (T.read .second ω) r.secondValues ∧
  TraceLine.Original (T.read .second ω) r.ticket.prev ∧
  ∀ e, ∃ request, choose front (T.input ω.2.2.2) ω.1 e = some request ∧
    request.problem.MatrixHolds (T.read e ω)

def recovered (ω : World W) :=
  (T.input ω.2.2.2).x = x ∧ ∃ r, T.takes ω r ∧ localChecks T front ω r ∧
    identified T front ω r

theorem image_choice {ω : World W} {r : Record} (takes : T.takes ω r) :
    T.image .first ω = r.left.header.next ∧ T.image .second ω = r.right.header.next := by
  constructor
  · rw [Trial.image,takes.1.1];rfl
  · rw [Trial.image,takes.1.2.2.1];rfl

theorem good {ω : World W} {r : Record} (verifier : T.verifier = pipeline front)
    (takes : T.takes ω r) (ready : localChecks T front ω r)
    (same : ∀ e, T.read e ω = (samples T e).mode ((samples T e).key ω))
    (clean : ¬Lost (T.input ω.2.2.2).x front (book T) (T.input ω.2.2.2) ω.1) :
    identified T front ω r := by
  obtain ⟨left,right⟩ := image_choice T takes
  have ran := takes.1
  rw [verifier] at ran
  have reg (e : Edge) : T.read e ω = register (book T) e ω.1 (T.image e ω) := by
    rw [same e,lookup]
  have l := reg .first
  have d := reg .second
  rw [left] at l
  rw [right] at d
  obtain ⟨lw,rw,⟨len,_,_⟩,⟨count,_,_⟩,firstOk,lastOk⟩ := ready
  have need : Required front (book T) (T.input ω.2.2.2) ω.1 r := by
    dsimp only [Required]
    rw [← l,← d]
    exact ⟨by rw [DigitCheck.Ticket.schema,lw];exact len,
      by rw [DigitCheck.Ticket.schema,rw];exact count,firstOk,lastOk⟩
  obtain ⟨⟨a,b,o⟩,⟨⟨_,j⟩,⟨_,k⟩,_⟩,matrix⟩ := Product.clean ran need clean
  obtain ⟨_,_,lf,rt⟩ := chain ran
  obtain ⟨q,hq,_,_,im,_,_⟩ := lf
  obtain ⟨z,hz,_,_,im',_,_⟩ := rt
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [l];exact a
  · rw [d];exact b
  · rw [l];exact j
  · rw [d];exact k
  · rw [d];exact o
  · intro e
    obtain ⟨u,hit,correct⟩ := matrix e
    refine ⟨u,hit,?_⟩
    cases e with
    | first =>
      obtain rfl := Option.some.inj (hit.symm.trans hq)
      rw [im] at correct
      rwa [l]
    | second =>
      obtain rfl := Option.some.inj (hit.symm.trans hz)
      rw [im'] at correct
      rwa [d]

theorem deficit (ω : World W) (verifier : T.verifier = pipeline front)
    (yes : accepted T front x ω.2.2.2 ω.1)
    (no : ¬recovered T front x ω)
    (safe : ¬Lost x front (book T) (T.input ω.2.2.2) ω.1) :
    born T.prover T.queries ω ≤
      (if missing T front x ω then born T.prover T.queries ω else 0) +
      (samples T .first).charge ω + (samples T .second).charge ω := by
  have left := (samples T .first).charge_nonneg ω
  have right := (samples T .second).charge_nonneg ω
  split
  · linarith only [left,right]
  · next pass =>
    obtain ⟨fixed,r,ran,continueOk⟩ := yes
    have taken : T.takes ω r := ⟨by rw [verifier];exact ran,continueOk⟩
    have localOk : localChecks T front ω r := Classical.byContradiction fun bad => pass ⟨fixed,r,taken,bad⟩
    have miss : ¬∀ e, T.read e ω = (samples T e).mode ((samples T e).key ω) :=
      fun agree => no ⟨fixed,r,taken,localOk,good T front verifier taken localOk agree
        (by rwa [fixed])⟩
    obtain ⟨e,ne⟩ := not_forall.mp miss
    have matchRow : T.held e ω := by
      cases e
      · exact localOk.2.2.1
      · exact localOk.2.2.2.1
    have charge : (samples T e).charge ω = born T.prover T.queries ω := by
      rw [Samples.charge_ne _ _ ne]
      exact ite_eq_left matchRow
    cases e <;> linarith only [left,right,charge]

end Cryptix.CertiAkita.Direct.Product.Readout
