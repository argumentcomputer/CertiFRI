import CryptixProofs.CertiAkita.DirectTailCheckWire
import CryptixProofs.CertiAkita.DirectTailCheckCarry

/-!
# The first three commitments in a recorded execution

These tests take the extractor's private arrays as inputs. The
public verifier does not run them. In any accepted prefix the
bytes select the same images as the two measured tickets.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F)
open DigitCheck (Edge shape)
open Cryptix.CertiAkita.Direct.Sequential (Packet Record Ran)
open Product.Physical (reader)
open TraceLine (Hash Claim)

open ExtractRegistry (Trial World)
open Product.Fold (Frame InitialOK)

private def evaluateImage (input : Option Image) (f : Image → Bool) : Bool :=
  input.elim false f

private theorem evaluateImage_iff {input : Option Image} {cm : Image} (read : input = some cm)
    (f : Image → Bool) (P : Image → Prop) (valid : ∀ i, f i = true ↔ P i) :
    evaluateImage input f = true ↔ P cm := by subst input;exact valid cm

def stored (a : Profile) (e : Edge) (s u : Array F) (radius : ℕ) (raw : ByteArray) :=
  evaluateImage (readCarry a e raw) (carry a e s u radius)

def base (p : Packet) (s : Array F) (radius : ℕ) (cells first second : Array F) : Bool :=
  stored p.x.profile .first s first radius p.first &&
  stored p.x.profile .second s second radius p.second &&
  initial p.x s cells p.cm

theorem stored_iff {a : Profile} {e : Edge} {raw : ByteArray} {cm : Image}
    (read : readCarry a e raw = some cm) (s u : Array F) (radius : ℕ) :
    stored a e s u radius raw = true ↔ ExtractRegistry.Matches (shape e a) s radius cm u :=
  evaluateImage_iff read (carry a e s u radius)
    (fun i => ExtractRegistry.Matches (shape e a) s radius i u) (carry_iff a e s u radius)

theorem base_iff {front : Front} {p : Packet} {H : Hash} {r : Record}
    (run : Ran (reader front) p H r) (s : Array F) (radius : ℕ) (cells u v : Array F) :
    base p s radius cells u v = true ↔
      (ExtractRegistry.Matches (shape .first p.x.profile) s radius r.left.header.next u ∧
       ExtractRegistry.Matches (shape .second p.x.profile) s radius r.right.header.next v) ∧
      initial p.x s cells p.cm = true := by
  obtain ⟨left,right⟩ := selected run
  rw [base,Bool.and_eq_true,Bool.and_eq_true]
  exact and_congr (and_congr (stored_iff left s u radius) (stored_iff right s v radius)) Iff.rfl

noncomputable section
variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

def baseOK (ω : World W) :=
  let w := ω.2.2.2
  base (T.input w) T.setup T.radius (cells w) (T.read .first ω) (T.read .second ω) = true

theorem base_success (impl : T.verifier = reader front)
    (fit : T.wide = (shape .first x.profile).wide)
    {ω : World W} {r : Record} (fixed : (T.input ω.2.2.2).x = x) (takes : T.takes ω r)
    (ok : baseOK T cells ω) :
    (T.held .first ω ∧ T.held .second ω) ∧
    initial (T.input ω.2.2.2).x T.setup (cells ω.2.2.2) (T.input ω.2.2.2).cm = true := by
  have ran := takes.1
  rw [impl] at ran
  obtain ⟨l,t⟩ := Product.Readout.image_choice T takes
  have both := (base_iff ran T.setup T.radius (cells ω.2.2.2) _ _).mp ok
  refine ⟨?_,both.2⟩
  have inputs := both.1
  rw [fixed] at inputs
  unfold Trial.held
  rw [l,t,fit]
  exact inputs

theorem base_failure (impl : T.verifier = reader front)
    (fit : T.wide = (shape .first x.profile).wide)
    (setup : QuadSetup.derive? x.profile.capacity = some T.setup)
    {ω : World W} (bad : Sign.earlier T front x cells ω) :
    (T.input ω.2.2.2).x = x ∧ (∃ r, T.takes ω r) ∧ ¬baseOK T cells ω := by
  let inst : Product.ShellTape LinkDigest.Space := Product.Physical.tape ω.1
  obtain ⟨fixed,r,takes,bad⟩ := bad
  refine ⟨fixed,⟨r,takes⟩,?_⟩
  intro ok
  obtain ⟨⟨l,t⟩,check⟩ := base_success T front x cells impl fit fixed takes ok
  obtain ⟨frame,_,_,_,miss⟩ := (bad.resolve_left (not_not.mpr l)).resolve_left (not_not.mpr t)
  have table := frame.setup
  rw [fixed] at table
  apply miss
  rw [InitialOK,frame.bound,Option.some.inj (table.symm.trans setup)]
  exact (initial_image _ _ _ frame.commitment).mp check

end

end Cryptix.CertiAkita.Direct.Tail.Check
