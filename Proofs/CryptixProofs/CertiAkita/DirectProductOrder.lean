import CryptixProofs.CertiAkita.DirectProductConcrete

/-!
# Locality of the two product inputs in one oracle

The second product may use every answer to the first. Neither
selection depends on its own product region. Restricting the
registered column also excludes the associated product answers.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Evaluation Book Record Ran select start middle last firstTicket
  secondTicket nextHeader lineTicket afterFirst afterSecond outside lookup enter)

def omitProduct (e : Edge) := hide (region e)

def choose (front : Front) (b : Packet) (H : Hash) : Edge → Option Request
  | .first => do
    let h ← start (pipeline front) b H
    let c ← (firstTicket b h).verify.run H
    left b h c
  | .second => do
    let h ← Sequential.middle (pipeline front) b H
    let c ← (secondTicket b h).verify.run H
    right b h c

theorem range_same {f : Edge} (t : DigitCheck.Ticket f) (e : Edge) (H : Hash) :
    t.verify.run (omitProduct e H) = t.verify.run H := by
  apply Sequential.local_run
  intro z h
  exact OracleSplit.outside _ (fun bad => separate bad (Sequential.reserve f z h)) H

theorem first_same (front : Front) (b : Packet) (H : Hash) :
    Sequential.first (pipeline front) b (omitProduct .second H) =
      Sequential.first (pipeline front) b H := by
  have startEq : start (pipeline front) b (omitProduct .second H) = start (pipeline front) b H := rfl
  rw [Sequential.first,Sequential.first,startEq]
  cases start (pipeline front) b H with
  | none => simp only [Option.bind_none]
  | some h =>
    simp only [Option.bind_some,afterFirst,range_same,pipeline,process₁,Option.bind_eq_bind]
    congr 1
    funext c
    cases input : left b h c with
    | none => simp only [Option.bind_none]
    | some r =>
      obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp input
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj last
      have key : ∀ z, region .first z → outside (omitProduct .second H) z = outside H z := by
        intro z hit
        have clear : ¬region .second z := fun other => Edge.noConfusion (disjoint hit other)
        simp only [outside,hide,omitProduct,ite_eq_right clear]
      have run := run_local (p:=.source h c s) key (b.first.extract b.i b.j)
        (b.first.extract b.j b.first.size)
      simp only [Option.bind_some,Request.run,run]

theorem choose_stable (front : Front) (b : Packet) (H : Hash) (e : Edge) :
    choose front b (omitProduct e H) e = choose front b H e := by
  cases e with
  | first =>
    have startEq : start (pipeline front) b (omitProduct .first H) = start (pipeline front) b H := rfl
    simp only [choose,startEq,range_same]
  | second => simp only [choose,Sequential.middle,first_same,range_same]

def restricted (B : Book) : Book := fun e H => B e (omitProduct e H)

def register (B : Book) (e : Edge) (H : Hash) := lookup (restricted B) e H

theorem stable_register (B : Book) (e : Edge) (H : Hash) :
    register B e (omitProduct e H) = register B e H := by
  unfold register lookup restricted
  apply congrArg (B e)
  funext z
  by_cases h : region e z
  · simp only [omitProduct,hide,ite_eq_left h]
  · simp only [omitProduct,hide,Sequential.omitEdge,TraceLine.view,ite_eq_right h]

def Bad (x : Input) (front : Front) (B : Book) (e : Edge) (b : Packet) (H : Hash) :=
  Loss x e (omitProduct e H) (register B e H) (choose front b H e) H

theorem one {W : Type} [Fintype W] (x : Input) (front : Front) (B : Book)
    (input : W → Packet) (A : Prover Space Digest64 W) (Q : ℕ) (e : Edge) :
    probability A xor Q (fun w H => Bad x front B e (input w) H) ≤ price Q := by
  have h := joint x e (register B e) (fun G w => choose front (input w) G e) A Q
  have step (H : Hash) : register B e (hide (region e) H) = register B e H :=
    stable_register ..
  have nextChoice (p : Packet) (H : Hash) :
      choose front p (hide (region e) H) e = choose front p H e := choose_stable ..
  simpa only [step,nextChoice,Bad,omitProduct] using h

end Cryptix.CertiAkita.Direct.Product
