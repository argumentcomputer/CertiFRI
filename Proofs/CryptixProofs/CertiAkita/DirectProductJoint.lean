import CryptixProofs.CertiAkita.DirectProductStages

/-!
# Simultaneous security of the two product, range and line arguments

On a continued execution we retain the two registered lengths, the
first successor evaluation and the final packed evaluation. The ten
range endpoint equalities are conclusions, not hypotheses. The
lower matrix identities here are polynomial statements, with a
separate obligation to interpret their coefficients as fold rows.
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

def Blocks (front : Front) (B : Book) (b : Packet) (H : Hash) (e : Edge) :=
  ∃ z, choose front b H e = some z ∧
    z.problem.MatrixHolds (register B e H z.problem.image)

def Required (front : Front) (B : Book) (b : Packet) (H : Hash) (r : Record) :=
  let u := register B .first H r.left.header.next
  let v := register B .second H r.right.header.next
  u.size = r.left.schema.active ∧ v.size = r.right.schema.active ∧
  (∃ p, Sequential.first (pipeline front) b H = some p ∧ TraceLine.Original u p) ∧
  TraceLine.Correct v r.output

def Recovered (front : Front) (B : Book) (b : Packet) (H : Hash) (r : Record) :=
  Sequential.Conclusions (restricted B) H r ∧
  Sequential.Owed (restricted B) H r ∧
  ∀ e, Blocks front B b H e

def Lost (x : Input) (front : Front) (B : Book) (b : Packet) (H : Hash) :=
  Sequential.Loss (pipeline front) (restricted B) b H ∨
    Bad x front B .first b H ∨ Bad x front B .second b H

theorem StageLink.holds {front : Front} {b : Packet} {H : Hash} {e : Edge}
    {B : Book} {t : DigitCheck.Ticket e} {c : Claims} {z : Pending}
    (link : StageLink front b H t c z)
    (len : (register B e H t.header.next).size = t.schema.active)
    (eval : TraceLine.Original (register B e H t.header.next) z)
    (safe : ¬Bad b.x front B e b H) :
    Sequential.ValidDigits t (register B e H) c ∧ Blocks front B b H e := by
  obtain ⟨r,hit,reg,shapeOk,image,claims,yes⟩ := link
  have all : r.problem.Holds (register B e H r.problem.image) := by
    by_contra fail
    refine safe ⟨r,hit,reg,?_,fail,z.point,z.value,yes,?_⟩
    · rwa [shapeOk,image]
    · rw [image]
      exact eval
  refine ⟨⟨len,?_⟩,r,hit,all.1⟩
  have good := all.2
  rwa [shapeOk,image,claims] at good

theorem clean {front : Front} {b : Packet} {H : Hash} {B : Book} {r : Record}
    (run : Ran (pipeline front) b H r) (need : Required front B b H r)
    (safe : ¬Lost b.x front B b H) : Recovered front B b H r := by
  obtain ⟨leftSize,rightSize,⟨q,qRun,firstOpen⟩,lastOk⟩ := need
  obtain ⟨p,pRun,firstLink,secondLink⟩ := chain run
  obtain rfl := Option.some.inj (pRun.symm.trans qRun)
  have core : ¬Sequential.Loss (pipeline front) (restricted B) b H :=
    fun hit => safe (.inl hit)
  have prev : TraceLine.Original (register B .second H r.right.header.next) r.ticket.prev := by
    obtain ⟨_,_,_,_,line,key,yes⟩ := run
    by_contra wrong
    apply core
    right;right
    rw [Sequential.LineLoss,line]
    rw [← key] at wrong lastOk
    exact ⟨r.ticket,rfl,wrong,r.output,yes,lastOk⟩
  obtain ⟨a,ma⟩ := firstLink.holds leftSize firstOpen (fun hit => safe (.inr (.inl hit)))
  obtain ⟨c,mc⟩ := secondLink.holds rightSize prev (fun hit => safe (.inr (.inr hit)))
  have owed : Sequential.Owed (restricted B) H r := ⟨a,c,lastOk⟩
  refine ⟨Sequential.clean run owed core,owed,?_⟩
  rintro (_|_)
  · exact ma
  · exact mc

set_option exponentiation.threshold 512

def budget (Q : ℕ) : ℝ := (65/16384) * (((Q+81 : ℕ) : ℝ)/2^128)^2

theorem budget_le (Q : ℕ) : Sequential.price Q + (price Q + price Q) ≤ budget Q := by
  have h := price_le Q
  unfold budget Sequential.price
  linarith only [h]

variable {W : Type} [Fintype W] (x : Input) (front : Front) (B : Book)
    (input : W → Packet) (A : Prover Space Digest64 W) (Q : ℕ)

theorem combined :
    probability A xor Q (fun w H => Lost x front B (input w) H) ≤ budget Q := by
  let prefixEvent := fun w H => Sequential.Loss (pipeline front) (restricted B) (input w) H
  let event := fun e w H => Bad x front B e (input w) H
  let pair := fun w H => event .first w H ∨ event .second w H
  have a := Qrom.probability_split A xor Q (fun w H => Lost x front B (input w) H)
    prefixEvent pair (fun _ _ hit => hit)
  have b := Qrom.probability_split A xor Q pair (event .first) (event .second) (fun _ _ hit => hit)
  exact a.trans ((add_le_add (Sequential.joint (pipeline front) (restricted B) input A Q)
    (b.trans (add_le_add (one x front B input A Q .first)
      (one x front B input A Q .second)))).trans (budget_le Q))

def Event (x : Input) (front : Front) (input : W → Packet)
    (later : W → Hash → TraceLine.Claim → Prop)
    (test : Packet → Hash → Record → Prop) (w : W) (H : Hash) :=
  (input w).x = x ∧ ∃ r, Ran (pipeline front) (input w) H r ∧
    later w H r.output ∧ ¬test (input w) H r

theorem reduction (later : W → Hash → TraceLine.Claim → Prop) :
    probability A xor Q (Event x front input later (Recovered front B)) ≤
    probability A xor Q (Event x front input later (Required front B)) + budget Q := by
  refine (Qrom.probability_split A xor Q _ _ (fun w H => Lost x front B (input w) H) ?_).trans
    (add_le_add le_rfl (combined x front B input A Q))
  rintro w H ⟨fixed,record,yes,accept,bad⟩
  by_cases hit : Lost x front B (input w) H
  · exact .inr hit
  · exact .inl ⟨fixed,record,yes,accept,fun need => bad
      (clean yes need (by rwa [fixed]))⟩

/-- No matrix hardness, terminal or arithmetic security terms have
been included in the coefficient of this theorem. -/
theorem native_reduction (pin : Sequential.Public) (valid : pin.input = some x)
    (later : W → Hash → TraceLine.Claim → Prop) :
    let selected := fun w => pin.input = some (input w).x
    let failed := fun (test : Packet → Hash → Record → Prop) w H => selected w ∧ ∃ r, Ran (pipeline front) (input w) H r ∧
      later w H r.output ∧ ¬test (input w) H r
    probability A xor Q (failed (Recovered front B)) ≤
    probability A xor Q (failed (Required front B)) + budget Q := by
  dsimp only
  have bound := reduction x front B input A Q later
  unfold Event at bound
  simp only [valid,Option.some.injEq,eq_comm (a:=x)]
  exact bound

end Cryptix.CertiAkita.Direct.Product
