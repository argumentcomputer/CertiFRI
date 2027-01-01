import CryptixProofs.CertiAkita.DirectSequenceOrder

/-!
# Both direct range checks and the conjugate switch in one QROM

The result prices these parts of the actual direct schedule. It does
not make a registration or extraction assumption disappear. The
residual event still contains the two groups of authenticated values
and the packed opening. All events carry the same final continuation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Sequential

open DigitCheck (Edge Shape Ready Ticket Register localTo)
open TraceLine (Hash Claim)
open Reduction (Claims Pending)
open Qrom (Prover xor probability)
open LinkDigest (Space blake)
open OracleSplit (hide join)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

open DigitCheck (Opened Ranged)

abbrev Book := Edge → Hash → TraceLine.Register

def lookup (B : Book) (e : Edge) (H : Hash) : TraceLine.Register :=
  B e (omitEdge e (TraceLine.view H))

def table (B : Book) (e : Edge) (H : Hash) : Register :=
  fun _ => lookup B e H

structure Record where
  left : Ticket .first
  right : Ticket .second
  firstValues : Claims
  secondValues : Claims
  ticket : TraceLine.Ticket
  output : Claim

def Ran (f : Surround) (p : Packet) (H : Hash) (r : Record) :=
  select f p H .first = some r.left ∧ r.left.verify.run H = some r.firstValues ∧
  select f p H .second = some r.right ∧ r.right.verify.run H = some r.secondValues ∧
  last f p H = some r.ticket ∧ r.ticket.prev.cm = r.right.header.next ∧
    r.ticket.replay H = some r.output

theorem ran_iff {f : Surround} {p : Packet} {H : Hash} {c : Claim} :
    execute f p H = some c ↔ ∃ r, Ran f p H r ∧ r.output = c := by
  constructor
  · intro ok
    obtain ⟨a,b,ca,cb,z,run⟩ := reached ok
    exact ⟨⟨a,b,ca,cb,z,c⟩,run,rfl⟩
  · rintro ⟨r,⟨_,_,_,_,lastOk,_,yes⟩,rfl⟩
    rw [execute,lastOk,Option.bind_some,yes]

/-- No hidden vector is supplied by the wire. The same second vector
is used in its digit claims and in the final packed evaluation. -/
def ValidDigits {e : Edge} (z : Ticket e) (V : TraceLine.Register) (c : Claims) :=
  let u := V z.header.next
  u.size = z.schema.active ∧ Opened z.schema u c

def Owed (B : Book) (H : Hash) (r : Record) :=
  ValidDigits r.left (lookup B .first H) r.firstValues ∧
  ValidDigits r.right (lookup B .second H) r.secondValues ∧
  TraceLine.Correct (lookup B .second H r.right.header.next) r.output

def Conclusions (B : Book) (H : Hash) (r : Record) :=
  Ranged r.left.schema (lookup B .first H r.left.header.next) ∧
  Ranged r.right.schema (lookup B .second H r.right.header.next) ∧
  TraceLine.Original (lookup B .second H r.right.header.next) r.ticket.prev

def RangeLoss (f : Surround) (B : Book) (e : Edge) (p : Packet) (H : Hash) :=
  DigitCheck.Bad (table B e H) (select f p H e) H

def LineLoss (f : Surround) (B : Book) (p : Packet) (H : Hash) :=
  TraceLine.Marked (lookup B .second H) (last f p H) H

def Loss (f : Surround) (B : Book) (p : Packet) (H : Hash) :=
  RangeLoss f B .first p H ∨ RangeLoss f B .second p H ∨ LineLoss f B p H

theorem clean {f : Surround} {B : Book} {p : Packet} {H : Hash} {r : Record}
    (ran : Ran f p H r) (need : Owed B H r) (safe : ¬Loss f B p H) :
    Conclusions B H r := by
  obtain ⟨left,firstOk,right,secondOk,hit,key,line⟩ := ran
  obtain ⟨⟨asize,av⟩,⟨bsize,bv⟩,packed⟩ := need
  refine ⟨?_,?_,?_⟩
  · by_contra wrong
    exact safe (.inl ⟨r.left,left,asize,wrong,r.firstValues,firstOk,av⟩)
  · by_contra wrong
    exact safe (.inr (.inl ⟨r.right,right,bsize,wrong,r.secondValues,secondOk,bv⟩))
  · by_contra wrong
    apply safe
    right;right
    rw [LineLoss,hit]
    rw [← key] at wrong packed
    exact ⟨r.ticket,rfl,wrong,r.output,line,packed⟩

variable {W : Type} [Fintype W] (f : Surround) (B : Book)
    (input : W → Packet) (A : Prover Space Digest64 W) (Q : ℕ)

theorem range_bound (e : Edge) :
    probability A xor Q (fun w H => RangeLoss f B e (input w) H) ≤ DigitCheck.price Q := by
  have bound := DigitCheck.joint (e:=e) (fun G _ => B e (TraceLine.view G))
    (fun G w => select f (input w) G e) A Q
  unfold RangeLoss table lookup
  have comm (H : Hash) : TraceLine.view (hide (localTo e) H) =
      omitEdge e (TraceLine.view H) := line_range e H
  have stable (w : W) (H : Hash) : select f (input w) (hide (localTo e) H) e =
      select f (input w) H e := select_stable ..
  simpa only [comm,stable] using bound

theorem line_bound :
    probability A xor Q (fun w H => LineLoss f B (input w) H) ≤ TraceLine.price Q := by
  have bound := TraceLine.joint (fun G => B .second (omitEdge .second G))
    (fun G w => last f (input w) G) A Q
  simpa only [LineLoss,lookup,line_stable] using bound

set_option exponentiation.threshold 512

def price (Q : ℕ) : ℝ := (1/2^14) * (((Q+81 : ℕ) : ℝ)/2^128)^2

theorem price_le : DigitCheck.price Q + (DigitCheck.price Q + TraceLine.price Q) ≤ price Q := by
  have mono : ((Q+2 : ℕ) : ℝ)^2 ≤ ((Q+81 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  have a := DigitCheck.price_le Q
  have b := TraceLine.price_le Q
  rw [price]
  rw [div_pow] at a b ⊢
  linarith only [a,b,mono]

theorem joint :
    probability A xor Q (fun w H => Loss f B (input w) H) ≤ price Q := by
  let P := fun e w H => RangeLoss f B e (input w) H
  let R := fun w H => LineLoss f B (input w) H
  let U := fun w H => P .second w H ∨ R w H
  have left := Qrom.probability_split A xor Q (fun w H => Loss f B (input w) H)
    (P .first) U (fun _ _ h => h)
  have right := Qrom.probability_split A xor Q U (P .second) R (fun _ _ h => h)
  exact left.trans ((add_le_add (range_bound f B input A Q .first)
    (right.trans (add_le_add (range_bound f B input A Q .second) (line_bound f B input A Q)))).trans
      (price_le Q))

/-- The subsequent acceptance test may inspect the entire oracle.
No product of conditional success probabilities appears. -/
theorem reduction (later : W → Hash → Claim → Prop) :
    probability A xor Q (fun w H => ∃ r, Ran f (input w) H r ∧ later w H r.output ∧
      ¬ Conclusions B H r) ≤
    probability A xor Q (fun w H => ∃ r, Ran f (input w) H r ∧ later w H r.output ∧
      ¬ Owed B H r) + price Q := by
  refine (Qrom.probability_split A xor Q _ _
    (fun w H => Loss f B (input w) H) ?_).trans
      (add_le_add le_rfl (joint f B input A Q))
  rintro w H ⟨r,ran,accept,bad⟩
  by_cases wrong : Loss f B (input w) H
  · exact .inr wrong
  · exact .inl ⟨r,ran,accept,fun need => bad (clean ran need wrong)⟩

end Cryptix.CertiAkita.Direct.Sequential
