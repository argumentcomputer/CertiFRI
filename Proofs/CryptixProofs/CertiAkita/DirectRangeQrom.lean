import CryptixProofs.CertiAkita.DirectRangeSound
import CryptixProofs.CertiAkita.DirectOracleSplit

/-!
# Direct range soundness against an adaptive quantum prover

For each fold the full range argument uses at most 80 queries.
The registry is free to depend on all other addresses, including the
other fold's draws. A false alphabet check is charged here only when
all five output evaluations hold on the registered array of the exact
length. The registered commitment and those evaluations still require
authentication.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadField (p F K L E scalar model)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)
open LinkDigest (Space blake)
open Reduction (RangeContext Stage Cursor Phase Claims)
open scoped Classical

open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (rangePoint sumDraw sumRounds stage? reduce? sumSize span stride
  weight mix applyGate values? update)
open OracleReplay (trace trace_bind)
open TraceLine (Hash)

open QuadSuccessor.Radix16
open QuadSuccessor.Nibble (Table value Live Clear)
open QuadSuccessor (negativeBit)

open Qrom (Prover xor probability)

open OracleSplit (Based hide join)

variable {s : Shape} {α : Type}

private theorem ask_join (H G : Hash) (q : Query) (k : E → Program α)
    (ok : ∀ t, (k t).run (join (localTo s.edge) H G) = (k t).run H) :
    (ask s q k).run (join (localTo s.edge) H G) = (ask s q k).run H := by
  unfold ask
  split
  · next live =>
    have inside : join (localTo s.edge) H G (addr s q live) = H (addr s q live) :=
      ite_eq_left (belongs live)
    rw [OracleComp.run_queryBind,OracleComp.run_queryBind,inside]
    cases QuadDraw.draw? (H (addr s q live)) with
    | none => rfl
    | some t => exact ok t
  · rfl

private theorem collect_join (H G : Hash) (h : RangeContext) (n : Nat) (xs : List E) :
    (collect s h n xs).run (join (localTo s.edge) H G) = (collect s h n xs).run H := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [collect]
    exact ask_join H G _ _ fun _ => ih _

private theorem steps_join (H G : Hash) (h : RangeContext) (raw : ByteArray) (a : Stage)
    (b : E) (n off : Nat) (c : Cursor) :
    (steps s h raw a b n off c).run (join (localTo s.edge) H G) =
      (steps s h raw a b n off c).run H := by
  induction n generalizing off c with
  | zero => rfl
  | succ n ih =>
    rw [steps]
    split
    · exact ask_join H G _ _ fun _ => ih _ _
    · rfl

private theorem stage_join (H G : Hash) (h : RangeContext) (raw : ByteArray) (a : Stage) (i : Nat) :
    (stage s h raw i a).run (join (localTo s.edge) H G) = (stage s h raw i a).run H := by
  rw [stage]
  apply ask_join
  intro r
  rw [run_next,run_next,steps_join]
  rfl

theorem run_join (H G : Hash) (h : RangeContext) (raw : ByteArray) :
    (run s h raw).run (join (localTo s.edge) H G) = (run s h raw).run H := by
  unfold run
  split
  · simp only [run_next,collect_join,stage_join]
  · rfl

structure Ticket (e : Edge) where
  wide : Bool
  header : RangeContext
  wire : ByteArray

variable {e : Edge}

def Ticket.schema (z : Ticket e) : Shape := ⟨e,z.wide⟩

def Ticket.verify (z : Ticket e) := run z.schema z.header z.wire

def Ticket.digits (z : Ticket e) (V : Register) := V z.schema z.header.next

def Ticket.failure (z : Ticket e) (V : Register) (H : Hash) : Prop :=
  (z.digits V).size = z.schema.active ∧ ¬ Ranged z.schema (z.digits V) ∧
  ∃ last, z.verify.run H = some last ∧ Opened z.schema (z.digits V) last

def Bad (V : Register) (o : Option (Ticket e)) (H : Hash) :=
  ∃ z, o = some z ∧ z.failure V H

def execute : Option (Ticket e) → Program Claims
  | none => .pure none
  | some z => z.verify

theorem cost_execute (o : Option (Ticket e)) : (execute o).QueryBound 80 := by
  cases o with
  | none => trivial
  | some z => exact upper z.schema z.header z.wire

theorem local_event (V : Register) (o : Option (Ticket e)) :
    Based (localTo e) (Bad V o) := by
  intro H G
  have replace (z : Ticket e) :
      z.verify.run (join (localTo e) H G) = z.verify.run H :=
    run_join (s:=z.schema) H G _ _
  simp only [Bad,Ticket.failure,replace]

theorem locate {V : Register} {o : Option (Ticket e)} {H : Hash} (bad : Bad V o H) :
    ∃ z d, (z,d) ∈ trace H (execute o) ∧ marked V z d := by
  obtain ⟨t,rfl,len,no,last,runOk,good⟩ := bad
  by_contra none
  have safe : Clean V H (run t.schema t.header t.wire) :=
    fun z d mem hit => none ⟨z,d,mem,hit⟩
  exact no (clean_run safe runOk len good)

set_option exponentiation.threshold 512

def price (Q : ℕ) : ℝ := 16 * ((Q+81 : ℕ) : ℝ)^2 * (9/2^280) + 160/2^512

theorem price_le (Q : ℕ) :
    price Q ≤ (1/2^16) * (((Q+81 : ℕ) : ℝ)/2^128)^2 := by
  have lower : (1 : ℝ) ≤ ((Q+81 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+81 by omega)
  have one : (1 : ℝ) ≤ ((Q+81 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [price,div_pow]
  linarith only [one]

private def base : Space := ⟨TraceLine.tag,.empty,rfl,by decide⟩

variable {W : Type} [Fintype W]

theorem fixed (V : Register) (o : W → Option (Ticket e)) (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w => Bad V (o w)) ≤ price Q := by
  have bound := Qrom.trace_bound (fun w => execute (o w)) (marked V) (marked_rate V)
    (by positivity) A xor base Digest64.zero Qrom.xor_blank Q 80
    (fun w => Bad V (o w)) (fun _ => cost_execute _) (fun _ _ => locate)
  rw [Qrom.digest_card] at bound
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*80 = 160 by norm_num] using bound

theorem joint (book : Hash → Register) (o : Hash → W → Option (Ticket e))
    (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w H =>
      Bad (book (hide (localTo e) H)) (o (hide (localTo e) H) w) H) ≤ price Q :=
  OracleSplit.lift (localTo e) (Bad (e:=e)) local_event Q (price Q)
    (fun V select C => fixed V select C Q) book o A

end Cryptix.CertiAkita.Direct.DigitCheck
