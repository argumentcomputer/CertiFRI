import CryptixProofs.CertiAkita.DirectRangeQueries
import CryptixProofs.CertiAkita.DirectTraceQrom

/-!
# One oracle program for the direct range argument

This follows all three sequential draws, including parser rejection.
The public computation never reads the committed digits. The cost
bound covers every prefix, including any failed work nonce.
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

abbrev Program (α : Type) := OracleComp (fun _ : Space => Digest64) (Option α)

def andThen? {α β : Type} (v : Program α) (k : α → Program β) : Program β :=
  v.bind fun r => match r with
    | none => .pure none
    | some x => k x

def ask {α : Type} (s : Shape) (q : Query) (k : E → Program α) : Program α :=
  if ok : q.Live s then
    .queryBind (addr s q ok) fun d => match QuadDraw.draw? d with
      | none => .pure none
      | some x => k x
  else .pure none

def probe (h : RangeContext) (xs : List E) : Query :=
  ⟨h,.point xs,h.nonces.extract (4*xs.length) (4*xs.length+4)⟩

def collect (s : Shape) (h : RangeContext) : Nat → List E → Program (List E)
  | 0,xs => .pure (some xs)
  | n+1,xs => ask s (probe h xs) fun x => collect s h n (xs ++ [x])

def message (h : RangeContext) (raw : ByteArray) (off : Nat)
    (a : Stage) (b : E) (c : Cursor) (ts : List E) : Query :=
  let last := off + 32*ts.length
  ⟨h,.sum (raw.extract 0 off) a b c ts,raw.extract last (last+4)⟩

def advance (c : Cursor) (v : E) (hi : List E) (r : E) : Cursor :=
  ⟨c.point ++ [r],update c.claim v hi r⟩

def beginAt (a : Stage) (b : E) : Cursor := ⟨[],mix b a.initial⟩

def steps (s : Shape) (h : RangeContext) (raw : ByteArray) (a : Stage) (b : E) :
    Nat → Nat → Cursor → Program Cursor
  | 0,_,c => .pure (some c)
  | n+1,off,c =>
    match QuadField.read? raw off, readPoints raw (a.phase.degree-1) (off+32) with
    | some v,some hi =>
      ask s (message h raw off a b c (v::hi)) fun r =>
        steps s h raw a b n (off+stride a.phase) (advance c v hi r)
    | _,_ => .pure none

def finish (raw : ByteArray) (off : Nat) (a : Stage) (b : E) (c : Cursor) :
    Option Claims := do
  let v ← values? raw off
  guard (c.claim = weight a.target c.point * mix b (applyGate a.phase v))
  return ⟨c.point,v⟩

def stage (s : Shape) (h : RangeContext) (raw : ByteArray) (off : Nat) (a : Stage) :
    Program Claims :=
  ask s (message h raw off a 0 ⟨[],0⟩ []) fun b =>
    andThen? (steps s h raw a b s.n (off+4) (beginAt a b))
      fun c => .pure (finish raw (off+4+s.n*stride a.phase) a b c)

def run (s : Shape) (h : RangeContext) (raw : ByteArray) : Program Claims :=
  if Ready s h ∧ raw.size = sumSize s.n then
    andThen? (collect s h s.n []) fun tau =>
      andThen? (stage s h raw 0 ⟨.range,tau,fun _ => 0⟩) fun first =>
        stage s h raw (span .range s.n) ⟨.square,first.point,first.values⟩
  else .pure none

theorem run_next {α β : Type} (v : Program α) (k : α → Program β) (H : Hash) :
    (andThen? v k).run H = (v.run H).bind (fun x => (k x).run H) := by
  rw [andThen?,OracleComp.run_bind]
  cases v.run H <;> rfl

theorem bound_next {α β : Type} {v : Program α} {k : α → Program β} {n m : Nat}
    (cost : v.QueryBound n) (rest : ∀ x, (k x).QueryBound m) :
    (andThen? v k).QueryBound (n+m) := by
  apply cost.bind
  rintro (_|x)
  · trivial
  · exact rest x

theorem bound_ask {α : Type} {s : Shape} {q : Query} {k : E → Program α} {n : Nat}
    (cost : ∀ x, (k x).QueryBound n) : (ask s q k).QueryBound (n+1) := by
  unfold ask
  split
  · intro d
    dsimp only
    split
    · trivial
    · exact cost _
  · trivial

theorem bound_collect (s : Shape) (h : RangeContext) (n : Nat) (xs : List E) :
    (collect s h n xs).QueryBound n := by
  induction n generalizing xs with
  | zero => trivial
  | succ n ih => rw [collect];exact bound_ask fun _ => ih _

theorem bound_steps (s : Shape) (h : RangeContext) (raw : ByteArray) (a : Stage) (b : E)
    (n off : Nat) (c : Cursor) : (steps s h raw a b n off c).QueryBound n := by
  induction n generalizing c off with
  | zero => trivial
  | succ n ih =>
    rw [steps]
    split
    · exact bound_ask fun _ => ih _ _
    · trivial

theorem bound_stage (s : Shape) (h : RangeContext) (raw : ByteArray) (off : Nat) (a : Stage) :
    (stage s h raw off a).QueryBound (s.n+1) := by
  unfold stage
  exact bound_ask fun _ => bound_next (m:=0) (bound_steps ..) fun _ => by trivial

theorem cost (s : Shape) (h : RangeContext) (raw : ByteArray) :
    (run s h raw).QueryBound (3*s.n+2) := by
  unfold run
  split
  · rw [show 3*s.n+2 = s.n + ((s.n+1)+(s.n+1)) by omega]
    exact bound_next (bound_collect ..) fun _ =>
      bound_next (bound_stage ..) fun _ => bound_stage ..
  · trivial

theorem upper (s : Shape) (h : RangeContext) (raw : ByteArray) :
    (run s h raw).QueryBound 80 := by
  have width := s.fits.2.2.2.1
  exact (cost ..).mono (by omega)

end Cryptix.CertiAkita.Direct.DigitCheck
