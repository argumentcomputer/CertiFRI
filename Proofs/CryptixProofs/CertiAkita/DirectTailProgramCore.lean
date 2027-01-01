import Cryptix.CertiAkita.DirectTailReader
import CryptixProofs.CertiAkita.DirectProductProgram

/-!
# Oracle program for the packed-tail product transcript

The program keeps the setup and signed lane family fixed. Only the
product draws use the oracle. Their tag is specific to the tail, and
their framed payload has the same field and cursor order as the first
two product transcripts. The energy check and next-session bytes are
computed by the executable reader's functions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F)
open Reduction (Cursor Pending)
open Product (Query)
open DigitCheck (Program andThen? frame_size frame_nil frame_inj)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Cryptix.CertiFRI.Oracle (OracleComp)
open scoped Classical

def tag := productTag.toUTF8

def live (q : Query) :=
  q.pre.size ≤ 32768 ∧ q.cursor.point.length ≤ 22 ∧ q.nonce.size = 4

theorem query_size {q : Query} (ok : live q) :
    (framed q.parts).size ≤ DigitCheck.limit := by
  obtain ⟨cap,len,nonce⟩ := ok
  simp only [Query.parts,frame_size,frame_nil,fields_size,QuadField.encode_size,
    Fp128.le_size,nonce,← Nat.add_assoc]
  unfold DigitCheck.limit
  omega

def addr (q : Query) (ok : live q) : Space :=
  ⟨tag,framed q.parts,rfl,query_size ok⟩

theorem recover {q r : Query} {hq : live q} {hr : live r}
    (eq : addr q hq = addr r hr) : q = r := by
  have msg := congrArg Space.message eq
  simp only [addr] at msg
  have same := frame_inj (query_size hq) msg
  simp only [Query.parts,List.cons.injEq] at same
  obtain ⟨pre,a,v,xs,lo,hi,_,flag,nonce,_⟩ := same
  have start : q.start = r.start := by
    cases h : q.start <;> cases k : r.start <;> rw [h,k] at flag <;>
      exact False.elim ((by decide +kernel : _ ≠ _) flag)
  exact Query.mk.injEq .. |>.mpr ⟨pre,QuadField.encode_injective a,
    Cursor.mk.injEq .. |>.mpr ⟨TraceLine.points_injective xs,QuadField.encode_injective v⟩,
    QuadField.encode_injective lo,QuadField.encode_injective hi,start,nonce⟩

def ask {α : Type} (q : Query) (k : E → Program α) : Program α :=
  if ok : live q then
    .queryBind (addr q ok) fun d =>
      match QuadDraw.draw? d with
      | none => .pure none
      | some x => k x
  else .pure none

def walk (pre raw : ByteArray) (a : E) : ℕ → ℕ → Cursor → Program Cursor
  | 0,_,c => .pure (some c)
  | n+1,off,c =>
    match QuadField.read? raw off, QuadField.read? raw (off+32) with
    | some lo,some hi =>
      ask ⟨pre,a,c,lo,hi,false,raw.extract (off+64) (off+68)⟩ fun r =>
        walk pre raw a n (off+68) (Tail.advance c lo hi r)
    | _,_ => .pure none

def initial (h : Header) (proof : ByteArray) : Query :=
  ⟨h.prior,0,⟨[],0⟩,0,0,true,proof.extract headerBytes (headerBytes+4)⟩

def finish (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (proof : ByteArray) (alpha : E) (last : Cursor) : Option Pending := do
  let y ← QuadField.read? proof (headerBytes+4+68*Tail.variables h.a)
  guard (last.point.length = Tail.variables h.a)
  guard (finalCheck (evaluateWith h setup ch alpha last.point) (beta alpha) y last.claim)
  return ⟨h.next,last.point,y,nextSession h.prev proof last.point y⟩

def program (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (proof : ByteArray) : Program Pending :=
  if setup.size = h.a.capacity ∧ proof.size = proofBytes h.a then
    ask (initial h proof) fun alpha =>
      andThen? (walk h.prior proof alpha (Tail.variables h.a) (headerBytes+4)
        ⟨[],target h alpha⟩) fun last =>
        .pure (finish h setup ch proof alpha last)
  else .pure none

theorem bound_ask {α : Type} {q : Query} {k : E → Program α} {n : ℕ}
    (cost : ∀ x, (k x).QueryBound n) : (ask q k).QueryBound (n+1) := by
  unfold ask
  split
  · intro d
    dsimp only
    split
    · trivial
    · exact cost _
  · trivial

theorem bound_walk (pre raw : ByteArray) (a : E) (n off : ℕ) (c : Cursor) :
    (walk pre raw a n off c).QueryBound n := by
  induction n generalizing off c with
  | zero => trivial
  | succ n ih =>
    rw [walk]
    split
    · exact bound_ask fun _ => ih _ _
    · trivial

theorem program_bound (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (proof : ByteArray) : (program h setup ch proof).QueryBound (Tail.variables h.a+1) := by
  unfold program
  split
  · exact bound_ask fun _ => DigitCheck.bound_next (m:=0) (bound_walk ..) fun _ => by trivial
  · trivial

theorem cost (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (proof : ByteArray) : (program h setup ch proof).QueryBound 23 :=
  (program_bound ..).mono (by cases h.a <;> decide)

end Cryptix.CertiAkita.Direct.Tail.Replay
