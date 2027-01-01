import CryptixProofs.CertiAkita.DirectProductLabel

/-!
# Bounded oracle program for both direct product arguments

Only the prior transcript, the public instance and the actual proof
bytes enter the verifier. A registered vector is needed for analysis
but never participates in this program.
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
open QuadSuccessor.Radix16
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

def ask {α : Type} (e : Edge) (q : Query) (k : E → Program α) : Program α :=
  if h : q.live e then
    .queryBind (addr e q h) fun d =>
      match QuadDraw.draw? d with
      | none => .pure none
      | some x => k x
  else .pure none

def advance (c : Cursor) (lo hi r : E) : Cursor :=
  ⟨c.point ++ [r],lo+r*(c.claim-lo-lo-hi+r*hi)⟩

def walk (e : Edge) (pre raw : ByteArray) (a : E) : ℕ → ℕ → Cursor → Program Cursor
  | 0,_,c => .pure (some c)
  | n+1,off,c =>
    match QuadField.read? raw off, QuadField.read? raw (off+32) with
    | some lo,some hi =>
      ask e ⟨pre,a,c,lo,hi,false,raw.extract (off+64) (off+68)⟩ fun r =>
        walk e pre raw a n (off+68) (advance c lo hi r)
    | _,_ => .pure none

def endAt (n : ℕ) (weight : List E → E) (raw : ByteArray) (c : Cursor) :
    Option (List E × E) := do
  let y ← QuadField.read? raw (4+68*n)
  guard (c.point.length = n ∧ c.claim = weight c.point * y)
  return (c.point,y)

def play (e : Edge) (pre raw : ByteArray) (n : ℕ) (initial : E → E)
    (weight : E → List E → E) : Program (List E × E) :=
  ask e ⟨pre,0,⟨[],0⟩,0,0,true,raw.extract 0 4⟩ fun a =>
    andThen? (walk e pre raw a n 4 ⟨[],initial a⟩) fun c =>
      .pure (endAt n (weight a) raw c)

def Instance.context : Instance → Reduction.RangeContext
  | .source h _ _ => h.rangeContext
  | .carried h _ _ => h.rangeContext

def Instance.pre (p : Instance) (sc : ByteArray) := prefixBytes p.context sc

def Instance.verify (p : Instance) (sc raw : ByteArray) :=
  play p.layout.edge (p.pre sc) raw (p.layout.n+2) p.initial p.publicWeight

theorem bound_ask {α : Type} {e : Edge} {q : Query} {k : E → Program α} {n : ℕ}
    (cost : ∀ x, (k x).QueryBound n) : (ask e q k).QueryBound (n+1) := by
  unfold ask
  split
  · intro d
    dsimp only
    split
    · trivial
    · exact cost _
  · trivial

theorem bound_walk (e : Edge) (pre raw : ByteArray) (a : E) (n off : ℕ) (c : Cursor) :
    (walk e pre raw a n off c).QueryBound n := by
  induction n generalizing off c with
  | zero => trivial
  | succ n ih =>
    rw [walk]
    split
    · exact bound_ask fun _ => ih _ _
    · trivial

theorem cost (p : Instance) (sc raw : ByteArray) : (p.verify sc raw).QueryBound 29 := by
  unfold Instance.verify play
  apply bound_ask
  intro x
  have le : p.layout.n+2 ≤ 28 := Nat.add_le_add p.layout.fits.2.2.2.1 (le_refl _)
  exact DigitCheck.bound_next (m:=0) ((bound_walk ..).mono le) fun _ => by trivial

theorem ask_blake {α : Type} {e : Edge} (q : Query) (k : E → Program α)
    (localKey : q.pre.extract 8 24 = e.tag) (size : q.pre.size ≤ 32768)
    (pt : q.cursor.point.length ≤ 28) :
    (ask e q k).run blake =
      (Reduction.productDraw q.pre q.alpha q.cursor q.low q.high q.start q.nonce).bind
        fun x => (k x).run blake := by
  by_cases len : q.nonce.size = 4
  · have live : q.live e := ⟨localKey,size,pt,len⟩
    rw [ask,dite_eq_left live,OracleComp.run_queryBind]
    have actual : Reduction.productDraw q.pre q.alpha q.cursor q.low q.high q.start q.nonce =
        QuadDraw.draw? (blake (addr e q live)) := by
      simp only [Reduction.productDraw,Reduction.draw?,guard,len,ite_true,Option.bind_eq_bind,
        Option.bind_some,Option.pure_def,blake,addr,tag,Query.parts,List.cons_append,List.nil_append]
    rw [actual]
    cases QuadDraw.draw? (blake (addr e q live)) <;> rfl
  · have no : ¬q.live e := fun z => len z.2.2.2
    rw [ask,dite_eq_right no,Reduction.productDraw,Reduction.draw?,guard,ite_eq_right len]
    rfl

theorem walk_blake {e : Edge} {pre : ByteArray} (raw : ByteArray) (a : E)
    (n off : ℕ) (c : Cursor) (localKey : pre.extract 8 24 = e.tag) (size : pre.size ≤ 32768)
    (len : c.point.length+n ≤ 28) :
    (walk e pre raw a n off c).run blake = Reduction.productRounds pre raw a n off c := by
  induction n generalizing off c with
  | zero => rfl
  | succ n ih =>
    rw [walk,Reduction.productRounds]
    cases lo : QuadField.read? raw off with
    | none => rfl
    | some x =>
      cases hi : QuadField.read? raw (off+32) with
      | none => rfl
      | some y =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [ask_blake (e:=e) ⟨pre,a,c,x,y,false,_⟩ _ localKey size
          (show c.point.length ≤ 28 by omega)]
        dsimp only
        congr 1
        funext r
        exact ih _ _ (by simp only [advance,List.length_append,List.length_cons,List.length_nil];omega)

theorem play_blake {e : Edge} {pre : ByteArray} (raw : ByteArray) {n : ℕ}
    (initial : E → E) (weight : E → List E → E) (localKey : pre.extract 8 24 = e.tag)
    (size : pre.size ≤ 32768) (le : n ≤ 28) :
    (play e pre raw n initial weight).run blake = (do
      let a ← Reduction.productDraw pre 0 ⟨[],0⟩ 0 0 true (raw.extract 0 4)
      let c ← Reduction.productRounds pre raw a n 4 ⟨[],initial a⟩
      endAt n (weight a) raw c) := by
  rw [play,ask_blake (e:=e) ⟨pre,0,⟨[],0⟩,0,0,true,_⟩ _ localKey size (show 0 ≤ 28 by decide)]
  simp only [Option.bind_eq_bind,run_next,OracleComp.run_pure]
  congr 1
  funext a
  rw [walk_blake raw a n 4 _ localKey size (by simpa only [List.length_nil,zero_add] using le)]

end Cryptix.CertiAkita.Direct.Product
