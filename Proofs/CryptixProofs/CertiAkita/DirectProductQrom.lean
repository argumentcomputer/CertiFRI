import CryptixProofs.CertiAkita.DirectProductSound

/-!
# One physical QROM for the two direct product domains

Registration and ticket selection can use all answers outside the
current edge's product queries. Both the batching draw and every
physical round have the 24-bit work check. The measured work register
may be correlated with the whole oracle.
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

structure Request where
  problem : Instance
  sumProof : ByteArray
  productProof : ByteArray

def Request.run (r : Request) := r.problem.verify r.sumProof r.productProof

def Request.failed (z : Request) (x : Input) (G : Hash) (e : Edge)
    (V : TraceLine.Register) (H : Hash) : Prop :=
  let p := z.problem
  let u := V p.image
  Registered x G e p z.sumProof ∧ u.size = p.layout.active ∧ ¬p.Holds u ∧
    ∃ xs y, z.run.run H = some (xs,y) ∧ model y = TraceLine.flat u xs

def Loss (x : Input) (e : Edge) (G : Hash) (V : TraceLine.Register)
    (o : Option Request) (H : Hash) := ∃ z, o = some z ∧ z.failed x G e V H

def execute : Option Request → Program (List E × E)
  | none => .pure none
  | some z => z.run

theorem cost_execute (o : Option Request) : (execute o).QueryBound 29 := by
  cases o with
  | none => trivial
  | some z => exact cost ..

theorem locate {x : Input} {e : Edge} {G H : Hash} {V : TraceLine.Register} {o : Option Request}
    (bad : Loss x e G V o H) :
    ∃ z d, (z,d) ∈ trace H (execute o) ∧ marked x G e V z d := by
  obtain ⟨z,rfl,reg,len,wrong,_,_,run,openEq⟩ := bad
  by_contra none
  exact wrong (clean_pass (V:=V) reg len (fun q d mem hit => none ⟨q,d,mem,hit⟩) run openEq)

theorem ask_local {e : Edge} {q : Query} {α : Type} {k : E → Program α} {H G : Hash}
    (agree : ∀ z, region e z → H z = G z)
    (rest : ∀ x, (k x).run H = (k x).run G) : (ask e q k).run H = (ask e q k).run G := by
  unfold ask
  split
  · next good =>
    rw [OracleComp.run_queryBind,OracleComp.run_queryBind,agree _ (in_region good)]
    cases QuadDraw.draw? (G (addr e q good)) with
    | none => rfl
    | some x => exact rest _
  · rfl

theorem walk_local {e : Edge} {H G : Hash} (agree : ∀ z, region e z → H z = G z)
    (pre raw : ByteArray) (a : E) (n off : Nat) (c : Cursor) :
    (walk e pre raw a n off c).run H = (walk e pre raw a n off c).run G := by
  induction n generalizing off c with
  | zero => rfl
  | succ n ih =>
    rw [walk]
    split
    · exact ask_local agree fun _ => ih _ _
    · rfl

theorem run_local {p : Instance} {H G : Hash}
    (agree : ∀ z, region p.layout.edge z → H z = G z) (sc raw : ByteArray) :
    (p.verify sc raw).run H = (p.verify sc raw).run G := by
  unfold Instance.verify play
  apply ask_local agree
  intro a
  rw [run_next,run_next,walk_local agree]
  rfl

theorem localized (x : Input) (e : Edge) (base : Hash) (V : TraceLine.Register)
    (o : Option Request) : OracleSplit.Based (region e) (Loss x e base V o) := by
  intro H G
  have same (p : Instance) (edge : p.layout.edge = e) (sc raw : ByteArray) :
      (p.verify sc raw).run (join (region e) H G) = (p.verify sc raw).run H := by
    apply run_local
    intro z used
    rw [edge] at used
    exact ite_eq_left used
  apply propext
  constructor
  · rintro ⟨z,ok,reg,sz,wrong,xs,y,yes,eq⟩
    refine ⟨z,ok,reg,sz,wrong,xs,y,?_,eq⟩
    rwa [Request.run,same _ reg.edge] at yes
  · rintro ⟨z,ok,reg,sz,wrong,xs,y,yes,eq⟩
    refine ⟨z,ok,reg,sz,wrong,xs,y,?_,eq⟩
    rw [Request.run,same _ reg.edge]
    exact yes

set_option exponentiation.threshold 512

def price (Q : ℕ) := 16 * ((Q+30 : ℕ) : ℝ)^2 * (1893/2^280) + 58/2^512

theorem price_le (Q : ℕ) :
    price Q ≤ (1/512) * (((Q+81 : ℕ) : ℝ)/2^128)^2 := by
  have mono : ((Q+30 : ℕ) : ℝ)^2 ≤ ((Q+81 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  have lower : (1 : ℝ) ≤ ((Q+81 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+81 by omega)
  have one : (1 : ℝ) ≤ ((Q+81 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [price,div_pow]
  linarith only [mono,one]

private def blank : Space := ⟨tag,.empty,rfl,by decide⟩

variable {W : Type} [Fintype W]

theorem bound (x : Input) (e : Edge) (G : Hash) (V : TraceLine.Register)
    (select : W → Option Request) (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w => Loss x e G V (select w)) ≤ price Q := by
  have h := Qrom.trace_bound (fun w => execute (select w)) (marked x G e V)
    (rate x G e V) (by positivity) A xor blank Digest64.zero Qrom.xor_blank Q 29
    (fun w => Loss x e G V (select w)) (fun _ => cost_execute _) (fun _ _ => locate)
  rw [Qrom.digest_card] at h
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*29 = 58 by norm_num] using h

theorem joint (x : Input) (e : Edge) (book : Hash → TraceLine.Register)
    (select : Hash → W → Option Request) (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w H =>
      let G := hide (region e) H
      Loss x e G (book G) (select G w) H) ≤ price Q :=
  OracleSplit.lift (region e) (fun G => Loss x e G (book G))
    (fun G => localized x e G (book G)) Q (price Q)
    (fun G sel C => bound x e G (book G) sel C Q) id select A

end Cryptix.CertiAkita.Direct.Product
