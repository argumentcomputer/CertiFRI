import CryptixProofs.CertiAkita.PairedPinned

/-!
# Replay against one tagged quantum oracle

Distinct experiment keys have distinct personalized BLAKE2b inputs.
The oracle program fetches at most 83 AIR answers and 17 fold answers.
It may fetch unused fold answers on a rejection. All return values,
including the early rejects, agree with the executable verifier.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Cryptix.CertiFRI.Oracle
open Sequence (Comp move reanswer)

abbrev Lane := Ticket × Fin 17
abbrev Domain := Key 9 ⊕ Lane
abbrev Hash := Domain → Digest64

def framed : Domain → ByteArray × ByteArray
  | .inl k => (Work.domain k,k.input)
  | .inr k => (Paired.personal,Paired.input k)

theorem domain_size (k : Domain) : (framed k).1.size = 16 := by
  cases k with
  | inl k => exact Work.domain_size k
  | inr k => exact Paired.domains.1

private theorem separate (k : Key 9) : Work.domain k ≠ Paired.personal := by
  have a : Work.freshPersonal ≠ Paired.personal := by decide +kernel
  have b : OuterAir.personal ≠ Paired.personal := by decide +kernel
  have c : V2.personal ≠ Paired.personal := by decide +kernel
  unfold Work.domain
  split
  · exact a
  · cases k <;> first | exact b | exact c

theorem framed_injective : Function.Injective framed := by
  intro x y eq
  cases x <;> cases y
  · exact congrArg Sum.inl (Work.input_injective (Prod.mk.inj eq |>.elim Prod.ext))
  · exact False.elim (separate _ (Prod.mk.inj eq).1)
  · exact False.elim (separate _ (Prod.mk.inj eq).1.symm)
  · exact congrArg Sum.inr (input_injective (Prod.mk.inj eq).2)

def concrete (k : Domain) := hashWithPersonal (framed k).1 (framed k).2

theorem concrete_eq : concrete = Sum.elim Work.raw Paired.blake := by
  funext k
  cases k with
  | inl x => exact (Work.raw_eq x).symm
  | inr x => rfl

def collect : (n : ℕ) → (Fin n → Lane) → Comp Lane (Fin n → Digest64)
  | 0, _ => .pure Fin.elim0
  | n+1,f => .queryBind (f 0) fun d =>
    (collect n (fun i => f i.succ)).bind fun ds => .pure (Fin.cons d ds)

theorem collect_run (G : Coins) (n : ℕ) (f : Fin n → Lane) :
    (collect n f).run G = fun i => G (f i) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [collect,OracleComp.run_queryBind,OracleComp.run_bind,ih]
    change Fin.cons _ _ = _
    funext i
    cases i using Fin.cases <;> simp

theorem collect_cost (n : ℕ) (f : Fin n → Lane) :
    (collect n f).QueryBound n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [collect]
    intro d
    exact OracleComp.QueryBound.bind (m := 0) (ih _) (fun _ => OracleComp.queryBound_pure ..)

attribute [local irreducible] collect

def finalTest (s : FirstFold.Setup) (o : Proof) (r : Request) (p : QuadraticRoot.Point)
    (h : Answers) : Bool :=
  work (h 16) && FirstFold.checkRows s Example.commitment r p o.first (left h) &&
    secondRows s p o.first o.second (right h)

def finish (s : FirstFold.Setup) (o : Proof) (r : Request) : Comp Lane Bool :=
  match QuadraticRoot.Point.ofCoords? r.point with
  | none => .pure false
  | some p =>
    (collect 17 (fun i => (ticket Example.commitment r p o,i))).bind fun h =>
      .pure (finalTest s o r p h)

theorem finish_run (s : FirstFold.Setup) (o : Proof) (r : Request) (G : Coins) :
    (finish s o r).run G =
      (QuadraticRoot.Point.ofCoords? r.point).any
        (fun p => checkAt G s Example.commitment r p o) := by
  unfold finish
  cases QuadraticRoot.Point.ofCoords? r.point with
  | none => rfl
  | some p => rw [OracleComp.run_bind,collect_run]; rfl

private theorem after_collect (n : ℕ) (f : Fin n → Lane)
    (g : (Fin n → Digest64) → Bool) :
    ((collect n f).bind (fun h => .pure (g h))).QueryBound n :=
  OracleComp.QueryBound.bind (m := 0) (collect_cost n f) (fun _ => OracleComp.queryBound_pure ..)

theorem finish_cost (s : FirstFold.Setup) (o : Proof) (r : Request) :
    (finish s o r).QueryBound 17 := by
  unfold finish
  split
  · exact OracleComp.queryBound_pure ..
  · next p _ =>
    exact after_collect 17 (fun i => (ticket Example.commitment r p o,i))
      (finalTest s o r p)

def replay (s : FirstFold.Setup) (o : Proof) : Comp Domain Bool :=
  (move Sum.inl (reanswer Work.filter
    (OuterAir.program 9 Example.context Example.commitment o.pre))).bind fun r =>
    match r with
    | some req => move Sum.inr (finish s o req)
    | none => .pure false

theorem replay_run (s : FirstFold.Setup) (o : Proof) (H : Hash) :
    (replay s o).run H =
      (requestWith (Work.coins (H ∘ Sum.inl)) Example.context Example.commitment o.pre).any
        (fun r => (QuadraticRoot.Point.ofCoords? r.point).any
          (fun p => checkAt (H ∘ Sum.inr) s Example.commitment r p o)) := by
  rw [replay,OracleComp.run_bind,Sequence.move_run,Sequence.reanswer_run,OuterAir.program_run]
  unfold Work.coins
  cases requestWith (n := 9) (fun k => Work.filter k ((H ∘ Sum.inl) k))
      Example.context Example.commitment o.pre with
  | none => rfl
  | some r => rw [Sequence.move_run,finish_run]; rfl

theorem replay_cost (s : FirstFold.Setup) (o : Proof) : (replay s o).QueryBound 100 := by
  apply OracleComp.QueryBound.bind (m := 17) (Sequence.move_cost _ _
    (Sequence.reanswer_cost _ _ (OuterAir.program_cost ..)))
  rintro (_|r)
  · exact OracleComp.queryBound_pure ..
  · exact Sequence.move_cost _ _ (finish_cost ..)

def program (b : ByteArray) : Comp Domain Bool :=
  if compactInput b then
    match setup? seed, decode? b with
    | some s, some o => replay s o
    | _, _ => .pure false
  else .pure false

theorem program_cost (b : ByteArray) : (program b).QueryBound 100 := by
  unfold program
  split
  · split
    · exact replay_cost ..
    · exact OracleComp.queryBound_pure ..
  · exact OracleComp.queryBound_pure ..

theorem program_run (b : ByteArray) (H : Hash) :
    (program b).run H = modeled (H ∘ Sum.inl) (H ∘ Sum.inr) b := by
  unfold program modeled
  split
  · next h =>
    have small : ¬b.size ≥ 100000 := by
      intro no
      rw [compactInput,ite_eq_left no] at h
      cases h
    obtain ⟨o,read,_⟩ := (compact_iff ..).mp h
    rw [h, Bool.true_and,ite_eq_right small,read]
    cases setup? seed with
    | none => rfl
    | some s =>
      rw [replay_run]
      change _ = Paired.verifyWith _ _ s _ _ b
      rw [Paired.verifyWith,read]; rfl
  · next h => rw [Bool.eq_false_iff.mpr h]; rfl

theorem executable (b : ByteArray) : (program b).run concrete = verify b := by
  rw [program_run,concrete_eq]
  exact modeled_blake b

end Cryptix.CertiAkita.OuterAir.Paired.Pinned
