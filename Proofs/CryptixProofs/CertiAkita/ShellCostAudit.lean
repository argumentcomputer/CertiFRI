import CryptixProofs.CertiAkita.ShellCostExact
import CryptixProofs.CertiAkita.ShellCostRepeat

/-!
# Audit of scalar shell query accounting

The recorded scripts count original scalar oracle calls. The response
with a second reverse restores the workspace. The terminal variant
retains its projected workspace. Neither the unitary gates nor
postprocessing are given a time bound. The comparison game has a
separate matrix-witness event and uses the supplied blocks for scoring.
-/

open Cryptix.CertiAkita.Shallow

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellCost.Change : Plan → Type :=
fun p => Option (Lane p × Cryptix.CertiBlake2b.Digest64)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Change

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.oracle : {p : Plan} →
  ShellTicket.Table p → ShellCost.Change p → ShellTicket.Table p :=
fun {p} H x =>
  match x with
  | none => H
  | some (x, d) => Function.update H x d
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.oracle

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.query : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellTicket.Table p → ShellCost.Iso p W :=
fun {p} {W} [Fintype W] H =>
  Cryptix.CertiAkita.Qrom.Reprogram.reversible (Cryptix.CertiAkita.Qrom.Reprogram.ask Cryptix.CertiAkita.Qrom.xor H) ⋯
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.query

/--
info: inductive Cryptix.CertiAkita.Shallow.ShellCost.Circuit : Plan → (W : Type) → [Fintype W] → Type
number of parameters: 3
constructors:
Cryptix.CertiAkita.Shallow.ShellCost.Circuit.fixed : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Iso p W → ShellCost.Circuit p W
Cryptix.CertiAkita.Shallow.ShellCost.Circuit.call : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Change p → ShellCost.Circuit p W
Cryptix.CertiAkita.Shallow.ShellCost.Circuit.seq : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Circuit p W → ShellCost.Circuit p W → ShellCost.Circuit p W
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Circuit.calls : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Circuit p W → ℕ :=
fun {p} {W} [Fintype W] x => ShellCost.Circuit.brecOn x ShellCost.Circuit.calls._f
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit.calls

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Circuit.eval : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellTicket.Table p → ShellCost.Circuit p W → ShellCost.Iso p W :=
fun {p} {W} [Fintype W] H x => ShellCost.Circuit.brecOn x (ShellCost.Circuit.eval._f H)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit.eval

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Circuit.reverse : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Circuit p W → ShellCost.Circuit p W :=
fun {p} {W} [Fintype W] x => ShellCost.Circuit.brecOn x ShellCost.Circuit.reverse._f
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit.reverse

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Circuit.steps : {p : Plan} →
  {W : Type} → [inst : Fintype W] → (ℕ → ShellCost.Iso p W) → ShellCost.Change p → ℕ → ℕ → ShellCost.Circuit p W :=
fun {p} {W} [Fintype W] gate change i x =>
  Nat.brecOn (motive := fun x => ℕ → ShellCost.Circuit p W) x (ShellCost.Circuit.steps._f gate change) i
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit.steps

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.extend : {p : Plan} →
  {W : Type} → ShellCost.Vec p W → ShellCost.Vec p (W × Cryptix.CertiBlake2b.Digest64) :=
fun {p} {W} ψ =>
  Cryptix.CertiAkita.Qrom.Reprogram.euclidean fun t =>
    ψ.ofLp (t.1, t.2.1, t.2.2.1) / ↑√↑(Fintype.card Cryptix.CertiBlake2b.Digest64)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.extend

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.physical : {p : Plan} →
  {W : Type} →
    [inst : Fintype W] →
      Lane p → Cryptix.CertiBlake2b.Digest64 → ShellCost.Circuit p (W × Cryptix.CertiBlake2b.Digest64) :=
fun {p} {W} [Fintype W] x d =>
  have swapGate := ShellCost.Circuit.fixed (ShellCost.permute (Function.Involutive.toPerm (ShellCost.swapAt x) ⋯));
  have turn := ShellCost.Circuit.fixed (ShellCost.permute (Function.Involutive.toPerm (ShellCost.toggleAt x d) ⋯));
  swapGate.seq ((ShellCost.Circuit.call none).seq (swapGate.seq turn))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.physical

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Circuit.direct : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Circuit p W → Prop :=
fun {p} {W} [Fintype W] x => ShellCost.Circuit.brecOn x ShellCost.Circuit.direct._f
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit.direct

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Circuit.lower : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Circuit p W → ShellCost.Circuit p (W × Cryptix.CertiBlake2b.Digest64) :=
fun {p} {W} [Fintype W] x => ShellCost.Circuit.brecOn x ShellCost.Circuit.lower._f
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Circuit.lower

/--
info: inductive Cryptix.CertiAkita.Shallow.ShellCost.Realizes : (p : Plan) → {X Y : Type} → ShellCost.Script p X Y → ℕ → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.Shallow.ShellCost.Realizes.gates : ∀ {p : Plan} {X : Type} [inst : Fintype X]
  (c : ShellCost.Circuit p X) (physical : ShellCost.Circuit p (X × Cryptix.CertiBlake2b.Digest64)),
  physical.direct →
    (∀ (H : ShellTicket.Table p) (ψ : ShellCost.Vec p X),
        (ShellCost.Circuit.eval H physical) (ShellCost.extend ψ) = ShellCost.extend ((ShellCost.Circuit.eval H c) ψ)) →
      ShellCost.Realizes p (ShellCost.Script.gates c) physical.calls
Cryptix.CertiAkita.Shallow.ShellCost.Realizes.add : ∀ {p : Plan} {X : Type} (n : ℕ) (x : Lane p),
  ShellCost.Realizes p (ShellCost.Script.add n x) 0
Cryptix.CertiAkita.Shallow.ShellCost.Realizes.drop : ∀ {p : Plan} {X : Type} (n : ℕ) (x : Lane p),
  ShellCost.Realizes p (ShellCost.Script.drop n x) 0
Cryptix.CertiAkita.Shallow.ShellCost.Realizes.select : ∀ {p : Plan} {X : Type} (P : ShellTicket.Register p X → Prop),
  ShellCost.Realizes p (ShellCost.Script.select P) 0
Cryptix.CertiAkita.Shallow.ShellCost.Realizes.seq : ∀ {p : Plan} {X Y Z : Type} {a : ShellCost.Script p X Y}
  {b : ShellCost.Script p Y Z} {m n : ℕ},
  ShellCost.Realizes p a m → ShellCost.Realizes p b n → ShellCost.Realizes p (a.seq b) (m + n)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Realizes

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.keep : {S : Type} →
  (S → Prop) → Cryptix.CertiAkita.Quantum.State S → Cryptix.CertiAkita.Quantum.State S :=
fun {S} P ψ => Cryptix.CertiAkita.Qrom.Reprogram.euclidean (Cryptix.CertiFRI.Qrom.proj P ψ.ofLp)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.keep

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.prefixCalls : (Q : ℕ) → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → ℕ :=
fun Q x =>
  match x with
  | none => Q
  | some (i, snd) => ↑i
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.prefixCalls

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.responseCalls : (Q : ℕ) → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → ℕ :=
fun Q j => Q - ShellCost.prefixCalls Q j
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.responseCalls

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.prepare : {p : Plan} →
  {W : Type} →
    [inst : Fintype W] →
      Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
        (Q : ℕ) → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → ShellCost.Circuit p W :=
fun {p} {W} [Fintype W] A Q j => ShellCost.Circuit.steps (ShellCost.gate A) none 0 (ShellCost.prefixCalls Q j)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.prepare

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.resume : {p : Plan} →
  {W : Type} →
    [inst : Fintype W] →
      Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
        (Q : ℕ) →
          Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → Lane p → Cryptix.CertiBlake2b.Digest64 → ShellCost.Circuit p W :=
fun {p} {W} [Fintype W] A Q j x d =>
  match j with
  | none => ShellCost.Circuit.fixed (LinearIsometryEquiv.refl ℂ (ShellCost.Vec p W))
  | some (i, b) =>
    (ShellCost.Circuit.call (if b = true then some (x, d) else none)).seq
      (ShellCost.Circuit.steps (ShellCost.gate A) (some (x, d)) (↑i + 1) (Q - 1 - ↑i))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.resume

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.measured : {p : Plan} →
  {W B : Type} →
    [inst : Fintype W] →
      Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
        (Q : ℕ) →
          Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
            Lane p → ShellTicket.Table p → (W → B) → (B → Lane p) → ShellCost.Vec p W :=
fun {p} {W B} [Fintype W] A Q j x H packet choose =>
  ShellCost.keep (ShellCost.atKey Q j x packet choose)
    ((ShellCost.Circuit.eval H (ShellCost.prepare A Q j)) (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.measured

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.predicate : {p : Plan} →
  {B : Type} → (B → ScalarProgram p Bool) → B → ShellTicket.Oracle p → Prop :=
fun {p} {B} test b G => Cryptix.CertiFRI.Oracle.OracleComp.run G (test b) = true
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.predicate

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.routed : {p : Plan} →
  {W B : Type} →
    (W → B) →
      (B → ScalarProgram p Bool) → ShellTicket.Register p W → Cryptix.CertiAkita.OuterAir.Sequence.Comp (Lane p) Bool :=
fun {p} {W B} packet test t => Cryptix.CertiAkita.OuterAir.Sequence.move (⇑(address p).symm) (test (packet t.2.2))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.routed

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.recorded : {p : Plan} →
  {W : Type} → (Nv : ℕ) → ShellCost.Extended p W Nv → ShellTicket.Table p :=
fun {p} {W} Nv s k =>
  match List.find? (fun j => decide (Cryptix.CertiFRI.Qrom.verTrX s j = some k)) (List.finRange Nv) with
  | some j => Cryptix.CertiFRI.Qrom.verTrY s j
  | none => Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.recorded

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.queries : {p : Plan} →
  {W B : Type} →
    (W → B) →
      (B → ScalarProgram p Bool) →
        (Nv : ℕ) →
          Lane p →
            [inst : Fintype W] → Cryptix.CertiBlake2b.Digest64 → ℕ → ShellCost.Circuit p (W × ShellCost.Scratch p Nv) :=
fun {p} {W B} packet test Nv x [Fintype W] d x_1 => Nat.brecOn x_1 (ShellCost.queries._f packet test Nv x d)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.queries

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.verifier : {p : Plan} →
  {W B : Type} →
    (W → B) →
      (B → ScalarProgram p Bool) →
        (Nv : ℕ) →
          Lane p →
            [inst : Fintype W] → Cryptix.CertiBlake2b.Digest64 → ShellCost.Circuit p (W × ShellCost.Scratch p Nv) :=
fun {p} {W B} packet test Nv x [Fintype W] d =>
  (ShellCost.queries packet test Nv x d Nv).seq
    (ShellCost.Circuit.fixed (ShellCost.permute (Cryptix.CertiFRI.Qrom.verFinalPerm x Nv)))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.verifier

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.observed : {p : Plan} →
  {W B R : Type} →
    (W → B) →
      (B → Lane p) →
        (B → ScalarProgram p Bool) →
          (Cryptix.CertiBlake2b.Digest64 → B → R) →
            (Nv : ℕ) → Lane p → Cryptix.CertiBlake2b.Digest64 → R → ShellCost.Extended p W Nv → Prop :=
fun {p} {W B R} packet choose test answer Nv x d a s =>
  have t := Cryptix.CertiFRI.Qrom.verSavedAdv s;
  have b := packet t.2.2;
  (choose b = x ∧
      Cryptix.CertiFRI.Oracle.OracleComp.run (ShellCost.recorded Nv s) (ShellCost.routed packet test t) = true) ∧
    answer d b = a
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.observed

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.selectedReply : {p : Plan} →
  {W B R : Type} →
    (W → B) →
      (B → Lane p) →
        (B → ScalarProgram p Bool) →
          (Cryptix.CertiBlake2b.Digest64 → B → R) →
            Lane p → Cryptix.CertiBlake2b.Digest64 → R → ShellTicket.Table p → ShellTicket.Register p W → Prop :=
fun {p} {W B R} packet choose test answer x d a H t =>
  have b := packet t.2.2;
  ShellTicket.pass p choose (ShellCost.predicate test) H x d b ∧ answer d b = a
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.selectedReply

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.verifyAndKeep : {p : Plan} →
  {W B R : Type} →
    [Fintype W] →
      (W → B) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) →
            (Cryptix.CertiBlake2b.Digest64 → B → R) →
              (Nv : ℕ) →
                Lane p →
                  Cryptix.CertiBlake2b.Digest64 →
                    R →
                      ShellTicket.Table p →
                        ShellCost.Vec p W → Cryptix.CertiAkita.Quantum.State (ShellCost.Extended p W Nv) :=
fun {p} {W B R} [Fintype W] packet choose test answer Nv x d a H ψ =>
  ShellCost.keep (ShellCost.observed packet choose test answer Nv x d a)
    ((ShellCost.Circuit.eval H (ShellCost.verifier packet test Nv x d)) (ShellCost.attach Nv x ψ))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.verifyAndKeep

/--
info: inductive Cryptix.CertiAkita.Shallow.ShellCost.Script : Plan → Type → Type → Type 1
number of parameters: 1
constructors:
Cryptix.CertiAkita.Shallow.ShellCost.Script.gates : {p : Plan} →
  {W : Type} → [inst : Fintype W] → ShellCost.Circuit p W → ShellCost.Script p W W
Cryptix.CertiAkita.Shallow.ShellCost.Script.add : {p : Plan} →
  {W : Type} → (n : ℕ) → Lane p → ShellCost.Script p W (W × ShellCost.Scratch p n)
Cryptix.CertiAkita.Shallow.ShellCost.Script.drop : {p : Plan} →
  {W : Type} → (n : ℕ) → Lane p → ShellCost.Script p (W × ShellCost.Scratch p n) W
Cryptix.CertiAkita.Shallow.ShellCost.Script.select : {p : Plan} →
  {W : Type} → (ShellTicket.Register p W → Prop) → ShellCost.Script p W W
Cryptix.CertiAkita.Shallow.ShellCost.Script.seq : {p : Plan} →
  {U V W : Type} → ShellCost.Script p U V → ShellCost.Script p V W → ShellCost.Script p U W
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Script

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Script.calls : {p : Plan} → {U V : Type} → ShellCost.Script p U V → ℕ :=
fun {p} {U V} s => ShellCost.Script.brecOn s (@ShellCost.Script.calls._f p)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Script.calls

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.Script.eval : {p : Plan} →
  ShellTicket.Table p → {U V : Type} → ShellCost.Script p U V → ShellCost.Vec p U → ShellCost.Vec p V :=
fun {p} H {U V} s =>
  ShellCost.Script.brecOn (motive := fun {U V} s => ShellCost.Vec p U → ShellCost.Vec p V) s
    (@ShellCost.Script.eval._f p H)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.Script.eval

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.beginning : {p : Plan} →
  {W B : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → Lane p) →
          Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
            (Q : ℕ) → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → Lane p → ShellCost.Script p W W :=
fun {p} {W B} [Fintype W] packet choose A Q j x =>
  (ShellCost.Script.gates (ShellCost.prepare A Q j)).seq (ShellCost.Script.select (ShellCost.atKey Q j x packet choose))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.beginning

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.forward : {p : Plan} →
  {W B R : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) →
            (Cryptix.CertiBlake2b.Digest64 → B → R) →
              Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                (Q Nv : ℕ) →
                  Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                    Lane p → Cryptix.CertiBlake2b.Digest64 → R → ShellCost.Script p W (W × ShellCost.Scratch p Nv) :=
fun {p} {W B R} [Fintype W] packet choose test answer A Q Nv j x d a =>
  (ShellCost.Script.gates (ShellCost.resume A Q j x d)).seq
    ((ShellCost.Script.add Nv x).seq
      ((ShellCost.Script.gates (ShellCost.verifier packet test Nv x d)).seq
        (ShellCost.Script.select (ShellCost.observed packet choose test answer Nv x d a))))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.forward

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.backward : {p : Plan} →
  {W B : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → ScalarProgram p Bool) →
          Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
            (Q Nv : ℕ) →
              Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                Lane p → Cryptix.CertiBlake2b.Digest64 → ShellCost.Script p (W × ShellCost.Scratch p Nv) W :=
fun {p} {W B} [Fintype W] packet test A Q Nv j x d =>
  (ShellCost.Script.gates (ShellCost.verifier packet test Nv x d).reverse).seq
    ((ShellCost.Script.drop Nv x).seq (ShellCost.Script.gates (ShellCost.resume A Q j x d).reverse))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.backward

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.readOnce : {p : Plan} →
  {W B R : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) →
            (Cryptix.CertiBlake2b.Digest64 → B → R) →
              Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                (Q : ℕ) →
                  ℕ →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      Lane p → Cryptix.CertiBlake2b.Digest64 → R → ShellCost.Script p W W :=
fun {p} {W B R} [Fintype W] packet choose test answer A Q Nv j x d a =>
  (ShellCost.forward packet choose test answer A Q Nv j x d a).seq (ShellCost.backward packet test A Q Nv j x d)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.readOnce

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.full : (Q : ℕ) → ℕ → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → ℕ :=
fun Q Nv j => ShellCost.prefixCalls Q j + 4 * (ShellCost.responseCalls Q j + Nv)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.full

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.terminal : (Q : ℕ) → ℕ → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → ℕ :=
fun Q Nv j => ShellCost.prefixCalls Q j + 3 * (ShellCost.responseCalls Q j + Nv)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.terminal

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.runBoth : {p : Plan} →
  {W B R : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) →
            (Cryptix.CertiBlake2b.Digest64 → B → R) →
              Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                (Q : ℕ) →
                  ℕ →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      Lane p →
                        Cryptix.CertiBlake2b.Digest64 →
                          Cryptix.CertiBlake2b.Digest64 → R → R → ShellCost.Script p W W :=
fun {p} {W B R} [Fintype W] packet choose test answer A Q Nv j x d e a b =>
  (ShellCost.beginning packet choose A Q j x).seq
    ((ShellCost.readOnce packet choose test answer A Q Nv j x d a).seq
      (ShellCost.readOnce packet choose test answer A Q Nv j x e b))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.runBoth

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.runLast : {p : Plan} →
  {W B R : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) →
            (Cryptix.CertiBlake2b.Digest64 → B → R) →
              Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                (Q Nv : ℕ) →
                  Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                    Lane p →
                      Cryptix.CertiBlake2b.Digest64 →
                        Cryptix.CertiBlake2b.Digest64 → R → R → ShellCost.Script p W (W × ShellCost.Scratch p Nv) :=
fun {p} {W B R} [Fintype W] packet choose test answer A Q Nv j x d e a b =>
  (ShellCost.beginning packet choose A Q j x).seq
    ((ShellCost.readOnce packet choose test answer A Q Nv j x d a).seq
      (ShellCost.forward packet choose test answer A Q Nv j x e b))
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.runLast

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.result : {p : Plan} →
  {W B : Type} →
    [inst : Fintype W] →
      {R : Lane p → Type} →
        (W → B) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → R x) →
                Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                  (Q : ℕ) →
                    ℕ →
                      Bool →
                        ShellTicket.Table p →
                          Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                            (x : Lane p) →
                              Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64 → R x → R x → ℝ :=
fun {p} {W B} [Fintype W] {R} packet choose test value A Q Nv restore H j x d e a b =>
  have answer := fun x_1 => value x;
  if restore = true then
    ‖ShellCost.Script.eval H (ShellCost.runBoth packet choose test answer A Q Nv j x d e a b)
          (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
      2
  else
    ‖ShellCost.Script.eval H (ShellCost.runLast packet choose test answer A Q Nv j x d e a b)
          (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
      2
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.result

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.success : {p : Plan} →
  {W B : Type} →
    [inst : Fintype W] →
      {R : Lane p → Type} →
        (W → B) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → R x) →
                Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                  ℕ → ℕ → [(x : Lane p) → Fintype (R x)] → Bool → ℝ :=
fun {p} {W B} [Fintype W] {R} packet choose test value A Q Nv [(x : Lane p) → Fintype (R x)] restore =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Cryptix.CertiFRI.Oracle.Program.avg fun j =>
      ∑ x,
        Cryptix.CertiAkita.Quantum.DistinctProbe.both fun d e =>
          if
              Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) d =
                Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) e then
            0
          else ∑ a, ∑ b, ShellCost.result packet choose test value A Q Nv restore H j x d e a b
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.success

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.rowCheck : {B : Type} →
  (p : Plan) →
    (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
      (Site p → ℕ) →
        (B → Lane p) → (B → ScalarProgram p Bool) → ((x : Lane p) → B → (rows x.1).Value) → B → ScalarProgram p Bool :=
fun {B} p rows limits choose extra value b =>
  let x := choose b;
  let s := rows x.1;
  Cryptix.CertiFRI.Oracle.OracleComp.bind (extra b) fun ok =>
    ShellTicket.readAll p (fun j => (address p) (ShellTicket.lane p x.1 ⋯ j)) fun ds =>
      ok && Cryptix.CertiAkita.Fp128.UnitShell.Bind.fits (limits x.1) (value x b) && decide (↑x.2 < s.m) &&
        Cryptix.CertiAkita.Fp128.UnitShell.Recover.check (atSite p x.1) s.h s.A s.images (Vector.ofFn ds) (value x b)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.rowCheck

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.materialize : (p : Plan) →
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
    (x : Lane p) →
      Cryptix.CertiBlake2b.Digest64 →
        Cryptix.CertiBlake2b.Digest64 →
          (rows x.1).Value → (rows x.1).Value → ScalarProgram p (Option (rows x.1).Value) :=
fun p rows x d e a b =>
  let s := rows x.1;
  ShellTicket.readAll p (fun j => (address p) (ShellTicket.lane p x.1 ⋯ j)) fun ds =>
    if live : ↑x.2 < s.m then
      have i := ⟨↑x.2, live⟩;
      Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract? (atSite p x.1) s.h s.A s.images i
        (Vector.ofFn (Function.update ds i d)) (Vector.ofFn (Function.update ds i e)) a b
    else none
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.materialize

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.scored : (p : Plan) →
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
    ((v : Site p) → ShellTicket.Supply (rows v)) →
      (x : Lane p) →
        Cryptix.CertiBlake2b.Digest64 →
          Cryptix.CertiBlake2b.Digest64 → (rows x.1).Value → (rows x.1).Value → ShellTicket.Table p → Prop :=
fun p rows src x d e a b H =>
  ∃ i,
    Fin.castLE ⋯ i = x.2 ∧
      Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (ShellCost.materialize p rows x d e a b) =
        some ((src x.1).xs.get i)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.scored

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.exactScore : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
        ((v : Site p) → ShellTicket.Supply (rows v)) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → (rows x.1).Value) →
                (W → B) → Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W → ℕ → ℕ → Bool → ℝ :=
fun {B W} [Fintype W] p rows src choose extra value packet A Q Nv restore =>
  have test := ShellCost.rowCheck p rows (ShellCost.heights p rows src) choose extra value;
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Cryptix.CertiFRI.Oracle.Program.avg fun j =>
      ∑ x,
        Cryptix.CertiAkita.Quantum.DistinctProbe.both fun d e =>
          if
              Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) d =
                Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) e then
            0
          else
            ∑ a,
              ∑ b,
                if ShellCost.scored p rows src x d e a b H then
                  ShellCost.result packet choose test value A Q Nv restore H j x d e a b
                else 0
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.exactScore

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.charge : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
        (Site p → ℕ) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → (rows x.1).Value) →
                (W → B) →
                  Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                    (Q : ℕ) →
                      ℕ →
                        Bool →
                          ShellTicket.Table p →
                            Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                              (x : Lane p) →
                                Cryptix.CertiBlake2b.Digest64 →
                                  Cryptix.CertiBlake2b.Digest64 → (rows x.1).Value → (rows x.1).Value → ℕ :=
fun {B W} [Fintype W] p rows limits choose extra value packet A Q Nv restore H j x d e a b =>
  have test := ShellCost.rowCheck p rows limits choose extra value;
  have answer := fun x_1 => value x;
  have cost :=
    if restore = true then (ShellCost.runBoth packet choose test answer A Q Nv j x d e a b).calls
    else (ShellCost.runLast packet choose test answer A Q Nv j x d e a b).calls;
  cost + (Cryptix.CertiAkita.OracleReplay.trace (ShellTicket.keys p H) (ShellCost.materialize p rows x d e a b)).length
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.charge

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.single : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      {R : Lane p → Type} →
        (W → B) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → R x) →
                Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                  (Q Nv : ℕ) →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      (x : Lane p) →
                        Cryptix.CertiBlake2b.Digest64 → R x → ShellCost.Script p W (W × ShellCost.Scratch p Nv) :=
fun {p} {B W} [Fintype W] {R} packet choose test value A Q Nv j x d a =>
  (ShellCost.beginning packet choose A Q j x).seq
    (ShellCost.forward packet choose test (fun x_1 => value x) A Q Nv j x d a)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.single

/--
info: @ShellCost.query_symm : ∀ {p : Plan} {W : Type} [inst : Fintype W] (H : ShellTicket.Table p),
  LinearIsometryEquiv.symm (ShellCost.query H) = ShellCost.query H
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.query_symm

/--
info: @ShellCost.Circuit.reverse_calls : ∀ {p : Plan} {W : Type} [inst : Fintype W] (c : ShellCost.Circuit p W),
  c.reverse.calls = c.calls
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Circuit.reverse_calls

/--
info: @ShellCost.Circuit.reverse_eval : ∀ {p : Plan} {W : Type} [inst : Fintype W] (H : ShellTicket.Table p)
  (c : ShellCost.Circuit p W),
  ShellCost.Circuit.eval H c.reverse = LinearIsometryEquiv.symm (ShellCost.Circuit.eval H c)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Circuit.reverse_eval

/--
info: @ShellCost.Circuit.steps_calls : ∀ {p : Plan} {W : Type} [inst : Fintype W] (gate : ℕ → ShellCost.Iso p W)
  (change : ShellCost.Change p) (i r : ℕ), (ShellCost.Circuit.steps gate change i r).calls = r
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Circuit.steps_calls

/--
info: @ShellCost.extend_norm : ∀ {p : Plan} {W : Type} [inst : Fintype W] (ψ : ShellCost.Vec p W),
  ‖ShellCost.extend ψ‖ ^ 2 = ‖ψ‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.extend_norm

/--
info: @ShellCost.physical_calls : ∀ {p : Plan} {W : Type} [inst : Fintype W] (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  (ShellCost.physical x d).calls = 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.physical_calls

/--
info: @ShellCost.physical_eval : ∀ {p : Plan} {W : Type} [inst : Fintype W] (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  (H : ShellTicket.Table p) (ψ : ShellCost.Vec p W),
  (ShellCost.Circuit.eval H (ShellCost.physical x d)) (ShellCost.extend ψ) =
    ShellCost.extend ((ShellCost.query (Function.update H x d)) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.physical_eval

/--
info: @ShellCost.Circuit.lower_direct : ∀ {p : Plan} {W : Type} [inst : Fintype W] (c : ShellCost.Circuit p W), c.lower.direct
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Circuit.lower_direct

/--
info: @ShellCost.Circuit.lower_calls : ∀ {p : Plan} {W : Type} [inst : Fintype W] (c : ShellCost.Circuit p W),
  c.lower.calls = c.calls
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Circuit.lower_calls

/--
info: @ShellCost.Circuit.lower_eval : ∀ {p : Plan} {W : Type} [inst : Fintype W] (H : ShellTicket.Table p)
  (c : ShellCost.Circuit p W) (ψ : ShellCost.Vec p W),
  (ShellCost.Circuit.eval H c.lower) (ShellCost.extend ψ) = ShellCost.extend ((ShellCost.Circuit.eval H c) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Circuit.lower_eval

/--
info: @ShellCost.Script.realizes : ∀ {p : Plan} {W V : Type} (script : ShellCost.Script p W V),
  ShellCost.Realizes p script script.calls
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.Script.realizes

/--
info: ShellCost.split_calls : ∀ (Q : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q),
  ShellCost.prefixCalls Q j + ShellCost.responseCalls Q j = Q
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.split_calls

/--
info: @ShellCost.prepare_cost : ∀ {p : Plan} {W : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q), (ShellCost.prepare A Q j).calls = ShellCost.prefixCalls Q j
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.prepare_cost

/--
info: @ShellCost.resume_cost : ∀ {p : Plan} {W : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  (ShellCost.resume A Q j x d).calls = ShellCost.responseCalls Q j
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.resume_cost

/--
info: @ShellCost.trial_cost : ∀ {p : Plan} {W : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  (ShellCost.prepare A Q j).calls + (ShellCost.resume A Q j x d).calls = Cryptix.CertiAkita.Qrom.Reprogram.calls Q j
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.trial_cost

/--
info: @ShellCost.steps_eval : ∀ {p : Plan} {W : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (H : ShellTicket.Table p)
  (change : ShellCost.Change p) (i r : ℕ) (ψ : Cryptix.CertiFRI.Qrom.QState (ShellTicket.Register p W)),
  (ShellCost.Circuit.eval H (ShellCost.Circuit.steps (ShellCost.gate A) change i r))
      (Cryptix.CertiAkita.Qrom.Reprogram.euclidean ψ) =
    Cryptix.CertiAkita.Qrom.Reprogram.euclidean
      (Cryptix.CertiAkita.Qrom.Reprogram.finish A Cryptix.CertiAkita.Qrom.xor (ShellCost.oracle H change) i r ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.steps_eval

/--
info: @ShellCost.measured_eq : ∀ {p : Plan} {W B : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (H : ShellTicket.Table p) (packet : W → B)
  (choose : B → Lane p),
  ShellCost.measured A Q j x H packet choose =
    Cryptix.CertiAkita.Qrom.Reprogram.state A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet) H j x
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.measured_eq

/--
info: @ShellCost.continuation_eq : ∀ {p : Plan} {W B : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  (H : ShellTicket.Table p) (packet : W → B),
  ShellCost.Circuit.eval H (ShellCost.resume A Q j x d) = (ShellTicket.continuation p packet A Q H j x).act d
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.continuation_eq

/--
info: @ShellCost.post_eq : ∀ {p : Plan} {W B : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  (H : ShellTicket.Table p) (packet : W → B) (choose : B → Lane p),
  (ShellCost.Circuit.eval H (ShellCost.resume A Q j x d)) (ShellCost.measured A Q j x H packet choose) =
    Cryptix.CertiAkita.Qrom.Reprogram.euclidean
      (Cryptix.CertiAkita.Qrom.Reprogram.post A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet) H j x d)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.post_eq

/--
info: @ShellCost.routed_cost : ∀ {p : Plan} {W B : Type} (packet : W → B) (test : B → ScalarProgram p Bool) {Nv : ℕ},
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (t : ShellTicket.Register p W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.routed packet test t) Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.routed_cost

/--
info: @ShellCost.routed_run : ∀ {p : Plan} {W B : Type} (packet : W → B) (test : B → ScalarProgram p Bool)
  (H : ShellTicket.Table p) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (t : ShellTicket.Register p W),
  Cryptix.CertiFRI.Oracle.OracleComp.run (Function.update H x d) (ShellCost.routed packet test t) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.refresh p H x d) (test (packet t.2.2))
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.routed_run

/--
info: @ShellCost.recorded_run : ∀ {p : Plan} {W B : Type} (packet : W → B) (test : B → ScalarProgram p Bool) (Nv : ℕ)
  (x : Lane p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (G : ShellTicket.Table p) (t : ShellTicket.Register p W),
      have s := (ShellCost.permutation packet test Nv x G) (ShellCost.blank Nv x t);
      Cryptix.CertiFRI.Oracle.OracleComp.run (ShellCost.recorded Nv s) (ShellCost.routed packet test t) =
        Cryptix.CertiFRI.Oracle.OracleComp.run G (ShellCost.routed packet test t)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.recorded_run

/--
info: @ShellCost.verifier_calls : ∀ {p : Plan} {W B : Type} (packet : W → B) (test : B → ScalarProgram p Bool) (Nv : ℕ)
  (x : Lane p) [inst : Fintype W] (d : Cryptix.CertiBlake2b.Digest64),
  (ShellCost.verifier packet test Nv x d).calls = Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.verifier_calls

/--
info: @ShellCost.verifier_eval : ∀ {p : Plan} {W B : Type} (packet : W → B) (test : B → ScalarProgram p Bool) (Nv : ℕ)
  (x : Lane p) [inst : Fintype W] (d : Cryptix.CertiBlake2b.Digest64) (H : ShellTicket.Table p)
  (ψ : Cryptix.CertiFRI.Qrom.QState (ShellCost.Extended p W Nv)),
  (ShellCost.Circuit.eval H (ShellCost.verifier packet test Nv x d)) (Cryptix.CertiAkita.Qrom.Reprogram.euclidean ψ) =
    Cryptix.CertiAkita.Qrom.Reprogram.euclidean
      (Cryptix.CertiFRI.Qrom.permUnitary (ShellCost.permutation packet test Nv x (Function.update H x d)) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.verifier_eval

/--
info: @ShellCost.observed_iff : ∀ {p : Plan} {W B R : Type} (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R) (Nv : ℕ) (x : Lane p)
  (d : Cryptix.CertiBlake2b.Digest64) (a : R) (H : ShellTicket.Table p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (t : ShellTicket.Register p W),
      ShellCost.observed packet choose test answer Nv x d a
          ((ShellCost.permutation packet test Nv x (Function.update H x d)) (ShellCost.blank Nv x t)) ↔
        ShellCost.selectedReply packet choose test answer x d a H t
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.observed_iff

/--
info: @ShellCost.checked_state : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R) (Nv : ℕ) (x : Lane p)
  (d : Cryptix.CertiBlake2b.Digest64) (a : R) (H : ShellTicket.Table p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (ψ : ShellCost.Vec p W),
      ShellCost.verifyAndKeep packet choose test answer Nv x d a H ψ =
        (ShellCost.Circuit.eval H (ShellCost.verifier packet test Nv x d))
          (ShellCost.attach Nv x (ShellCost.keep (ShellCost.selectedReply packet choose test answer x d a H) ψ))
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.checked_state

/--
info: @ShellCost.restored : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R) (Nv : ℕ) (x : Lane p)
  (d : Cryptix.CertiBlake2b.Digest64) (a : R) (H : ShellTicket.Table p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (ψ : ShellCost.Vec p W),
      (ShellCost.Circuit.eval H (ShellCost.verifier packet test Nv x d).reverse)
          (ShellCost.verifyAndKeep packet choose test answer Nv x d a H ψ) =
        ShellCost.attach Nv x (ShellCost.keep (ShellCost.selectedReply packet choose test answer x d a H) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.restored

/--
info: @ShellCost.verification_mass : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R) (Nv : ℕ) (x : Lane p)
  (d : Cryptix.CertiBlake2b.Digest64) (a : R) (H : ShellTicket.Table p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (ψ : ShellCost.Vec p W),
      ‖ShellCost.verifyAndKeep packet choose test answer Nv x d a H ψ‖ ^ 2 =
        ‖ShellCost.keep (ShellCost.selectedReply packet choose test answer x d a H) ψ‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.verification_mass

/--
info: @ShellCost.forward_calls : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a : R),
  (ShellCost.forward packet choose test answer A Q Nv j x d a).calls = ShellCost.responseCalls Q j + Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.forward_calls

/--
info: @ShellCost.backward_calls : ∀ {p : Plan} {W B : Type} [inst : Fintype W] (packet : W → B)
  (test : B → ScalarProgram p Bool) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q Nv : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  (ShellCost.backward packet test A Q Nv j x d).calls = ShellCost.responseCalls Q j + Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.backward_calls

/--
info: @ShellCost.readOnce_eval : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a : R)
  (H : ShellTicket.Table p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (ψ : ShellCost.Vec p W),
      ShellCost.Script.eval H (ShellCost.readOnce packet choose test answer A Q Nv j x d a) ψ =
        Cryptix.CertiAkita.Quantum.DistinctProbe.select (ShellTicket.continuation p packet A Q H j x)
          (ShellTicket.pass p choose (ShellCost.predicate test) H x) answer d a ψ
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.readOnce_eval

/--
info: @ShellCost.forward_sq : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a : R)
  (H : ShellTicket.Table p),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (ψ : ShellCost.Vec p W),
      ‖ShellCost.Script.eval H (ShellCost.forward packet choose test answer A Q Nv j x d a) ψ‖ ^ 2 =
        ‖Cryptix.CertiAkita.Quantum.DistinctProbe.select (ShellTicket.continuation p packet A Q H j x)
              (ShellTicket.pass p choose (ShellCost.predicate test) H x) answer d a ψ‖ ^
          2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.forward_sq

/--
info: ShellCost.full_eq : ∀ (Q Nv : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q),
  ShellCost.full Q Nv j + 3 * ShellCost.prefixCalls Q j = 4 * (Q + Nv)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.full_eq

/--
info: ShellCost.terminal_eq : ∀ (Q Nv : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q),
  ShellCost.terminal Q Nv j + 2 * ShellCost.prefixCalls Q j = 3 * (Q + Nv)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.terminal_eq

/--
info: ShellCost.full_le : ∀ (Q Nv : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q), ShellCost.full Q Nv j ≤ 4 * (Q + Nv)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.full_le

/--
info: ShellCost.terminal_le : ∀ (Q Nv : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q),
  ShellCost.terminal Q Nv j ≤ 3 * (Q + Nv)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.terminal_le

/--
info: ShellCost.final_slot : ∀ (Q Nv : ℕ), ShellCost.full Q Nv none = Q + 4 * Nv ∧ ShellCost.terminal Q Nv none = Q + 3 * Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.final_slot

/--
info: @ShellCost.runBoth_calls : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : R),
  (ShellCost.runBoth packet choose test answer A Q Nv j x d e a b).calls = ShellCost.full Q Nv j
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.runBoth_calls

/--
info: @ShellCost.runLast_calls : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : R),
  (ShellCost.runLast packet choose test answer A Q Nv j x d e a b).calls = ShellCost.terminal Q Nv j
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.runLast_calls

/--
info: @ShellCost.runBoth_eval : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : R)
  (H : ShellTicket.Table p),
  (∀ (t : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test t) Nv) →
    ShellCost.Script.eval H (ShellCost.runBoth packet choose test answer A Q Nv j x d e a b)
        (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init) =
      Cryptix.CertiAkita.Quantum.DistinctProbe.pair (ShellTicket.continuation p packet A Q H j x)
        (ShellTicket.pass p choose (ShellCost.predicate test) H x) answer d e
        (Cryptix.CertiAkita.Qrom.Reprogram.state A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet) H j x) a b
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.runBoth_eval

/--
info: @ShellCost.runLast_sq : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : R)
  (H : ShellTicket.Table p),
  (∀ (t : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test t) Nv) →
    ‖ShellCost.Script.eval H (ShellCost.runLast packet choose test answer A Q Nv j x d e a b)
            (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
        2 =
      ‖ShellCost.Script.eval H (ShellCost.runBoth packet choose test answer A Q Nv j x d e a b)
            (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
        2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.runLast_sq

/--
info: @ShellCost.weighted_pair : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : R)
  (H : ShellTicket.Table p),
  (∀ (t : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test t) Nv) →
    ‖ShellCost.Script.eval H (ShellCost.runBoth packet choose test answer A Q Nv j x d e a b)
            (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
        2 =
      ShellTicket.weight p packet choose A Q H j x *
        ‖Cryptix.CertiAkita.Quantum.DistinctProbe.pair (ShellTicket.continuation p packet A Q H j x)
              (ShellTicket.pass p choose (ShellCost.predicate test) H x) answer d e
              (ShellTicket.start p packet choose A Q H j x) a b‖ ^
          2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.weighted_pair

/--
info: @ShellCost.terminal_pair : ∀ {p : Plan} {W B R : Type} [inst : Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Cryptix.CertiBlake2b.Digest64 → B → R)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : R)
  (H : ShellTicket.Table p),
  (∀ (t : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test t) Nv) →
    ‖ShellCost.Script.eval H (ShellCost.runLast packet choose test answer A Q Nv j x d e a b)
            (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
        2 =
      ShellTicket.weight p packet choose A Q H j x *
        ‖Cryptix.CertiAkita.Quantum.DistinctProbe.pair (ShellTicket.continuation p packet A Q H j x)
              (ShellTicket.pass p choose (ShellCost.predicate test) H x) answer d e
              (ShellTicket.start p packet choose A Q H j x) a b‖ ^
          2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.terminal_pair

/--
info: @ShellCost.result_eq : ∀ {p : Plan} {W B : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (restore : Bool) (H : ShellTicket.Table p) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p)
      (d e : Cryptix.CertiBlake2b.Digest64) (a b : R x),
      ShellCost.result packet choose test value A Q Nv restore H j x d e a b =
        ShellTicket.weight p packet choose A Q H j x *
          ‖Cryptix.CertiAkita.Quantum.DistinctProbe.pair (ShellTicket.continuation p packet A Q H j x)
                (ShellTicket.pass p choose (ShellCost.predicate test) H x) (fun x_1 => value x) d e
                (ShellTicket.start p packet choose A Q H j x) a b‖ ^
            2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.result_eq

/--
info: @ShellCost.success_eq : ∀ {p : Plan} {W B : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  [inst_1 : (x : Lane p) → Fintype (R x)],
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ (restore : Bool),
      ShellCost.success packet choose test value A Q Nv restore =
        ShellTicket.mean p packet choose A Q (ShellTicket.answers p choose (ShellCost.predicate test) value)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.success_eq

/--
info: @ShellCost.same_probability : ∀ {p : Plan} {W B : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  [inst_1 : (x : Lane p) → Fintype (R x)],
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ShellCost.success packet choose test value A Q Nv true = ShellCost.success packet choose test value A Q Nv false
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.same_probability

/--
info: @ShellCost.rowCheck_eq : ∀ {B : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (src : (v : Site p) → ShellTicket.Supply (rows v)) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : (x : Lane p) → B → (rows x.1).Value),
  ShellCost.predicate (ShellCost.rowCheck p rows (ShellCost.heights p rows src) choose extra value) =
    ShellTicket.bounded p rows src choose (ShellCost.predicate extra) value
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.rowCheck_eq

/--
info: @ShellCost.rowCheck_calls : ∀ {B : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : (x : Lane p) → B → (rows x.1).Value) (b : B) (G : ShellTicket.Oracle p),
  (Cryptix.CertiAkita.OracleReplay.trace G (ShellCost.rowCheck p rows limits choose extra value b)).length =
    (Cryptix.CertiAkita.OracleReplay.trace G (extra b)).length + (rows (choose b).1).m
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.rowCheck_calls

/--
info: @ShellCost.rowCheck_budget : ∀ {B : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : (x : Lane p) → B → (rows x.1).Value) {N M : ℕ},
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (extra b) N) →
    (∀ (v : Site p), (rows v).m ≤ M) →
      ∀ (b : B),
        Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.rowCheck p rows limits choose extra value b) (N + M)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.rowCheck_budget

/--
info: ShellCost.materialize_budget : ∀ (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (x : Lane p)
  (d e : Cryptix.CertiBlake2b.Digest64) (a b : (rows x.1).Value),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.materialize p rows x d e a b) (rows x.1).m
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.materialize_budget

/--
info: ShellCost.materialize_calls : ∀ (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (x : Lane p)
  (d e : Cryptix.CertiBlake2b.Digest64) (a b : (rows x.1).Value) (G : ShellTicket.Oracle p),
  (Cryptix.CertiAkita.OracleReplay.trace G (ShellCost.materialize p rows x d e a b)).length = (rows x.1).m
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.materialize_calls

/--
info: ShellCost.materialize_run : ∀ (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (x : Lane p)
  (d e : Cryptix.CertiBlake2b.Digest64) (a b : (rows x.1).Value) (H : ShellTicket.Table p) (i : Fin (rows x.1).m),
  Fin.castLE ⋯ i = x.2 →
    Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (ShellCost.materialize p rows x d e a b) =
      Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract? (atSite p x.1) (rows x.1).h (rows x.1).A (rows x.1).images i
        (ShellTicket.window p (ShellTicket.refresh p H x d) x.1 ⋯)
        (ShellTicket.window p (ShellTicket.refresh p H x e) x.1 ⋯) a b
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.materialize_run

/--
info: ShellCost.scored_iff : ∀ (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (src : (v : Site p) → ShellTicket.Supply (rows v)) (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64)
  (a b : (rows x.1).Value) (H : ShellTicket.Table p),
  ShellCost.scored p rows src x d e a b H ↔ ShellTicket.correct p rows src H x d e a b
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.scored_iff

/--
info: @ShellCost.exact_mass : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (src : (v : Site p) → ShellTicket.Supply (rows v))
  (choose : B → Lane p) (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value)
  (packet : W → B) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {N M : ℕ},
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (extra b) N) →
    (∀ (v : Site p), (rows v).m ≤ M) →
      ∀ (restore : Bool),
        ShellCost.exactScore p rows src choose extra value packet A Q (N + M) restore =
          ShellTicket.mean p packet choose A Q
            (ShellTicket.exactBlock p rows src choose (ShellCost.predicate extra) value)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.exact_mass

/--
info: @ShellCost.fs_to_exact : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (src : (v : Site p) → ShellTicket.Supply (rows v))
  (choose : B → Lane p) (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value)
  (packet : W → B) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {N M : ℕ},
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (extra b) N) →
    (∀ (v : Site p), (rows v).m ≤ M) →
      ∀ (restore : Bool),
        have V := ShellCost.predicate (ShellCost.rowCheck p rows (ShellCost.heights p rows src) choose extra value);
        have accepted :=
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet V);
        have matrixTerm :=
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (ShellTicket.matrix p rows src choose value packet);
        max 0 (accepted - matrixTerm - ShellTicket.factor Q * ShellTicket.rate) ^ 3 ≤
          ShellTicket.factor Q ^ 3 * ShellCost.exactScore p rows src choose extra value packet A Q (N + M) restore
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.fs_to_exact

/--
info: @ShellCost.charge_eq : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (choose : B → Lane p)
  (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ) (restore : Bool)
  (H : ShellTicket.Table p) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p)
  (d e : Cryptix.CertiBlake2b.Digest64) (a b : (rows x.1).Value),
  ShellCost.charge p rows limits choose extra value packet A Q Nv restore H j x d e a b =
    (if restore = true then ShellCost.full Q Nv j else ShellCost.terminal Q Nv j) + (rows x.1).m
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.charge_eq

/--
info: @ShellCost.charge_le : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (choose : B → Lane p)
  (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {M : ℕ},
  (∀ (v : Site p), (rows v).m ≤ M) →
    ∀ (restore : Bool) (H : ShellTicket.Table p) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p)
      (d e : Cryptix.CertiBlake2b.Digest64) (a b : (rows x.1).Value) (n : ℕ),
      ShellCost.charge p rows limits choose extra value packet A Q (n + M) restore H j x d e a b ≤
        (if restore = true then 4 else 3) * (Q + (n + M)) + M
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.charge_le

/--
info: @ShellCost.single_calls : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a : R x),
  (ShellCost.single packet choose test value A Q Nv j x d a).calls = Q + Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.single_calls

/--
info: @ShellCost.single_realizes : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a : R x),
  ShellCost.Realizes p (ShellCost.single packet choose test value A Q Nv j x d a) (Q + Nv)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.single_realizes

/--
info: @ShellCost.single_mass : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a : R x)
  (H : ShellTicket.Table p),
  (∀ (t : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test t) Nv) →
    ‖ShellCost.Script.eval H (ShellCost.single packet choose test value A Q Nv j x d a)
            (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
        2 =
      ShellTicket.weight p packet choose A Q H j x *
        ‖Cryptix.CertiAkita.Quantum.DistinctProbe.select (ShellTicket.continuation p packet A Q H j x)
              (ShellTicket.pass p choose (ShellCost.predicate test) H x) (fun x_1 => value x) d a
              (ShellTicket.start p packet choose A Q H j x)‖ ^
          2
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.single_mass

/--
info: @ShellCost.independent_calls : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j k : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a b : R x),
  (ShellCost.single packet choose test value A Q Nv j x d a).calls +
      (ShellCost.single packet choose test value A Q Nv k x d b).calls =
    2 * (Q + Nv)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.independent_calls

/--
info: @ShellCost.independent_mass : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (j k : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64) (a b : R x)
  (H : ShellTicket.Table p),
  (∀ (t : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test t) Nv) →
    ‖ShellCost.Script.eval H (ShellCost.single packet choose test value A Q Nv j x d a)
              (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
          2 *
        ‖ShellCost.Script.eval H (ShellCost.single packet choose test value A Q Nv k x d b)
              (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
          2 =
      ShellTicket.weight p packet choose A Q H j x * ShellTicket.weight p packet choose A Q H k x *
        (‖Cryptix.CertiAkita.Quantum.DistinctProbe.select (ShellTicket.continuation p packet A Q H j x)
                (ShellTicket.pass p choose (ShellCost.predicate test) H x) (fun x_1 => value x) d a
                (ShellTicket.start p packet choose A Q H j x)‖ ^
            2 *
          ‖Cryptix.CertiAkita.Quantum.DistinctProbe.select (ShellTicket.continuation p packet A Q H k x)
                (ShellTicket.pass p choose (ShellCost.predicate test) H x) (fun x_1 => value x) d b
                (ShellTicket.start p packet choose A Q H k x)‖ ^
            2)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.independent_mass

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.query_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.query_symm

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Circuit.reverse_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Circuit.reverse_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Circuit.reverse_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Circuit.reverse_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Circuit.steps_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Circuit.steps_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.extend_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.extend_norm

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.physical_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.physical_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.physical_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.physical_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Circuit.lower_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Circuit.lower_direct

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Circuit.lower_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Circuit.lower_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Circuit.lower_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Circuit.lower_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.Script.realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.Script.realizes

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.split_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.split_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.prepare_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.prepare_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.resume_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.resume_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.trial_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.trial_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.steps_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.steps_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.measured_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.measured_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.continuation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.continuation_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.post_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.post_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.routed_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.routed_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.routed_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.routed_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.recorded_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.recorded_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.verifier_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.verifier_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.verifier_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.observed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.observed_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.checked_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.checked_state

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.restored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.restored

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.verification_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.verification_mass

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.forward_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.forward_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.backward_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.backward_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.readOnce_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.readOnce_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.forward_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.forward_sq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.full_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.full_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.terminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.terminal_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.full_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.full_le

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.terminal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.terminal_le

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.final_slot' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.final_slot

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.runBoth_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.runBoth_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.runLast_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.runLast_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.runBoth_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.runBoth_eval

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.runLast_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.runLast_sq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.weighted_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.weighted_pair

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.terminal_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.terminal_pair

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.result_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.result_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.success_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.success_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.same_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.same_probability

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.rowCheck_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.rowCheck_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.rowCheck_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.rowCheck_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.rowCheck_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.rowCheck_budget

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.materialize_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.materialize_budget

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.materialize_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.materialize_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.materialize_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.materialize_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.scored_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.scored_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.exact_mass

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.fs_to_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.fs_to_exact

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.charge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.charge_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.charge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.charge_le

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.single_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.single_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.single_realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.single_realizes

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.single_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.single_mass

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.independent_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.independent_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.independent_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.independent_mass
