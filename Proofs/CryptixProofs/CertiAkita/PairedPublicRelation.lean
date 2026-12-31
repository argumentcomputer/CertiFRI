import CryptixProofs.CertiAkita.PairedPublicBound
import Cryptix.CertiAkita.PairedPublicPolicy

/-!
# The public statement and its authorization in the paired experiment

The checked relation includes the 14 gates at each row and the LogUp
equation with the declared public entries. The authorization rule and
the grid resolver are chosen independently of the quantum oracle.
The frame may be chosen adaptively. This relation alone does not say
that rows encode an Ix execution.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Fp128 OuterGkr
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable (permit : Statement → Bool) (s : Setup) (context : Digest64 → Context)
  (table : Resolver)

def real (bs : ByteArray) : Sequence.Comp Domain Bool :=
  match parse? bs with
  | none => .pure false
  | some (st,_) => if permit st then program s context bs else .pure false

theorem real_cost (bs : ByteArray) : (real permit s context bs).QueryBound 100 := by
  unfold real
  split
  · exact Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure ..
  · split
    · exact program_cost ..
    · exact Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure ..

theorem real_iff (bs : ByteArray) (H : Hash) :
    (real permit s context bs).run H = true ↔
      (program s context bs).run H = true ∧ ∃ st b, parse? bs = some (st,b) ∧ permit st = true := by
  unfold real
  cases parse? bs with
  | none => simp [Cryptix.CertiFRI.Oracle.OracleComp.run_pure]
  | some p =>
    obtain ⟨st,b⟩ := p
    cases ok : permit st <;> simp [ok,Cryptix.CertiFRI.Oracle.OracleComp.run_pure]

theorem real_concrete (bs : ByteArray) :
    (real permit s context bs).run Family.concrete = verifyAuthorized permit s context bs := by
  rw [Bool.eq_iff_iff,real_iff,executable,verifyAuthorized_iff]

def Assigned := ∀ st, permit st = true → matchesTable s table st

def Relation (st : Statement) (g : Grid) : Prop :=
  let cfg := context st.claim
  let t := asTrace g
  st.cm = commit s g ∧ GatesOK 9 t ∧
    ∃ den, OuterLogUp.verify cfg.alpha cfg.beta 14 (groups 9 t) cfg.publicEntries den = true

attribute [local irreducible] OuterLogUp.verify groups Fp128.commit asTrace GatesOK

private theorem logup {cfg : Context} {cm : Commitment} {t : Trace} {b : ByteArray}
    (valid : Valid 9 cfg cm t b) :
    GatesOK 9 t ∧ ∃ den, OuterLogUp.verify cfg.alpha cfg.beta 14 (groups 9 t) cfg.publicEntries den = true := by
  obtain ⟨gates,_,_,den,_,boundary⟩ := valid
  simp only [bindTrace] at boundary
  exact ⟨gates,den,boundary⟩

theorem consistent_relation {st : Statement} {g : Grid} {b : ByteArray}
    {H : Oracle 9} {G : Coins} (eq : st.cm = commit s g)
    (ok : Consistent s (context st.claim) g b H G) : Relation s context st g := by
  obtain ⟨_,_,_,data⟩ := ok
  exact ⟨eq,logup data.2.2.2.2.2.2.2.1⟩

theorem recovered_relation {bs : ByteArray} {H : Hash}
    (h : Recovered s context table bs H) : Relation s context (label bs) (table (label bs)) := by
  obtain ⟨st,b,read,eq,ok⟩ := h
  rw [label,read]
  exact consistent_relation s context (st := st) eq ok

variable {W : Type} (frame : W → ByteArray)

def unsound (w : W) (H : Hash) :=
  (real permit s context (frame w)).run H = true ∧
    ¬∃ g, Relation s context (label (frame w)) g

def inaccurate (w : W) (H : Hash) :=
  (real permit s context (frame w)).run H = true ∧
    ¬Recovered s context table (frame w) H

theorem inconsistent (w : W) (H : Hash) (bad : unsound permit s context frame w H) :
    inaccurate permit s context table frame w H :=
  ⟨bad.1,fun ok => bad.2 ⟨_,recovered_relation s context table ok⟩⟩

theorem authorized (assigned : Assigned permit s table)
    (w : W) (H : Hash) (h : inaccurate permit s context table frame w H) :
    within s context table frame w H := by
  obtain ⟨pass,st,b,read,yes⟩ := (real_iff ..).mp h.1
  refine ⟨⟨pass,h.2⟩,?_⟩
  rw [label,read]
  exact assigned st yes

variable [Fintype W] (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

theorem relation_bound (assigned : Assigned permit s table) :
    Qrom.probability A Qrom.xor Q (unsound permit s context frame) ≤
      Qrom.probability A Qrom.xor Q (found s context table frame) +
        21/256 * Pinned.target Q :=
  (mono A Qrom.xor Q (fun w H h => authorized permit s context table frame assigned w H
    (inconsistent permit s context table frame w H h))).trans
    (authenticated s context table frame A Q)

end Cryptix.CertiAkita.OuterAir.Paired.Public
