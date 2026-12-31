import CryptixProofs.CertiAkita.ShellExtraction
import CryptixProofs.CertiAkita.ShellBindHeight

/-!
# Public reference blocks at a shell site

A supplied reference is a family of digit blocks authenticated by the
same matrix and fixed before the oracle. This section has no premise
about the adversary's response. A disagreement is charged to one
explicit script on the original measured packet. It reads the chosen
site's lanes and checks a bounded integer witness on all matrix rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open scoped Classical

structure Supply {u : Profile} (s : Rows u) where
  radius : ℕ
  room : 2*radius < q
  xs : Vector s.Value s.m
  small : ∀ i, Bind.Digits radius (xs.get i)
  pin : Recover.publicImages s.A xs = s.images

def Supply.limit {u : Profile} {s : Rows u} (z : Supply s) :=
  Bind.foldHeight u s.m z.radius

variable {B W α : Type} (p : Plan)

def readAll : {m : ℕ} → (Fin m → Key p) → ((Fin m → Digest64) → α) → ScalarProgram p α
  | 0, _, finish => .pure (finish Fin.elim0)
  | _+1, label, finish =>
    .queryBind (label 0) fun d => readAll (fun i => label i.succ)
      (fun tail => finish (Fin.cases d tail))

theorem readAll_run (G : Oracle p) {m : ℕ} (label : Fin m → Key p)
    (finish : (Fin m → Digest64) → α) :
    (readAll p label finish).run G = finish (fun i => G (label i)) := by
  induction m with
  | zero =>
    rw [readAll,OracleComp.run_pure]
    exact congrArg finish (funext fun i => Fin.elim0 i)
  | succ m ih =>
    rw [readAll,OracleComp.run_queryBind,ih]
    apply congrArg finish
    funext i
    cases i using Fin.cases <;> rfl

theorem readAll_cost {m : ℕ} (label : Fin m → Key p)
    (finish : (Fin m → Digest64) → α) : (readAll p label finish).QueryBound m := by
  induction m with
  | zero => rw [readAll]; exact OracleComp.queryBound_pure ..
  | succ m ih =>
    rw [readAll,OracleComp.queryBound_queryBind_succ]
    exact fun _ => ih _ _

variable (rows : ∀ v, Rows (atSite p v)) (src : ∀ v, Supply (rows v))
  (choose : B → Lane p) (P : B → Oracle p → Prop)
  (value : ∀ x : Lane p, B → (rows x.1).Value)

def reference (x : Lane p) (G : Oracle p) :=
  let s := rows x.1
  Recover.fold (atSite p x.1) s.h (window p G x.1 s.fit) (src x.1).xs

def cap (b : B) (G : Oracle p) :=
  P b G ∧ Bind.fits (src (choose b).1).limit (value (choose b) b) = true

def bounded := checked p rows choose (cap p rows src choose P value) value

def witness (b : B) : ScalarProgram p Bool :=
  let x := choose b
  let s := rows x.1
  let z := src x.1
  readAll p (fun j => address p (lane p x.1 s.fit j)) fun ds =>
    Bind.validate s.A (2*z.limit)
      (Bind.difference (value x b) (Recover.fold (atSite p x.1) s.h (Vector.ofFn ds) z.xs))

attribute [local irreducible] Bind.validate Bind.difference Recover.fold Recover.check

theorem witness_run (b : B) (G : Oracle p) :
    let x := choose b
    (witness p rows src choose value b).run G =
      Bind.validate (rows x.1).A (2*(src x.1).limit)
        (Bind.difference (value x b) (reference p rows src x G)) := by
  dsimp only [witness]
  rw [readAll_run]
  rfl

theorem witness_cost (b : B) :
    (witness p rows src choose value b).QueryBound (rows (choose b).1).m := readAll_cost ..

theorem honest_check (x : Lane p) (G : Oracle p) :
    let s := rows x.1
    Bind.boundedCheck (atSite p x.1) s.h (src x.1).limit s.A s.images
      (window p G x.1 s.fit) (reference p rows src x G) = true := by
  have h := Bind.honest_bounded (rows x.1).positive (src x.1).room (src x.1).small
    (rows x.1).A (window p G x.1 (rows x.1).fit)
  rw [(src x.1).pin] at h
  exact h

theorem mismatch (b : B) (G : Oracle p)
    (h : differs p choose (bounded p rows src choose P value) value (reference p rows src) b G) :
    (witness p rows src choose value b).run G = true := by
  obtain ⟨⟨⟨_,size⟩,_,row⟩,ne⟩ := h
  rw [witness_run]
  exact Bind.nonunique (by rw [Bind.boundedCheck,Bool.and_eq_true]; exact ⟨size,row⟩)
    (honest_check p rows src (choose b) G) ne

variable [Fintype W] (packet : W → B) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

def matrix (w : W) (H : Table p) :=
  (witness p rows src choose value (packet w)).run (keys p H) = true

theorem mismatch_bound :
    let V := bounded p rows src choose P value
    Qrom.probability A Qrom.xor Q
      (event p packet (differs p choose V value (reference p rows src))) ≤
      Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet) := by
  unfold Qrom.probability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun H _ => ?_
  exact Cryptix.CertiFRI.Qrom.measProb_mono
    (fun a h => mismatch p rows src choose P value (packet a.2.2) _ h) _

end Cryptix.CertiAkita.Shallow.ShellTicket
