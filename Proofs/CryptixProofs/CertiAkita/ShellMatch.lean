import CryptixProofs.CertiAkita.ShellRepeat
import CryptixProofs.CertiAkita.ShellCostExact

/-!
# From repeated measurements to executable signed witnesses

No reference opening is supplied. Measure the same slot in two fresh
runs, keep equal addresses, and give both continuations the same new
digest. If the retained outputs differ, the checked integer difference
is an actual witness under the selected matrix. The charge uses both
Born weights and retains the low-probability address term.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram (Slot)
open ShellTicket Fp128 Fp128.UnitShell
open Quantum.DistinctProbe (pair_witness select_witness)
open scoped Classical

variable {B W : Type} [Fintype W] (p : Plan) (rows : ∀ v, Rows (atSite p v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : ∀ x : Lane p, B → (rows x.1).Value)
  (packet : W → B) (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ)

def restricted := checked p rows choose (fun b G => predicate extra b G ∧
  Bind.fits (limits (choose b).1) (value (choose b) b) = true) value

theorem restricted_eq :
    predicate (rowCheck p rows limits choose extra value) =
      restricted p rows limits choose extra value := by
  funext b G
  apply propext
  simp only [predicate,rowCheck,Cryptix.CertiFRI.Oracle.OracleComp.run_bind,readAll_run,
    Bool.and_eq_true,decide_eq_true_eq,restricted,checked,checks,window,and_assoc]

def validates (x : Lane p) (a b : (rows x.1).Value) :=
  Bind.validate (rows x.1).A (2*limits x.1) (Bind.difference a b)

def evidence :=
  let test := rowCheck p rows limits choose extra value
  avg fun H : ShellTicket.Table p => avg fun j : Slot Q => ∑ x : Lane p, avg fun d : Digest64 =>
    let f := responseMass packet choose test value A Q Nv H j x d
    ∑ a, ∑ b, if validates p rows limits x a b then f a * f b else 0

attribute [local irreducible] Recover.check Bind.validate Bind.fits

variable (H : ShellTicket.Table p) (j : Slot Q) (x : Lane p) (d : Digest64)
  (a b : (rows x.1).Value)

theorem from_pass
    (h : ∃ z, pass p choose (predicate (rowCheck p rows limits choose extra value)) H x d z ∧
      value x z = a) :
    let s := rows x.1
    Bind.boundedCheck (atSite p x.1) s.h (limits x.1) s.A s.images
      (window p (refresh p H x d) x.1 s.fit) a = true := by
  rw [restricted_eq] at h
  obtain ⟨z,⟨rfl,⟨_,small⟩,_,check⟩,rfl⟩ := h
  dsimp only
  rw [Bind.boundedCheck,Bool.and_eq_true]
  exact ⟨small,check⟩

variable (budget : ∀ z, (rowCheck p rows limits choose extra value z).QueryBound Nv)

include budget

theorem from_mass
    (nz : responseMass packet choose (rowCheck p rows limits choose extra value) value
      A Q Nv H j x d a ≠ 0) :
    let s := rows x.1
    Bind.boundedCheck (atSite p x.1) s.h (limits x.1) s.A s.images
      (window p (refresh p H x d) x.1 s.fit) a = true := by
  rw [responseMass,single_mass packet choose _ value A Q Nv j x d a H budget] at nz
  exact from_pass p rows limits choose extra value H x d a (select_witness _ _ _
    (fun zero => nz (by rw [zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero])))

theorem retained :
    let test := rowCheck p rows limits choose extra value
    let f := responseMass packet choose test value A Q Nv H j x d
    (if validates p rows limits x a b then f a * f b else 0) =
      (if a = b then 0 else f a * f b) := by
  intro test f
  by_cases eq : a = b
  · subst b
    have reject : validates p rows limits x a a ≠ true := by
      intro hit
      obtain ⟨⟨i,k,ne⟩,_⟩ := (Bind.validate_iff ..).mp hit
      apply ne
      simp only [Bind.difference,get_ofFn,sub_self]
    rw [ite_eq_right reject,ite_eq_left rfl]
  rw [ite_eq_right eq]
  by_cases nz : f a * f b = 0
  · rw [nz,ite_self]
  have ha := from_mass p rows limits choose extra value packet A Q Nv H j x d a budget
    (left_ne_zero_of_mul nz)
  have hb := from_mass p rows limits choose extra value packet A Q Nv H j x d b budget
    (right_ne_zero_of_mul nz)
  exact ite_eq_left (Bind.nonunique ha hb eq)

theorem evidence_eq :
    evidence p rows limits choose extra value packet A Q Nv =
    matched packet choose (rowCheck p rows limits choose extra value) value A Q Nv := by
  unfold evidence matched repeated Quantum.DistinctProbe.conflict
  refine congrArg avg (funext fun G => congrArg avg (funext fun k => ?_))
  refine Finset.sum_congr rfl fun v _ => congrArg avg (funext fun e => ?_)
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  have tgt := retained p rows limits choose extra value packet A Q Nv G k v e z w budget
  dsimp only at tgt
  rw [tgt]
  split <;> rfl

def trials (restore : Bool) :=
  success packet choose (rowCheck p rows limits choose extra value) value A Q Nv restore

theorem trials_eq (restore : Bool) :
    trials p rows limits choose extra value packet A Q Nv restore =
      mean p packet choose A Q (extracted p rows choose
        (fun b G => predicate extra b G ∧ Bind.fits (limits (choose b).1) (value (choose b) b) = true)
        value) := by
  rw [trials,success_eq packet choose _ value A Q Nv budget,restricted_eq,extracted_eq]
  rfl

theorem unknown (restore : Bool) {τ η g : ℝ} (ht : 0 < τ) (nη : 0 ≤ η) (ng : 0 ≤ g)
    (paid : τ * light packet choose (rowCheck p rows limits choose extra value) A Q τ +
      evidence p rows limits choose extra value packet A Q Nv ≤ τ * η^2)
    (block : trials p rows limits choose extra value packet A Q Nv restore ≤ g^3) :
    Qrom.probability A Qrom.xor Q (event p packet
      (predicate (rowCheck p rows limits choose extra value))) ≤ factor Q * (rate + g + η) := by
  let _ : ∀ x : Lane p, Nonempty (rows x.1).Value :=
    fun x => ⟨Bind.zeros _ _⟩
  rw [evidence_eq p rows limits choose extra value packet A Q Nv budget] at paid
  rw [trials,success_eq packet choose _ value A Q Nv budget] at block
  exact repeat_bound packet choose _ value A Q Nv budget ht nη ng paid block

end Cryptix.CertiAkita.Shallow.ShellCost
