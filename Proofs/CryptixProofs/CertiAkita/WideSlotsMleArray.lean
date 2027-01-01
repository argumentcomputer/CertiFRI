import CryptixProofs.CertiAkita.WideSlotsMleRuntime
import CryptixProofs.CertiWHIR.Exec.WhirRefines

/-!
# The two executable 16-entry tables underlying the corrected evaluation

The core loop runs before either call to the executable MLE and uses
no slot coordinates. A successful invocation supplies its two arrays.
The same arrays give the legacy evaluator for every length-four input.
Both components of the wide result interpolate the adjusted entries of
these arrays in least-significant-bit order.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideSlotsMle

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Multilinear
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Hop4Air (evalCore16LogupLeaves)
open WideAir (E)
open scoped Classical

open Cryptix.CertiWHIR.Exec.Refines (arrayTableExt5 arrayToFinExt5 mleEval_exec_refines)

def pair (n d r : Array E) : Option (E × E) := do
  let a ← Cryptix.CertiWHIR.mleEval n r
  let b ← Cryptix.CertiWHIR.mleEval d r
  return (a,b)

variable {α β : E} {x r : Array E} {w : MacroRow E} {prev : ShiftIn E} {result : E × E}

def represents (α β : E) (x : Array E) (w : MacroRow E) (prev : ShiftIn E)
    (n d : Array E) :=
  ∀ z : Array E, z.size = 4 → evalCore16LogupLeaves α β x z w prev = pair n d z

attribute [local irreducible] Cryptix.CertiWHIR.mleEval

theorem core_arrays (size : r.size = 4)
    (ok : evalCore16LogupLeaves α β x r w prev = some result) :
    ∃ n d, represents α β x w prev n d := by
  have good : ¬ (r.size != 4) = true := by simp [size]
  rw [evalCore16LogupLeaves,ite_eq_right good] at ok
  obtain ⟨⟨n,d⟩,built,_⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨n,d,?_⟩
  intro z hz
  have pass : ¬ (z.size != 4) = true := by simp [hz]
  rw [evalCore16LogupLeaves,ite_eq_right pass]
  dsimp only
  rw [built]
  rfl

private theorem single {n : ℕ} {a : Array E} {v : E} (size : r.size = n)
    (ok : Cryptix.CertiWHIR.mleEval a r = some v) :
    ∃ h : a.size = 2^n,
      v.toModel = mleEval (arrayTableExt5 a h) (arrayToFinExt5 r size) := by
  subst n
  exact mleEval_exec_refines ok

theorem arrays (ok : WideAir.evalLeaves α β x r w prev = some result) :
    ∃ (size : r.size = 4) (n d : Array E) (hn : n.size = 2^4) (hd : d.size = 2^4),
      represents α β x w prev n d ∧
      let z := point (asPoint r size)
      model result =
        (mleEval (fun i => arrayTableExt5 n hn i + num α β w i) z,
         mleEval (fun i => arrayTableExt5 d hd i + den α β w i) z) := by
  obtain ⟨size,old,valid,updateTable⟩ := eval_updated ok
  obtain ⟨n,d,rep⟩ := core_arrays size valid
  rw [rep r size,pair] at valid
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨b,hb,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl : (a,b) = old := Option.some.inj done
  obtain ⟨hn,en⟩ := single size ha
  obtain ⟨hd,ed⟩ := single size hb
  exact ⟨size,n,d,hn,hd,rep,updateTable _ _ (Prod.ext en ed)⟩

end Cryptix.CertiAkita.WideSlotsMle
