import Cryptix.CertiAkita.ShellMatrixBytes
import CryptixProofs.CertiAkita.PairedFamilyKey
import CryptixProofs.CertiAkita.ShellMessageMatrix

/-!
# False acceptance of folded equality on arbitrary byte strings

A successful invocation authenticates the entire lane-zero parent.
The relation requires equality of the original resolved tables.
A false acceptance under an arbitrary oracle is exactly a collision
for those two tables at that message. The probability includes
superposed access to both parent and child parts of the domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open ShellMessageRow (window window_run window_cost)
open OuterAir.Paired
open scoped Classical

variable (p : Plan) (cap : ℕ) (level : ShellMessage.Level p) (expected : Public.Statement)
  (tables : Family p (ShellMessage.bounded p cap))

abbrev Domain := ShellLink.Scalar p (Label p cap)

def action (m : Label p cap) : ShellLink.Program p (Label p cap) Bool :=
  .queryBind (.inl m,0) fun d =>
    (window (tables m).count (address p (ShellMessage.bounded p cap) tables m d)).bind
      fun ds => .pure (equal (tables m) (Vector.ofFn ds))

def verifier (bs : ByteArray) : ShellLink.Program p (Label p cap) Bool :=
  match authorized? p cap level expected bs with
  | none => .pure false
  | some m => action p cap tables m

variable (bs : ByteArray) (H : ShellLink.Oracle p (Label p cap))

attribute [local irreducible] authorized? Batch.compare window ShellMessage.concrete

theorem run_action (m : Label p cap) :
    (action p cap tables m).run H = folded p cap tables m H := by
  rw [action,OracleComp.run_queryBind,OracleComp.run_bind,window_run]
  rfl

theorem replay :
    (verifier p cap level expected tables bs).run H =
      verifyWith p cap level expected tables bs H := by
  rw [verifier,verifyWith]
  cases authorized? p cap level expected bs with
  | none => rfl
  | some m => exact run_action ..

theorem deployed :
    (verifier p cap level expected tables bs).run (ShellMessage.concrete p (ShellMessage.bounded p cap))
      = verify p cap level expected tables bs := replay ..

theorem cost {Nv : ℕ}
    (budget : ∀ m, authorized? p cap level expected bs = some m → (tables m).count + 1 ≤ Nv) :
    (verifier p cap level expected tables bs).QueryBound Nv := by
  rw [verifier]
  cases h : authorized? p cap level expected bs with
  | none => exact OracleComp.queryBound_pure ..
  | some m =>
    have c : (action p cap tables m).QueryBound ((tables m).count+1) := by
      rw [action]
      intro d
      exact OracleComp.QueryBound.bind (m := 0) (window_cost _ _)
        (fun _ => OracleComp.queryBound_pure ..)
    exact c.mono (budget m h)

theorem language_iff (m : Label p cap) (read : authorized? p cap level expected bs = some m) :
    language p cap level expected tables bs ↔ (tables m).lhs = (tables m).rhs := by
  obtain ⟨hl,hs,hb⟩ := (authorized_iff ..).mp read
  refine ⟨?_,fun same => ⟨m,hl,hs,hb,same⟩⟩
  rintro ⟨z,l,s,b,eq⟩
  have e : m = z := Option.some.inj (read.symm.trans ((authorized_iff ..).mpr ⟨l,s,b⟩))
  rw [e]
  exact eq

def failure :=
  (verifier p cap level expected tables bs).run H = true ∧
    ¬ language p cap level expected tables bs

theorem failure_iff :
    failure p cap level expected tables bs H ↔
    (packet p (ShellMessage.bounded p cap) tables (authorized? p cap level expected) bs).run H =
      true := by
  rw [failure,replay,verifyWith,packet]
  cases h : authorized? p cap level expected bs with
  | none => simp only [Option.any_none,OracleComp.run_pure,Bool.false_eq_true,false_and]
  | some m =>
    rw [Option.any_some,language_iff p cap level expected tables bs m h,run_eq,
      evaluate,Batch.compare_iff,and_comm]
    simp only [folded,equal,beq_iff_eq]

local instance labelsDecidable : DecidableEq (Label p cap) := Classical.typeDecidableEq _

variable {W : Type} [Fintype W] (frame : W → ByteArray)
  (A : Qrom.Prover (Domain p cap) Digest64 W) (Q Nv : ℕ)

theorem sound
    (budget : ∀ w m, authorized? p cap level expected (frame w) = some m →
      (tables m).count + 1 ≤ Nv)
    (range : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q
      (fun w G => failure p cap level expected tables (frame w) G) ≤
        17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  let choose := fun w => authorized? p cap level expected (frame w)
  have eq : (fun w G => failure p cap level expected tables (frame w) G) =
      (fun w G => (packet p (ShellMessage.bounded p cap) tables choose w).run G = true) :=
    funext fun w => funext fun G => propext (failure_iff ..)
  rw [eq]
  have k := ShellMessageMatrix.bound (M := Label p cap) (W := W)
    p (ShellMessage.bounded p cap) tables A Q Nv choose budget range
  exact k

end Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes
