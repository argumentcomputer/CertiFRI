import Cryptix.CertiAkita.ShellPathBytes
import CryptixProofs.CertiAkita.ShellPathBound
import CryptixProofs.CertiAkita.ShellMatrixBytes

/-!
# Byte verifier and total query count for the public comparison path

The original equality is evaluated on the first message only. A later
message can depend on the answer to every earlier query. All levels
are covered by the same two-domain probability experiment.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellPath

open ShellMessage (Message bounded)
open OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)
open scoped Classical

attribute [local instance] ShellMessageMatrix.Bytes.labelsDecidable

variable (p : Plan) (cap : ℕ) (expected : Public.Statement)
  (tables : ShellMessageMatrix.Family p (bounded p cap))
  (step : Message p cap → ShellRepack.Step)

def verifier := process p (bounded p cap) tables (repack p cap tables step)
  (ShellFrames.read? p cap expected)

def calls := used p (bounded p cap) tables (ShellFrames.read? p cap expected)

variable (bs : ByteArray)

theorem verifier_eq :
    (verifier p cap expected tables step bs).run (ShellMessage.concrete p (bounded p cap)) =
      verify p cap expected tables step bs := process_run ..

theorem cost :
    (verifier p cap expected tables step bs).QueryBound (calls p cap expected tables bs) :=
  process_cost p _ tables _ _ _

theorem exact_calls (H : ShellLink.Oracle p (Message p cap)) :
    (trace H (verifier p cap expected tables step bs)).length = calls p cap expected tables bs :=
  process_length ..

theorem batch_cost {ms : List (Message p cap)} (h : ShellFrames.read? p cap expected bs = some ms) :
    calls p cap expected tables bs = (ms.map fun m => (tables m).count + 1).sum := by
  rw [calls,used,h]
  rfl

theorem limit {k : ℕ} (width : ∀ m, (tables m).count ≤ k) :
    calls p cap expected tables bs ≤ p.levels.length * (k+1) := by
  cases h : ShellFrames.read? p cap expected bs with
  | none => simp [calls,used,h]
  | some ms =>
    have count := ShellFrames.count p cap expected h
    rw [batch_cost p cap expected tables bs h,← count]
    exact query_limit p _ tables ms fun m _ => width m

theorem exact_depth (k : ℕ) :
    p.levels.length * (k+1) = (p.depth + 1) * (k+1) ∧
    p.levels.length * (k+1) ≤ 3 * (k+1) := by
  constructor
  · cases p <;> rfl
  · exact Nat.mul_le_mul_right (k+1) (by cases p <;> simp [Plan.levels])

theorem valid_links (yes : verify p cap expected tables step bs = true) :
    ∃ m ms, (m :: ms).map Prod.fst = List.finRange p.levels.length ∧
      (∀ z ∈ m :: ms, z.2.1 = expected) ∧ ShellFrames.encode p cap (m :: ms) = bs ∧
      Valid p (bounded p cap) tables (repack p cap tables step)
        (ShellMessage.concrete p (bounded p cap)) m ms := by
  obtain ⟨m,ms,h,loop⟩ := (check_iff ..).mp yes
  obtain ⟨order,scopes,eq⟩ := (ShellFrames.read_iff ..).mp h
  exact ⟨m,ms,order,scopes,eq,valid _ _ _ _ _ _ _ loop⟩

variable {W : Type} [Fintype W] (frame : W → ByteArray)
  (A : Qrom.Prover (ShellLink.Scalar p (Message p cap)) Digest64 W) (Q Nv : ℕ)

def violation (w : W) (H : ShellLink.Oracle p (Message p cap)) :=
  (verifier p cap expected tables step (frame w)).run H = true ∧
    ¬ claim p cap expected tables (frame w)

theorem sound (budget : ∀ w, calls p cap expected tables (frame w) ≤ Nv)
    (range : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (violation p cap expected tables step frame) ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 :=
  bound p (bounded p cap) tables (repack p cap tables step)
    (fun w => ShellFrames.read? p cap expected (frame w)) A Q Nv (reflects p cap tables step)
    budget range

theorem curve (range : Q+Nv+1 ≤ 2^64) :
    17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 ≤ 1/2^131 := by
  have h : ((Q+Nv+1:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast range
  calc
    _ ≤ 17/256 * ((2:ℝ)^64 / 2^128)^2 := by gcongr
    _ ≤ _ := by norm_num

end Cryptix.CertiAkita.Shallow.ShellPath
