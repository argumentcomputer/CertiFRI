import CryptixProofs.CertiAkita.ShellPath

/-!
# Soundness of the complete path under one scalar oracle

Selecting any accepted path with unequal original tables witnesses
an actual parent query and a query at the child derived from that
parent. The same experiment covers every step of the path, without
multiplication of the error by the number of levels.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellPath

open ShellMessageMatrix (Family)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)

variable {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M) (tables : Family p codec)
  (edge : Edge p codec tables) (choose : W → Option (List M))

def process (w : W) : ShellLink.Program p M Bool :=
  match choose w with
  | some (m :: ms) => steps p codec tables edge m ms
  | _ => .pure false

def agrees (w : W) :=
  ∃ m ms, choose w = some (m :: ms) ∧ Same p codec tables m

def failure (w : W) (H : ShellLink.Oracle p M) :=
  (process p codec tables edge choose w).run H = true ∧ ¬agrees p codec tables choose w

def used (w : W) := ((choose w).map (queries p codec tables)).getD 0

theorem process_run (w : W) (H : ShellLink.Oracle p M) :
    (process p codec tables edge choose w).run H =
      (choose w).any (replay p codec tables edge H) := by
  rw [process]
  match choose w with
  | none | some [] => rfl
  | some (m :: ms) => exact steps_run ..

theorem process_cost (w : W) :
    (process p codec tables edge choose w).QueryBound (used p codec tables choose w) := by
  rw [process,used]
  match choose w with
  | none | some [] => exact OracleComp.queryBound_pure ..
  | some (m :: ms) => exact steps_cost p codec tables edge m ms

theorem process_length (w : W) (H : ShellLink.Oracle p M) :
    (trace H (process p codec tables edge choose w)).length =
      used p codec tables choose w := by
  rw [process,used]
  match choose w with
  | none | some [] => rfl
  | some (m :: ms) => exact steps_length ..

theorem query_limit (ms : List M) {K : ℕ} (size : ∀ m ∈ ms, (tables m).count ≤ K) :
    queries p codec tables ms ≤ ms.length * (K+1) := by
  induction ms with
  | nil => simp [queries]
  | cons m ms ih =>
    have tail := ih fun x h => size x (List.mem_cons_of_mem _ h)
    have head := size m List.mem_cons_self
    change (tables m).count + 1 + queries p codec tables ms ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem included (back : Reflects p codec tables edge) (w : W) (H : ShellLink.Oracle p M)
    (bad : failure p codec tables edge choose w H) :
    ShellLink.issue p codec.level (ShellMessageMatrix.test p codec tables)
      (process p codec tables edge choose) w H := by
  obtain ⟨yes,wrong⟩ := bad
  right
  rw [process] at yes ⊢
  cases read : choose w with
  | none => rw [read] at yes; cases yes
  | some ms =>
    cases ms with
    | nil => rw [read] at yes; cases yes
    | cons m tail =>
      rw [read] at yes
      exact witnessed p codec tables edge H back m tail yes fun eq => wrong ⟨m,tail,read,eq⟩

variable [Fintype M] [DecidableEq M] [Fintype W]
  (A : Qrom.Prover (ShellLink.Scalar p M) Digest64 W) (Q Nv : ℕ)

theorem bound (back : Reflects p codec tables edge)
    (budget : ∀ w, used p codec tables choose w ≤ Nv)
    (limit : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (failure p codec tables edge choose) ≤
      17/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 :=
  ShellLink.covered p codec.level (ShellMessageMatrix.test p codec tables)
    (process p codec tables edge choose) A Q Nv _ (included p codec tables edge choose back)
    (fun z => (tables z).rate) (fun w => (process_cost p codec tables edge choose w).mono
      (budget w)) limit

end Cryptix.CertiAkita.Shallow.ShellPath
