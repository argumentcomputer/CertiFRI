import CryptixProofs.CertiAkita.DirectExtractDisturbanceCopy

/-!
# Exact branch distance after deferred readout

Select any one label in the extra register at the end. Its amplitude
function differs from the original final state by exactly the norm of
the omitted subspace at the instant of recording. No normalization is
applied to this branch. All intervening oracle calls are retained.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

open Cryptix.CertiFRI.Qrom (runWithOracle permOracleV)

variable {W L : Type}

def query (H : Hash) : QState (Basis W) → QState (Basis W) :=
  permUnitary (stdOraclePerm xor H)

theorem slice_query (H : Hash) (ψ : QState (Basis (W × L))) (l : L) :
    slice (query H ψ) l = query H (slice ψ l) := rfl

theorem query_embed (H : Hash) (ψ : QState (Basis W)) (l : L) :
    query H (embed l ψ) = embed l (query H ψ) := rfl

variable [Fintype W] [Fintype L] (A : Prover Space Digest64 W) (r : Read W L) (H : Hash)

theorem query_unitary : IsUnitary (query (W:=W) H) := isUnitary_permUnitary _

def before (n : ℕ) := runWithOracle H A.step (permOracleV xor) A.init n

theorem before_succ (n : ℕ) : before A H (n+1) = query H (state A n H) := rfl

theorem state_eq (n : ℕ) : state A n H = A.step n (before A H n) := rfl

theorem state_unit (n : ℕ) : IsUnitState (state A n H) := by
  induction n with
  | zero => exact (A.unitary 0).preserve_unit A.norm
  | succ n ih =>
    rw [state_eq,before_succ]
    exact (A.unitary _).preserve_unit ((query_unitary H).preserve_unit ih)

theorem before_copy (n : ℕ) (time : n ≤ r.round) :
    before (record r A) H n = embed r.blank (before A H n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [before_succ,before_succ,state_eq,ih (by omega),state_eq]
    change query H ((if n = r.round then permUnitary r.copy ∘ liftStep (A.step n)
      else liftStep (A.step n)) _) = _
    rw [ite_eq_right (by omega : n ≠ r.round),lift_embed _ (A.unitary n),query_embed]

theorem after_copy (l : L) :
    slice (state (record r A) r.round H) l =
      proj (fun i => r.label i = l) (state A r.round H) := by
  rw [state_eq,before_copy A r H r.round le_rfl]
  change slice ((if r.round = r.round then permUnitary r.copy ∘ liftStep (A.step r.round)
    else liftStep (A.step r.round)) _) l = _
  rw [ite_eq_left rfl,Function.comp_apply,lift_embed _ (A.unitary _),r.slice_copy]
  rfl

theorem slice_succ (n : ℕ) (after : r.round ≤ n) (l : L) :
    slice (state (record r A) (n+1) H) l =
    A.step (n+1) (query H (slice (state (record r A) n H) l)) := by
  rw [state_eq,before_succ]
  change slice ((if n+1 = r.round then permUnitary r.copy ∘ liftStep (A.step (n+1))
    else liftStep (A.step (n+1))) _) l = _
  rw [ite_eq_right (by omega : n+1 ≠ r.round),slice_lift,slice_query]

def miss (l : L) :=
  measProb (fun i => r.label i ≠ l) (state A r.round H)

private theorem dist {U : QState (Basis W) → QState (Basis W)}
    (h : IsUnitary U) (x y : QState (Basis W)) :
    normQ (U x - U y) = normQ (x-y) := by
  rw [sub_eq_add_neg,← h.map_neg,← h.map_add,h.preserve_normQ,sub_eq_add_neg]

theorem branch_distance (n : ℕ) (time : r.round ≤ n) (l : L) :
    normQ (state A n H - slice (state (record r A) n H) l) =
      Real.sqrt (miss A r H l) := by
  induction n, time using Nat.le_induction with
  | base =>
    rw [after_copy]
    have rest : state A r.round H - proj (fun i => r.label i = l) (state A r.round H) =
        proj (fun i => r.label i ≠ l) (state A r.round H) := by
      funext i
      by_cases eq : r.label i = l <;> simp [proj,eq]
    rw [rest]
    rfl
  | succ n h ih =>
    rw [slice_succ _ _ _ _ h,state_eq A H (n+1),before_succ,dist (A.unitary _),
      dist (query_unitary _)]
    exact ih

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
