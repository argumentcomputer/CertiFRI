import CryptixProofs.CertiAkita.V7TensorProjectionWindows

/-!
# Exact round-six tensor projection on accepted physical frames

The modeled reader preserves rejection of any requested field. A
uniform row suffices for the counting bound. For an individual live
execution, the argument only identifies what the sampled row returns.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TensorProjection

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri
open Cryptix.CertiBlake2b.P3Bridge
open Oracle (FractionLE Balanced)
open PcsRbr (TensorChal)
open V7Duplex.Pack (collect)
open V7Sample (Tape)
open RecoverTensor (Row)
open scoped Classical

open PcsStep (Frame)
open RecoverTensor (fields extend project? first1280 stream count T)

private theorem at_draw {n : ℕ} (ts : Fin n → Tape 320) {xs : List GoldilocksExt5}
    (h : (List.ofFn ts).mapM (V7Sample.ext 64) = some xs) (i : Fin n) :
    draw (ts i) = some (xs.getD i.val 0).toModel := by
  induction n generalizing xs with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.mapM_cons] at h
    cases e : V7Sample.ext 64 (ts 0) with
    | none => simp [e] at h
    | some a =>
      cases f : (List.ofFn fun j : Fin n => ts j.succ).mapM (V7Sample.ext 64) with
      | none => simp [e,f] at h
      | some ys =>
        simp only [e,f,bind,Option.bind_some,pure,Option.some.injEq] at h
        subst xs
        cases i using Fin.cases with
        | zero => simp [draw,e]
        | succ j =>
          rw [Fin.val_succ,List.getD_cons_succ]
          exact ih _ f j

theorem fields_read {n m : ℕ} (t : Tape (m+320*n)) {xs : List GoldilocksExt5}
    (h : (fields m n t).1 = some xs) :
    Fair.collect n draw (collect m n n t).1 =
      some (fun i : Fin n => (xs.toArray.getD i.val 0).toModel) := by
  refine (Fair.collect_iff ..).mpr fun i => ?_
  rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,←List.getD_eq_getElem?_getD]
  exact at_draw _ h i

variable (p : FriParams) (shape : ClaimShape)

abbrev Coins := TensorChal Fp5Model (maxWidth shape) (maxOpeningsPerHeight p.logBlowup shape)

def model (s : TensorSchedule GoldilocksExt5) : Coins p shape :=
  (fun i => (s.colChallenges.getD i.val 0).toModel,
   fun i => (s.openChallenges.getD i.val 0).toModel)

def read (row : Row) : Option (Coins p shape) :=
  (project? p shape (extend row)).map (model p shape)

theorem success (row : Row) {z : Coins p shape} (hit : read p shape row = some z) :
    vector (tensorNumChallenges (maxWidth shape))
      (tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape)) row = some z := by
  let c := tensorNumChallenges (maxWidth shape)
  let o := tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape)
  let t := raw (0+320*o+320*c) row
  let first := fields (0+320*o) c t
  let last := fields 0 o first.2
  obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  change (do
    let col ← first.1
    let opn ← last.1
    return (⟨col.toArray,opn.toArray,tensorWeights col.toArray (maxWidth shape),
      tensorWeights opn.toArray (maxOpeningsPerHeight p.logBlowup shape)⟩ :
        TensorSchedule GoldilocksExt5)) = some s at ok
  cases a : first.1 with
  | none => simp [a] at ok
  | some col =>
    cases b : last.1 with
    | none => simp [a,b] at ok
    | some opn =>
      simp only [a,b,bind,Option.bind_some,pure,Option.some.injEq] at ok
      subst s
      exact (Fair.prod_iff ..).mpr ⟨fields_read t a,fields_read first.2 b⟩

theorem rate
    (fit : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape) ≤ 32)
    {P : Coins p shape → Prop} {ε : ℝ} (h : FractionLE P ε) :
    FractionLE (fun row => ∃ r, read p shape row = some r ∧ P r) ε := by
  refine ((vector_rate fit).transfer h).mono_left ?_
  rintro row ⟨r,hit,bad⟩
  exact ⟨r,success p shape row hit,bad⟩

theorem actual {f : Frame} {d : Digest64}
    (phase : LookupDraw.Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Physical.Aborted (T f)) (values : 0 < f.values.size) (fit : count f ≤ 32) :
    read f.params f.shape (first1280 (stream f d)) = some f.tensor := by
  rw [read,RecoverTensor.finite_schedule phase safe values fit]
  rfl

end Cryptix.CertiAkita.V7.TensorProjection
