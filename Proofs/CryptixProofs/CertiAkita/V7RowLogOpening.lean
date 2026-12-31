import CryptixProofs.CertiAkita.V7RowLogTrace

/-!
# Single-index authentication on the original restored path

Verifying a single queried row needs one grouped leaf and up to
three further hash calls per level. The path at index t is the one
checked by the original verifier. No alternative path is selected.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLog

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.Oracle OracleComp MerkleRO
open Cryptix.CertiBlake2b.P3Bridge
open PcsStep (Frame Run)
open WireHash (Table Label Reply merklePart)
open scoped Classical

open OracleReplay (trace)

structure Opening where
  root : Digest64
  dims : Array Dimensions
  idx : ℕ
  rows : Array (Array Fp5Model)
  path : List Digest64

namespace Opening

variable (o : Opening) (H : Table)

def program : Program Bool := verifyOpeningM o.root o.dims o.idx o.rows o.path

def Valid := verifyOpening (WireHash.trees H) o.root o.dims o.idx o.rows o.path = true

def cost := 3 * maxLogHeight o.dims.toList + 1

theorem result : (wire o.program).run H = verifyOpening (WireHash.trees H)
    o.root o.dims o.idx o.rows o.path := by
  rw [wire_result]
  exact run_verifyOpeningM (answer (merklePart H)) _ _ _ _ _

theorem budget : (wire o.program).QueryBound o.cost :=
  wire_bound _ (queryBound_verifyOpeningM _ _ _ _ _)

theorem bound : (trace H (wire o.program)).length ≤ o.cost :=
  OracleReplay.trace_length_le H _ o.budget

theorem plain (rows : Support.Rows.Plain o.rows.toList) :
    Support.Only Support.Rows.Query o.program := by
  unfold program verifyOpeningM
  split
  · exact Support.Only.bind (Support.Rows.digest _ _ rows) fun _ =>
      Support.Only.bind (Support.Rows.climb _ rows _ _ _ _) fun _ => trivial
  · trivial

theorem shown {l : Log} (ok : o.Valid H) (covered : ¬ Missing l H o.program) :
    Opens (entries l) o.root o.dims o.idx o.rows := by
  have proof := recorded H o.program covered
  rw [← wire_result H o.program,o.result H,show verifyOpening _ _ _ _ _ _ = true from ok] at proof
  exact opens_of_outcome_verifyOpeningM proof

theorem actual {n : ℕ} {root : Digest64} {dims : Array Dimensions} {indices : Fin n → ℕ}
    {rows : Fin n → Array (Array Fp5Model)} {paths : Fin n → List Digest64}
    (ok : verifyOpenings (WireHash.trees H) root dims (Array.ofFn indices) (Array.ofFn rows)
      (Array.ofFn paths) = true) (t : Fin n) :
    Valid ⟨root,dims,indices t,rows t,paths t⟩ H := by
  simp only [verifyOpenings,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Array.size_ofFn] at ok
  have h := ok.2 t.val t.isLt
  simp only [Array.getElem?_ofFn,dite_eq_left t.isLt] at h
  exact h

end Opening

variable (u : Run)

def inputPath (t : Fin u.P.queries) (b : Fin u.P.batches) : Opening :=
  ⟨(u.msg 0).inputRoots b,u.P.dims b,
    u.idx t >>> (u.P.n - maxLogHeight (u.P.dims b).toList),
    u.pf.inputRows b t,u.pf.inputPaths b t⟩

def friPath (t : Fin u.P.queries) (i : ℕ) : Opening :=
  ⟨(u.msg (i+1)).commitRoot,u.P.commitDims i,u.idx t >>> u.P.cum (i+1),
    #[u.P.encRow (u.row i t)],u.pf.commitPaths i t⟩

variable {f : Frame} {ok : f.Shape}

theorem input_valid (h : f.Restored ok) (t : Fin (f.actual ok).P.queries)
    (b : Fin (f.actual ok).P.batches) :
    (inputPath (f.actual ok) t b).Valid f.H :=
  Opening.actual f.H (h.input_open b) t

theorem fri_valid (h : f.Restored ok) (t : Fin (f.actual ok).P.queries)
    {i : ℕ} (hi : i < (f.actual ok).P.rounds) :
    (friPath (f.actual ok) t i).Valid f.H :=
  Opening.actual f.H (h.fri_open i hi) t

theorem input_cost (t : Fin u.P.queries) (b : Fin u.P.batches) :
    (inputPath u t b).cost ≤ 3 * u.P.n + 1 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (u.P.height_le b)) _

theorem fri_cost (t : Fin u.P.queries) (i : ℕ) : (friPath u t i).cost ≤ 3 * u.P.n + 1 := by
  simp only [Opening.cost,friPath,Compiled.MultiParams.commitDims,maxLogHeight]
  omega

theorem input_plain (t : Fin (f.actual ok).P.queries) (b : Fin (f.actual ok).P.batches) :
    Support.Rows.Plain (inputPath (f.actual ok) t b).rows.toList :=
  Support.Rows.input _

theorem fri_plain (t : Fin (f.actual ok).P.queries) (i : ℕ) :
    Support.Rows.Plain (friPath (f.actual ok) t i).rows.toList :=
  Support.Rows.single (Support.Rows.commit _)

end Cryptix.CertiAkita.V7.RowLog
