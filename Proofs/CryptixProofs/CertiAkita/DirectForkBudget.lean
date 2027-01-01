import CryptixProofs.CertiAkita.DirectForkBudgetPaths

/-!
# Physical queries on every selected PLane03 history

For a supplied strategy, a callback must implement acceptance with
the selected seed. In particular it must check that a replacement
accepts at that same seed. All successful and failed preparations
are charged at their actual verifier trace lengths, under one
common attempt bound. Filtering to histories meeting the physical
query ledger preserves the exact selected family mass.

This accounts for oracle calls and the reversible correction tape.
It does not supply a CPU implementation of the callback, random
sampling, the stopping controller or the subsequent decoder.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail.Budget

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (xor)
open ExtractMeter (Strategy keyWidth refreshTicks Refresh)
open Meter (Step Cost)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind trace_length_le)
open Shallow.ShellAdvantage.Shared (count)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg)

def fromCache {a : Profile} (old : Array Digest64) (d : Digest64)
    (i : Index a) (y : Digest64) : Refresh :=
  ⟨addr d i,old[i.val]!,y⟩

/-- One concrete cache serves every later attempt, regardless of
which digest or measured verifier input the history selects. -/
theorem shared_cache {W : Type} [Fintype W] (C : Strategy W)
    (a : Profile) (d : Digest64) (H : Hash) :
    ∃ old : Array Digest64,
      (prefetch d (width a)).run H = old ∧
      (trace H (prefetch d (width a))).length = width a ∧
      old.size = width a ∧
      ∀ (i : Index a) (y : Digest64),
        fromCache old d i y = correction H d i y ∧
        ExtractMeter.run H (fromCache old d i y) C.tape C.init =
          C.prover.step C.calls (Qrom.Reprogram.before C.prover xor (replace H d i y) C.calls) ∧
        ∀ (Z : Type) (p : Program Z),
          (redirect (fromCache old d i y) p).run H = p.run (replace H d i y) := by
  refine ⟨_,rfl,prefetch_count d H _,(prefetch_run d H _).1,fun i y => ?_⟩
  exact ⟨rfl,corrected_eq H d i y C,fun _ p => redirect_run H d i y p⟩

variable {W Z : Type} [Fintype W] (C : Strategy W) (a : Profile)
    (seed : Selector W) (P : W → Hash → Prop) (R L : ℕ)
    (verify : Digest64 → Verify W Z) (passes : Digest64 → W → Z → Prop)

def recorded (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a) (earlier : Misses W t) :=
  let d := seed w H
  let hist := attempts t zs earlier
  Ran C (verify d) (passes d) H d t w zs hist ∧
    historyCalls C (verify d) H d t w hist ≤ (1+R)*(C.calls+1592+L) + width a

def recordedWeight (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a) :=
  let d := seed w H
  ∑ earlier : Misses W t, if recorded C a seed R L verify passes H t w zs earlier
    then paths C d (atSeed seed P d) H t w zs earlier else 0

variable (implements : ∀ d x G, atSeed seed P d x G ↔ passes d x ((verify d x).run G))
    (bound : ∀ d x, (verify d x).QueryBound (1592+L))

include implements bound

theorem recorded_eq (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a) :
    recordedWeight C a seed P R L verify passes H t w zs =
      selectedWeight C.prover C.calls a seed P R H t w zs := by
  let d := seed w H
  have recordedAll (earlier : Misses W t)
      (nz : paths C d (atSeed seed P d) H t w zs earlier ≠ 0) :
      recorded C a seed R L verify passes H t w zs earlier :=
    paths_budget C (verify d) (passes d) H d t w zs earlier (atSeed seed P d)
      (implements d) nz (bound d)
  refine Eq.trans ?_ (marginal C d (atSeed seed P d) H t w zs)
  refine Finset.sum_congr rfl fun earlier _ => ?_
  split
  · rfl
  · next no => exact (Classical.byContradiction fun nz => no (recordedAll earlier nz)).symm

theorem selected_budget (test : SelectedEvent W a) :
    selectedMass C.prover C.calls a seed P R test =
      avg fun H => ∑ t : Delays a R, ∑ w, ∑ zs,
        if test (seed w H) H w zs then recordedWeight C a seed P R L verify passes H t w zs
        else 0 := by
  rw [selected_law]
  simp only [recorded_eq C a seed P R L verify passes implements bound]

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget
