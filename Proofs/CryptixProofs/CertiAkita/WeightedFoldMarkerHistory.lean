import CryptixProofs.CertiAkita.WeightedStepsReplay
import CryptixProofs.CertiAkita.WeightedStepsBound

/-!
# Recorded coordinates for the first weighted coset folds

The state in an absorption key identifies the preceding answer. Read its
first extension challenge and follow the previous state. A trace of length
j produces the preceding j coordinates in reverse order. This computation
uses no information from the answer at the current key.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

def history (D : Table) : ℕ → Digest64 → Option (List EF)
  | 0, _ => some []
  | j+1, st => do
    let (_,s,_,y) ← dbAbsorbInfo D st
    let (_,α) ← xofScanExt5 (wordsOf y) 0
    (history D j s).map (α :: ·)

variable {D : Table} {x : WhirQromX} {y : WhirQromY}

attribute [local irreducible] dbAbsorbInfo xofScanExt5

private theorem no_step {A B : Type} (f g : A → Option B) :
    (none >>= f) = (none >>= g) := by
  exact (show (none >>= f) = none from rfl).trans (show none = (none >>= g) from rfl)

theorem history_stable (nc : ¬ DbHasCollision whirObs D) (absent : D x = none)
    (fresh : y 0 ∉ touched D) (j : ℕ) (st : Digest64) (safe : y 0 ≠ st) :
    history (Function.update D x (some y)) j st = history D j st := by
  induction j generalizing st with
  | zero => rfl
  | succ j ih =>
    rw [history,history,dbAbsorbInfo_update_of_ne nc absent safe]
    cases h : dbAbsorbInfo D st with
    | none => exact no_step ..
    | some p =>
      obtain ⟨r,s,b,v⟩ := p
      have hprev := (dbAbsorbInfo_mem_mentioned h).1
      have eq := ih s fun e => fresh_old fresh (mem_dbTouched_of_mentioned (e ▸ hprev))
      rw [Steps.some_do,Steps.some_do]
      dsimp only
      simp only [eq]

def earlier (u : Updates) (j : Fin 4) : List EF :=
  (List.ofFn fun i : Fin j.val => u.alpha ⟨i.val,by omega⟩).reverse

private theorem earlier_next (u : Updates) (j : Fin 3) :
    earlier u j.succ = u.alpha j :: earlier u j.castSucc := by
  fin_cases j <;> rfl

variable {scope : Scope} {base : Steps.Start} {u : Updates}
  {c : TwoCursor} {t : V7Challenger}
  (clean : ¬ Trouble (Steps.joint scope) D)
  (start : Steps.readStart scope D t.state = some base)
  (hm : ChMeta t 2 t.state .empty)
  (run : u.Replay D c t base.claim)

include clean start hm run

theorem scan_actual (j : Fin 3) :
    ∃ n, xofScanExt5 (wordsOf (u.block j)) 0 = some (n,u.alpha j) :=
  Steps.next_scan clean (Steps.rebuild clean start hm run j) (run.2.2.2.2.1 j)

theorem observed (j : Fin 4) :
    history D j.val (u.ch j).state = some (earlier u j) ∧
      ChMeta (u.ch j) (2 + j.val.toUInt64) (u.ch j).state .empty := by
  induction j using Fin.induction with
  | zero =>
    rw [run.2.1]
    exact ⟨rfl,hm⟩
  | succ j ih =>
    have live := run.2.2.2.2.1 j
    have metaNext := Steps.advance_meta j ih.2 live
    have eq : (u.ch j.succ).state = u.block j 0 := metaNext.2.2.2.1
    obtain ⟨_,scan⟩ := scan_actual clean start hm run j
    obtain ⟨_,_,_,_,key,_⟩ := live
    unfold absorb1Key at key
    rw [eq]
    refine ⟨?_,metaNext⟩
    rw [Fin.val_succ,history,dbAbsorbInfo_of_noCol (Steps.no_collision clean) key,Steps.some_do]
    dsimp only
    rw [scan,Steps.some_do]
    dsimp only
    have prev := ih.1
    rw [Fin.val_castSucc] at prev
    rw [prev,earlier_next]
    rfl

theorem history_actual (j : Fin 4) :
    history D j.val (u.ch j).state = some (earlier u j) :=
  (observed clean start hm run j).1

theorem history₃ :
    history D 3 (u.ch 3).state = some [u.alpha 2,u.alpha 1,u.alpha 0] :=
  history_actual clean start hm run 3

end Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker
