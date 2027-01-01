import Cryptix.CertiAkita.DirectForkRecover
import CryptixProofs.CertiAkita.DirectForkCarrier
import CryptixProofs.CertiAkita.DirectForkInverse
import CryptixProofs.CertiAkita.DirectForkPathsWords
import CryptixProofs.CertiAkita.DirectTailCheckWeak

/-!
# Exact conditions for carried recovery

The weak bound is checked on the live array. Equality against the
whole grid also enforces zero padding inside the last block. For
valid signed challenges the inversion check cannot reject a change.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)

open ExtractRegistry (Bounded)
variable {n m : ℕ} {x : Sample n m} {ys : Fin n → Sample n m}

def Neighbors (x : Sample n m) (ys : Fin n → Sample n m) :=
  ∀ i, Adjacent i x (ys i) ∧ QuadShell.Valid (x.lanes i) ∧ QuadShell.Valid ((ys i).lanes i)

theorem Neighbors.ready (ok : Neighbors x ys) : Ready x ys := by
  intro i
  obtain ⟨adj,hc,hd⟩ := ok i
  exact ⟨adj,Option.isSome_iff_exists.mpr (inverse_total hc hd adj.1)⟩

theorem Neighbors.total (ok : Neighbors x ys) :
    ∃ z, collect? x ys = some z :=
  Option.isSome_iff_exists.mp (collect_some.mpr ok.ready)

theorem agrees_iff (t : Fin n → Columns 1024 m) (v : Array F) :
    agrees t v = true ↔ t = row v := by
  simp only [agrees,List.all_eq_true,sameColumns_iff,List.mem_finRange,forall_const]
  exact funext_iff.symm

theorem fit_iff (r : ℕ) (v : Array F) : fit r v = true ↔ Bounded r v :=
  Direct.Tail.Check.weak_iff v r

theorem accept_iff {t : Fin n → Columns 1024 m} {v : Array F} {len radius : ℕ} :
    accept len radius t = some v ↔
      len ≤ n*m*1024 ∧ v.size = len ∧ Bounded radius v ∧ t = row v := by
  constructor
  · intro ok
    obtain ⟨_,room,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,yes,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj done
    have small : len ≤ n*m*1024 := by
      unfold guard at room
      split at room
      · assumption
      · cases room
    have checks : (fit radius (flatten n m len t) && agrees t (flatten n m len t)) = true := by
      unfold guard at yes
      split at yes
      · assumption
      · cases yes
    rw [Bool.and_eq_true,fit_iff,agrees_iff] at checks
    exact ⟨small,flatten_size _ _ _ t small,checks⟩
  · rintro ⟨room,size,small,rfl⟩
    have flat : flatten n m len (row v) = v := flatten_eq _ _ _ _ size room
    have good := (fit_iff radius v).mpr small
    have same : agrees (n:=n) (m:=m) (row v) v = true := (agrees_iff ..).mpr rfl
    simp only [accept,guard,room,ite_true,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,flat,good,same,Bool.and_self]

theorem carried_iff {len radius : ℕ} {v : Array F} :
    carried? len radius x ys = some v ↔
      len ≤ n*m*1024 ∧ v.size = len ∧ Bounded radius v ∧ collect? x ys = some (row v) := by
  rw [carried?,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t,found,ok⟩
    obtain ⟨room,size,short,rfl⟩ := accept_iff.mp ok
    exact ⟨room,size,short,found⟩
  · rintro ⟨room,size,short,found⟩
    exact ⟨_,found,accept_iff.mpr ⟨room,size,short,rfl⟩⟩

end Cryptix.CertiAkita.Direct.Fork
