import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfObs
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfReproducePer

/-!
# The sizes of the opened values, per-circuit widths

`zeroOpened` and `openedSizes_*` of `HidingAlgOfObs.lean` for the model `HCircuitPer`: the opened
values of zeros of the sizes of the layout's columns have, for circuit `c`, its own main and
lookup columns and its own quotient row of `3 · S c` entries. The honest opened values and those
of every laid-out view have these sizes (`openedSizes_honestOpened`, `openedSizes_viewVals`), and
so do the reference zeros `zeroRef` at the reference run when the fixed traces have fixed sizes.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

section Sizes

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-- **Opened values of zeros** of the sizes of the layout's columns, circuit `c` with its own
`S c` slices, with the fixed traces `pre`. -/
def zeroOpened (n : ℕ) (S : Fin n → ℕ) (P WR : ℕ) {w : Fin n → ℕ}
    (cl : (c : Fin n) → ColLayout (w c))
    (pre : Array (Array (Array Ext))) :
    Opened where
  stage1 := Array.ofFn fun c => #[zeroRow (cl c).main.length, zeroRow (cl c).main.length]
  stage2 := (Array.ofFn fun c =>
      #[zeroRow (cl c).stage2.length, zeroRow (cl c).stage2.length]) ++
    (if 1 < n then #[#[zeroRow (P * 3)]] else #[])
  quotient := (Array.ofFn fun c => #[zeroRow (S c * 3)]) ++ #[#[zeroRow WR]]
  preprocessed := pre

variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext)))

/-- The honest opened values have the sizes of the layout's columns. -/
theorem openedSizes_honestOpened (cls : ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
    (ch : StarkChal) :
    openedSizes (honestOpened C₀ numAt cl pre cls wt r ch) =
      openedSizes (zeroOpened n S P WR cl (pre ch)) := by
  unfold openedSizes honestOpened zeroOpened
  simp only [Array.map_append, Array.map_ofFn]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only
  · congr 1
    · congr 1
      funext c
      simp [zeroRow, size_evalsAt, slicePolys, length_flat3]
    · simp [zeroRow, size_evalsAt, randPolys]
  · congr 1
    funext c
    simp [zeroRow, size_evalsAt, mainPolys]
  · congr 1
    · congr 1
      funext c
      simp [zeroRow, size_evalsAt, lookPolys]
    · split <;> simp [zeroRow, size_evalsAt, maskPolys, length_flat3]

/-- The opened values of a laid-out view have the sizes of the layout's columns. -/
theorem openedSizes_viewVals {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} {β : Type}
    (logMax : ℕ) (hgt : ℕ → ℕ → ℕ) {ch : HChal C WR} (v : HView ch β)
    (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (chs : StarkChal) :
    openedSizes ((viewVals cl logMax hgt pre v fri fin).opened chs) =
      openedSizes (zeroOpened n S P WR cl (pre chs)) := by
  unfold openedSizes viewVals zeroOpened
  simp only [Array.map_append, Array.map_ofFn]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only
  · congr 1
    · congr 1
      funext c
      simp [zeroRow, length_flat3]
    · simp [zeroRow]
  · congr 1
    funext c
    simp [zeroRow]
  · congr 1
    · congr 1
      funext c
      simp [zeroRow]
    · split <;> simp [zeroRow, length_flat3]

/-- The opened fixed traces have sizes that do not depend on the challenges. -/
def PreFixed (pre : StarkChal → Array (Array (Array Ext))) : Prop :=
  ∀ ch, (pre ch).map (·.map Array.size) = (pre refRun.ch).map (·.map Array.size)

theorem openedSizes_zeroOpened (hpre : PreFixed pre) (ch : StarkChal) :
    openedSizes (zeroOpened n S P WR cl (pre ch)) =
      openedSizes (zeroOpened n S P WR cl (pre refRun.ch)) := by
  unfold openedSizes
  rw [show (zeroOpened n S P WR cl (pre ch)).preprocessed = pre ch from rfl,
    show (zeroOpened n S P WR cl (pre refRun.ch)).preprocessed = pre refRun.ch from rfl, hpre ch]
  rfl

end Sizes

variable {n : ℕ} {w S : Fin n → ℕ} {P WR : ℕ}

/-- The reference opened values: zeros of the sizes of the layout's columns. -/
abbrev zeroRef (cl : (c : Fin n) → ColLayout (w c)) (pre : StarkChal → Array (Array (Array Ext))) :
    Opened :=
  zeroOpened n S P WR cl (pre refRun.ch)

end Cryptix.CertiFRI.Zk.WholeProofPer
