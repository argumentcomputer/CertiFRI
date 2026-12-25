import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfFriVals
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputRowsPer

/-!
# The top polynomial of the honest prover, per-circuit widths

`realW_congr` of `HidingAlgOfFri.lean` and `topOf` of `HidingAlgOfFriVals.lean` for the model
`HCircuitPer`: the reduced openings read only `ζ` and the batching weights of the decoding, so the
top polynomial and the rolled-in openings at the record of the run challenges are those at a
record with fewer folding challenges or no queries (`topOf_recAt`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR q : ℕ}

theorem realW_congr {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} (ch ch' : HChal C WR)
    (hζ : ch.ζ = ch'.ζ) (hZ : ch.wZ = ch'.wZ) (hZg : ch.wZg = ch'.wZg) (hS : ch.wS = ch'.wS)
    (hM : ch.wM = ch'.wM) (t : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (A₀ : Fin P → Fp3Model) (x : XRand C) (h : Fin (R + 1)) :
    realW C ch t A₀ x h = realW C ch' t A₀ x h := by
  simp only [realW, witW, zg, hζ, hZ, hZg, hS, hM]

section Defs

variable (pub : SinglePublic) (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cls : ByteZk.Claims) (L : DecodeZkPer.Layout n w S P R) (sc : Fin R → Fp3Model) (D : ℕ)

/-- The top polynomial and the reduced openings of the lower layers, at the record `x`. -/
noncomputable def topOf (wt : WitBG n w P) (r : Rand C₀ WR)
    (x : Rec kOpen mw mo nR q (pubLogMaxHeight pub)) :
    Fp3Model[X] × (Fin R → Fp3Model[X]) :=
  (realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x) (wt x.beta x.gamma).1
      (wt x.beta x.gamma).2 r.1 0 +
    rDeep (decOf (WR := WR) C₀ numAt L x).ζ (decOf (WR := WR) C₀ numAt L x).cR r.2,
   fun k => realW (circOf C₀ (numOfRec numAt) x) (decOf (WR := WR) C₀ numAt L x)
      (wt x.beta x.gamma).1 (wt x.beta x.gamma).2 r.1 k.succ)

/-- The top polynomial and the rolled-in openings read only `ζ`, the weights and `(β, γ, α)` of
the record, which a record of the run challenges and one with fewer folding challenges or no
queries share. -/
theorem topOf_recAt (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal) (betas : Array Ext) :
    topOf (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (q := q) pub C₀ numAt L wt r
        (recAt pub cls c.stark c.sched betas) =
      topOf pub C₀ numAt L wt r (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c) := by
  have hW := fun k => realW_congr
    (C := circOf C₀ (numOfRec numAt) (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c))
    (decOf (WR := WR) C₀ numAt L (recAt (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
      (q := q) pub cls c.stark c.sched betas))
    (decOf (WR := WR) C₀ numAt L (toRec kOpen mw mo nR q (pubLogMaxHeight pub) cls c))
    rfl rfl rfl rfl rfl (witAt wt c).1 (witAt wt c).2 r.1 k
  refine Prod.ext ?_ (funext fun k => hW k.succ)
  exact congrArg (· + _) (hW 0)

end Defs

end Cryptix.CertiFRI.Zk.WholeProofPer
