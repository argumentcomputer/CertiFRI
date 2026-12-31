import CryptixProofs.CertiAkita.ReprogramTicket
import CryptixProofs.CertiAkita.ReprogramStrategyScale

/-!
# Uniform challenges to the first response of a measured APQ2 ticket

The remaining 384 bits of each first-batch digest, the eight digests of
the second batch and the final work digest are independent auxiliary
coins. The reversible continuation sees exactly their reconstructed
answer, at the measured key only.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Qrom.Reprogram Quantum.Track

abbrev Rest := Tail × (Fin 9 → Digest64)

def lanes : Answers ≃ Seed × Rest :=
  (Equiv.arrowCongr (finSumFinEquiv (m := 8) (n := 9)).symm
      (Equiv.refl Digest64)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodCongr words (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

theorem first_lanes (h : Answers) : (lanes h).1 = seed h false := rfl

def fill (u : Rest) (c : Seed) : Answers := lanes.symm (c,u)

theorem seed_fill (u : Rest) (c : Seed) : seed (fill u c) false = c := by
  rw [←first_lanes,fill,lanes.apply_symm_apply]

theorem lanes_average (f : Answers → ℝ) :
    avg f = avg fun u : Rest => avg fun c => f (fill u c) := by
  rw [←avg_equiv lanes.symm f,avg_prod,avg_comm]
  rfl

theorem work_lane (u : Rest) (c : Seed) : fill u c 16 = u.2 8 := by
  have h := congrArg (fun p : Seed × Rest => p.2.2 8) (lanes.apply_symm_apply (c,u))
  exact h

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
