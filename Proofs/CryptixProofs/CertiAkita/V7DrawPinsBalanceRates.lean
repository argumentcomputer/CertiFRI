import CryptixProofs.CertiAkita.V7DrawPinsBalance
import CryptixProofs.CertiAkita.V7PinPrice

/-!
# Lookup rates after a successful stage-one pin

The public cap and actual lookup row coverage determine the two
numerators. Neither estimate restricts the chosen matrix of committed
rows, the supplied pin values or the first lookup challenge.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open Oracle (FractionLE)

variable {sys : System5} {b : BatchBounds} {pre : DrawLabel.Pre}
    {com : Rows} {θ : ℝ} {z : Fp5Model}
    (valid : PinDraw.Valid sys b pre)
    (good : ¬ PinFailBatch starkModel (Profile.capped sys) com θ pre z)
    (p : Pins)

include valid good

theorem beta_rate :
    FractionLE (PinBetaFail starkModel (Profile.capped sys) com θ pre z
      (batchPinVals starkModel p)) (PinPrice.betaRate b) :=
  fractionLE_pinBetaFail good _ (length_batchItemsJ_le_rows valid.sizes valid.rows)

theorem gamma_rate (β : Fp5Model) :
    FractionLE (PinGammaFail starkModel (Profile.capped sys) com θ pre z
      (batchPinVals starkModel p) β) (PinPrice.gammaRate sys b) :=
  fractionLE_pinGammaFail good _ (length_batchItemsJ_le_rows valid.sizes valid.rows)
    (length_args_batchItemsJ_le valid.sizes) β

theorem rates (prepared : Profile.prepared sys b = true) :
    FractionLE (PinBetaFail starkModel (Profile.capped sys) com θ pre z
      (batchPinVals starkModel p)) allowance ∧
    ∀ β, FractionLE (PinGammaFail starkModel (Profile.capped sys) com θ pre z
      (batchPinVals starkModel p) β) allowance := by
  obtain ⟨_,hb,hg⟩ := PinPrice.rates prepared
  exact ⟨(beta_rate valid good p).mono_right hb,
    fun β => (gamma_rate valid good p β).mono_right hg⟩

theorem doomed_beta :
    FractionLE (fun β => ¬PinnedDoomed starkModel (Profile.capped sys) com θ pre
      (batchPinVals starkModel p) [z,β]) (PinPrice.betaRate b) :=
  (beta_rate valid good p).mono_left fun _ bad => by
    by_contra ok
    exact bad ⟨good,ok⟩

theorem doomed_gamma {β : Fp5Model}
    (first : ¬PinBetaFail starkModel (Profile.capped sys) com θ pre z
      (batchPinVals starkModel p) β) :
    FractionLE (fun γ => ¬PinnedDoomed starkModel (Profile.capped sys) com θ pre
      (batchPinVals starkModel p) [z,β,γ]) (PinPrice.gammaRate sys b) :=
  (gamma_rate valid good p β).mono_left fun _ bad => by
    by_contra ok
    exact bad ⟨good,first,ok⟩

end Cryptix.CertiAkita.V7.DrawPins
