import CryptixProofs.CertiAkita.LinkCoinVerifier

/-!
# The three sampler faults on submitted sections

Every event uses the public commitment, the declared nonce and the
reports in one measured packet. The raw oracle and the adversary's
output are shared by all three events.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiWHIR (WhirHashOracle)
open LinkPath (Source Hash)
open WideAir (Public)
open LinkCheck (Packet)

variable (X : Source) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash)

def GoldError :=
  let p := LinkPath.pick A x b
  MixerBad X A x p.seed (goldStream.view H (d0 H p))

def SignError :=
  let p := LinkPath.pick A x b
  SignBad X A x p.seed (signStream.view H (d0 H p))

def ReportError :=
  let p := LinkPath.pick A x b
  After X A x (goldStream.view H) (signStream.view H)
    p.seed (boundKey H p) (postStream.view H (d1 H p))

def SumError :=
  ∃ o t c a, Run H A x b o t c a ∧
    LinkCombined.SumcheckMiss t (LinkPath.matrix X o.pcs.root t)
      (LinkCombined.atWeight t a (probes (signStream.view H) t))

def OpeningError :=
  ∃ o t c, Accept H A x b o t c ∧ LinkPath.OpeningError X o t

def Failure :=
  ∃ o t c, Accept H A x b o t c ∧ ¬LinkPath.Correct X o t

end Cryptix.CertiAkita.LinkCoin
