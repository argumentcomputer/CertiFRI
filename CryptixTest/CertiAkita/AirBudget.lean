import Cryptix.CertiAkita.BlindedBudget

/-!
# Integer boundary and domain tests

All allocations in this file are inputs to the arithmetic test only.
They are not security estimates for a commitment or an opening scheme.
-/

namespace CryptixTest.CertiAkita.AirBudget

open Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.AirBudget

#guard disclosed.verifier == 83
#guard strengthened.count publicLimit == 2^64
#guard disclosed.check publicLimit (disclosed.remaining publicLimit)
#guard !disclosed.check publicLimit (disclosed.remaining publicLimit + 1)
#guard !strengthened.check (publicLimit + 1) 0
#guard !(⟨0,0⟩ : AirBudget 253 5).check 0 0
#guard !(⟨0,256⟩ : AirBudget 9 5).check 0 0
#guard (⟨3,5⟩ : AirBudget 9 5).verifier == 86
#guard !(⟨3,5⟩ : AirBudget 9 5).check publicLimit 0
#guard (⟨3,5⟩ : AirBudget 9 5).check (publicLimit - 3) 0
#guard !(⟨0,8⟩ : AirBudget 9 5).checkPair publicLimit (2^64) (2^64) 0
#guard !disclosed.checkPair publicLimit (2^64) (2^64) 0
#guard strengthened.checkPair publicLimit (2^64) (2^64) (2^377)
#guard !strengthened.checkPair publicLimit (2^64) (2^64) (2^378)
#guard !strengthened.checkPair publicLimit (2^64+1) (2^64) 0
#guard !strengthened.checkPair publicLimit 32768 (2^64-1) 0
#guard !strengthened.checkPair publicLimit 32768 (2^64+1) 0
#guard !(⟨0, 0, 0, disclosed.remaining publicLimit + 1⟩ : Disclosure.Limits).fits publicLimit
#guard !Example.budgetOK (publicLimit+1) ⟨0,0,0,0⟩

end CryptixTest.CertiAkita.AirBudget
