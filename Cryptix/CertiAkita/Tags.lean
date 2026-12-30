/-!
# Reserved Ix proof prefixes

These two-byte discriminators reserve the direct and blinded routes.
Neither route has a production codec or security classification yet.
The local reference codec in `Wire` remains untagged.
-/

namespace Cryptix.CertiAkita

def directPrefix : List UInt8 := [0xF9, 0x0D]
def blindedPrefix : List UInt8 := [0xF9, 0x0E]

/-- Proposed headers for the Ix 0.7 wire epoch. Neither is an Ix 0.6 header. -/
def certiAkitaV7Fp128 : List UInt8 := directPrefix ++ [0x00, 0x07]
def certiAkitaV7Fp128Zk : List UInt8 := blindedPrefix ++ [0x00, 0x07]

theorem distinct_prefixes : directPrefix ≠ blindedPrefix := by decide

end Cryptix.CertiAkita
