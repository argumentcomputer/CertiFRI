import Cryptix.CertiAkita.QuadSuccessorPlan

/-! Segment boundaries and alphabet checks for the private first fold. -/

set_option autoImplicit false
namespace CryptixTest.CertiAkita.QuadSuccessor

open Cryptix.CertiAkita.QuadSuccessor
open Cryptix.CertiAkita.QuadRoot (Profile)
open Cryptix.CertiAkita.QuadField (F)

#guard (eStart .nv30, tStart .nv30, binaryStart .nv30, active .nv30, dimension .nv30) ==
  (25165824, 29360128, 37748736, 37822464, 26)
#guard (eStart .nv32, tStart .nv32, binaryStart .nv32, active .nv32, dimension .nv32) ==
  (50331648, 58720256, 75497472, 75571200, 27)
#guard (read? .nv30 #[]).isNone
#guard (read? .nv32 #[0,0,-1]).isNone
#guard Next.positions .nv30 == 256 && Next.positions .nv32 == 512
#guard (Next.commit? #[] .nv30 #[]).isNone
#guard Plan.length .nv30 6 22 == 85008384 && Plan.required .nv30 22 == 23068672
#guard Plan.length .nv32 6 22 == 169943040 && Plan.required .nv32 22 == 46137344
#guard (Cryptix.CertiAkita.QuadSetup.derive? (Plan.required .nv32 22)).isNone
#guard (#[0,1,-1,32767,-32768] : Array F).all balanced
#guard !(balanced 32768) && !(balanced (-32769))
#guard negativeBit 0 && negativeBit (-1) && !(negativeBit 1) && !(negativeBit (-2))
#guard (limb (⟨7,by decide⟩ : Fin 8) 2).val == 23

private def small : Columns 3 2 := fun j k => Fin.ofNat _ (j.val*10+k.val)

#guard flatten small == #[0,1,2,10,11,12]
#guard load (#[6,7] ++ flatten small) 2 (1 : Fin 2) (2 : Fin 3) == 12
#guard pad .nv30 #[1,2,3] 2 == 3
#guard pad .nv32 #[1,2,3] ⟨75571200,by decide⟩ == 0

end CryptixTest.CertiAkita.QuadSuccessor
