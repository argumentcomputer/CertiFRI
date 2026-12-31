import CheckV7PrefixBounds

/-!
# Sufficient physical domain and computation charge for the checked key

The equality of the chosen cap to a fixed numerical value is conditional
on the declared key shape. The one-byte-short assertion concerns this
specific worst-case coverage criterion. All security results continue to
allow a larger address domain.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Prefix

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open scoped Cryptix.CertiAkita.V7.WireHash

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup)
  (extra : ℕ) (outside : WireHash.Table)

set_option exponentiation.threshold 2048

open Meter (Cost)
open Meter.Compile.APQ2 (Processor)
open PrefixPrice (Interpret PcsLimit)

open Cryptix.CertiFRI.Exec.Stark (maxWidthBound)

def Budget :=
  let cap := PrefixChain.cap k.sys Index.dynamicBounds
  k.sys.circuits.size = 62 → maxWidthBound k.sys 5 = 1264 → k.sys.fri.maxLogArity ≤ 4 →
  cap = 6269512 ∧ WireHash.span k.sys cap = 6269512 ∧
  (∀ n, cap ≤ WireHash.span k.sys n ↔ cap ≤ n) ∧
  (WireHash.span k.sys (cap-1) = 6269511 ∧ ¬cap ≤ WireHash.span k.sys (cap-1)) ∧
  WireHash.width k.sys cap + 1 = 50156632 ∧
  (WireHash.format k.sys cap).keyWidth = 50318965 ∧
  ∀ (B : Processor) (A : WireHash.Strategy k.sys cap),
    Port.cost B A =
      ⟨A.tape.length + B.code.length + 2*B.width + 15402878366,
       2*B.width + 5183113024,A.calls + 100⟩

theorem budget : Budget k := by
  intro nc nw arity
  have port := MainPort.dynamic_port k.sys nc nw arity
  exact ⟨MainPort.dynamic_cap k.sys nc nw,MainPort.dynamic_span k.sys nc nw arity,
    MainPort.fits_iff k.sys nc nw arity,MainPort.one_short k.sys nc nw arity,
    port.1,port.2.1,MainPort.dynamic_cost k.sys nc nw arity⟩

def Security :=
  Information p r f k b s extra outside ∧ Measured p r f k b s extra outside ∧
    Dynamic p r f k b s extra outside

variable (one : b.shards = 1) (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (room : PrefixChain.cap k.sys b ≤ WireHash.span k.sys extra)
include one prepared fixed room

theorem security : Security p r f k b s extra outside := by
  obtain ⟨info,meter⟩ := prices p r f k b s extra outside one prepared fixed room
  exact ⟨info,meter,dynamic p r f k b s extra outside one prepared fixed room⟩

end Ix.Cert.Akita.Binding.Direct.Prefix
