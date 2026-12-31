import CheckWorkloadMeter
import CheckV7BudgetTest

/-!
# Checked workload examples using the Ix two-circuit key

The preamble uses one shard, two active circuits, heights 32 and 4,
one eighteen-word claim, and no outgoing messages. The bound allows
2^30 trace rows and 2^29 lookup rows. These are workload checks.
The prefix is not a full STARK proof or an endorsed aggregation key.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct.Workload

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.P3.Wire (encU64)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open Ix.Cert.MultiStark.StarkKey (sampleValidV7FullVk)
open V7Key (fixtureBounds)

def preamble : ByteArray :=
  ⟨(encU64 1 ++ encU64 2 ++ [1,1] ++ encU64 1 ++ List.replicate 64 0 ++
      encU64 2 ++ [5,2] ++ encU64 1 ++ encU64 18 ++ List.replicate 144 0 ++ encU64 0).toArray⟩

def wideKey := (sampleValidV7FullVk.set! 70 4).set! 78 142
def epKey := (wideKey.set! 76 3).set! 78 136

def fixture (vk : ByteArray) (b : BatchBounds) (queries : ℕ) : Bool :=
  (decodeV7Key vk).any fun k =>
    k.sys.fri.numQueries == queries && FixedKey.check (Profile.capped k.sys) b &&
      Prefix.check k.sys b preamble

theorem inner_ready : fixture sampleValidV7FullVk fixtureBounds 187 = true := by decide +kernel
theorem wide_ready : fixture wideKey fixtureBounds 142 = true := by decide +kernel
theorem ep_ready : fixture epKey fixtureBounds 136 = true := by decide +kernel

def loose : BatchBounds := {fixtureBounds with shards := 2^32}

theorem loose_ready : fixture sampleValidV7FullVk loose 187 = true := by decide +kernel

end Ix.Cert.Akita.Binding.Direct.Workload
