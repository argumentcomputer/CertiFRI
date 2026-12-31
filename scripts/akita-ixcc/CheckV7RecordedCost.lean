import CheckV7PrefixCertificate
import CryptixProofs.CertiAkita.V7RecordSum
import CryptixProofs.CertiAkita.V7RecoverPort

/-!
# Opening soundness through all physical challenge positions

The remaining terms are the metered matrix experiment and the two
kinds of disagreement with authenticated rows. The single auxiliary
table for the measured bound is selected before the common row
interpretation. No limit on the row probability is needed to prove
the additive reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Recorded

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
  let cap := Recovery.cap k.sys Index.dynamicBounds
  k.sys.circuits.size = 62 → maxWidthBound k.sys 5 = 1264 → k.sys.fri.maxLogArity ≤ 4 →
  cap = 28212552 ∧ WireHash.span k.sys cap = 28212552 ∧
  (∀ n, cap ≤ WireHash.span k.sys n ↔ cap ≤ n) ∧
  (WireHash.span k.sys (cap-1) = 28212551 ∧ ¬cap ≤ WireHash.span k.sys (cap-1)) ∧
  WireHash.width k.sys cap + 1 = 225700954 ∧
  (WireHash.format k.sys cap).keyWidth = 225863287 ∧
  ∀ (B : Processor) (A : WireHash.Strategy k.sys cap),
    Port.cost B A =
      ⟨A.tape.length + B.code.length + 2*B.width + 69119440898,
       2*B.width + 23264178190,A.calls + 100⟩

theorem budget : Budget k := by
  intro nc nw arity
  have port := RecoverPort.dynamic_port k.sys nc nw arity
  exact ⟨RecoverPort.dynamic_cap k.sys nc nw,RecoverPort.dynamic_span k.sys nc nw arity,
    RecoverPort.fits_iff k.sys nc nw arity,RecoverPort.one_short k.sys nc nw arity,
    port.1,port.2.1,RecoverPort.dynamic_cost k.sys nc nw arity⟩

open Recovery (rowScore)

def Information :=
  ∀ (policy : Interpret) (W : Type) [Fintype W] (issue : W → Issue) (table : Public.Resolver) (Q : ℕ)
    (A : Qrom.Prover (WireHash.PhysicalBox k.sys extra) WireHash.Reply W),
    p.cm = Fp128.commit s (table (scope p)) →
    ∃ h, Qrom.probability A Qrom.xor Q (fun w H =>
      Wire.failure p r f k b s issue w (WireHash.extend outside H)) ≤
    Qrom.probability A Qrom.xor Q (fun w H => WireHash.witness s p.context table
      (fun u => (issue u).packet) w (WireHash.extend outside H)) +
      21/256 * Pinned.target Q +
      (MainPrice.total k.sys b Q +
        (rowScore k.sys extra b k.vkDigest64 outside policy (fun u => Game.body? f (issue u)) Q
          (Qrom.InputEquiv.simulator (WireHash.reorder (Profile.capped k.sys) extra).symm A) h +
          RecoverPrice.priced (Profile.schedule k.sys) Q) + 1/2^1402)

def Measured :=
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    ∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
      ∃ h, ∀ policy : Interpret,
        A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
          ε + 21/256 * Pinned.target A.calls +
          (MainPrice.total k.sys b A.calls +
            (rowScore k.sys extra b k.vkDigest64 outside policy (Wire.original f k extra source)
              A.calls A.prover h + RecoverPrice.priced (Profile.schedule k.sys) A.calls) +
              1/2^1402)

theorem prices (c : Recovery.Conditions k.sys extra b) (count : k.sys.fri.numQueries = 187) :
    Information p r f k b s extra outside ∧ Measured p r f k b s extra outside := by
  have h := Prefix.prices p r f k b s extra outside c.one c.prepared c.fixed
    (max_le_iff.mp c.room).1
  constructor
  · intro policy W _ issue table Q A assigned
    obtain ⟨aux,estimate⟩ := h.1 policy W issue table Q A assigned
    let M := Qrom.InputEquiv.simulator (WireHash.reorder (Profile.capped k.sys) extra).symm A
    have step := Recovery.score k.sys extra b k.vkDigest64 outside policy
      (fun u => Game.body? f (issue u)) c count Q M aux
    exact ⟨aux,estimate.trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl step) le_rfl))⟩
  · intro source table B A cap body assigned fit ε paid
    obtain ⟨aux,estimate⟩ := (h.2 source table B A cap body assigned fit).1 ε paid
    refine ⟨aux,fun policy => ?_⟩
    have step := Recovery.score k.sys extra b k.vkDigest64 outside policy
      (Wire.original f k extra source) c count A.calls A.prover aux
    exact (estimate policy).trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl step) le_rfl))

end Ix.Cert.Akita.Binding.Direct.Recorded
