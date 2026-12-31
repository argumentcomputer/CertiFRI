import CheckWorkloadMeter
import CryptixProofs.CertiAkita.V7PortBound

/-!
# The metered packet implementation at the guarded Ix boundary

The side information in the measured word may select the candidate
input arrays. The frame always comes from the measured packet bits.
Any fixed output decoder is permitted in the security event. The
postprocessor reads no side information and uses the original APQ2
byte processor with its actual instructions.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Metered

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open Meter (Word Cost)
open Meter.Compile.APQ2 (Processor)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

def output {j : ℕ} (issue : Port.OutputWord j → Issue) (w : Port.OutputWord j) : Issue :=
  {issue w with packet := Port.frame w}

def Bound (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
    (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) :=
  ∀ (z : ℕ) (inner : Checked.Index k.sys b ↪ Word z)
    (issue : Port.OutputWord (z+1) → Issue) (table : Public.Resolver)
    (B : Processor) (A : Port.Strategy (Checked.Index k.sys b) (z+1)) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    A.calls ≤ Workload.available k.sys b →
    Meter.Matrix.Limit (Port.format inner) s cap (41/256 * Combined.share k.sys b A.calls) →
    A.probability Qrom.xor (Game.failure p r f k b s init (output issue)) ≤
      Combined.share k.sys b A.calls ∧ Combined.share k.sys b A.calls ≤ 1/2^128

theorem of_checked (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
    (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) {vk : ByteArray}
    (key : decodeV7Key vk = some k) (single : b.shards = 1)
    (h : Game.Conditional p r f k b s init) : Bound p r f k b s init := by
  intro z inner issue table B A cap body assigned fits enough paid
  let M := Port.realized inner B body
  have price : (M.cost A).Fits cap := by
    rw [show M.cost A = Port.cost B A from Port.charged_cost inner B body A]
    exact fits
  have range := (Workload.metered_limit (issue := output issue) M A key single).mpr enough
  exact h _ (output issue) table (Port.format inner) A M cap
    ((Workload.assigned_iff ..).mpr assigned) price range paid

theorem accepted (p : Policy) (b : BatchBounds) (i : Issue)
    (yes : Admission.verify p b i.vk i.claims i.envelope i.packet = true)
    (single : b.shards = 1) :
    ∃ (r : Root) (f : Form) (k : DecodedV7Key) (s : FirstFold.Setup),
      p.route = f.route r ∧ decodeV7Key i.vk = some k ∧
      Fp128.setup? Fp128.seed = some s ∧
      resolves p i r f k b s (native k) Family.concrete ∧
      ∀ init, Game.Align p r f k b s init i ∧ Bound p r f k b s init := by
  obtain ⟨r,f,k,s,_,_,route,key,seed,_,_,_,_,real,all⟩ := Game.accepted p b i yes
  exact ⟨r,f,k,s,route,key,seed,real,fun init =>
    ⟨(all init).1,of_checked p r f k b s init key single (all init).2.2⟩⟩

end Ix.Cert.Akita.Binding.Direct.Metered
