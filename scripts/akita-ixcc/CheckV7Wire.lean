import CheckV7PackedCertificate
import CryptixProofs.CertiAkita.V7WirePrice
import CryptixProofs.CertiAkita.V7WireHybrid

/-!
# The physical oracle at the verified Ix admission boundary

The same initialized BLAKE2b table supplies the APQ2 Fiat-Shamir
queries, both v7 Merkle backends and the stateful batch challenger.
Key authorization and the original claim bytes remain host checks
with their actual fixed hashes. No oracle is sampled in those checks.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Wire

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

def check (i : Issue) (H : WireHash.Table) :=
  resolves p i r f k b s
    (fun pb => WireHash.execute (Profile.capped k.sys) k.vkDigest64 pb H = true)
    (WireHash.publicPart H)

theorem concrete (i : Issue) :
    check p r f k b s i WireHash.concrete ↔
      resolves p i r f k b s (native k) Family.concrete := by
  simp only [check,WireHash.public_eq,WireHash.execute_concrete]
  rfl

theorem verified (i : Issue) :
    Admission.verify p b i.vk i.claims i.envelope i.packet = true ↔
      ∃ (root : Root) (form : Form) (key : DecodedV7Key) (setup : FirstFold.Setup),
        p.route = form.route root ∧ Fp128.setup? Fp128.seed = some setup ∧
        check p root form key b setup i WireHash.concrete := by
  simp only [concrete,executed]

variable {W : Type} (issue : W → Issue) (table : Public.Resolver)

def failure (w : W) (H : WireHash.Table) :=
  check p r f k b s (issue w) H ∧ ¬ Game.valid p f k s (issue w)

theorem subset (w : W) (H : WireHash.Table) (bad : failure p r f k b s issue w H) :
    WireHash.failure k.sys b k.vkDigest64 (allow p) s p.context (fun u => (issue u).packet)
      (fun u => Game.body? f (issue u)) w H := by
  obtain ⟨⟨_,_,_,outer,_,_,pb,_,_,read,kept,accepted⟩,invalid⟩ := bad
  have fit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept.1).1).2
  exact ⟨pb,read,outer,fit,accepted,fun h => invalid ⟨⟨pb,read,h.1⟩,h.2⟩⟩

variable [Fintype W]

/-- No assumption on the physical STARK failure probability is used. -/
theorem full (Q : ℕ) (A : Qrom.Prover (WireHash.PhysicalBox k.sys extra) WireHash.Reply W)
    (assigned : Public.Assigned (allow p) s table) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      failure p r f k b s issue w (WireHash.extend outside H)) ≤
    Qrom.probability A Qrom.xor Q (fun w H => WireHash.witness s p.context table
      (fun u => (issue u).packet) w (WireHash.extend outside H)) +
    21/256 * Pinned.target Q +
    Qrom.probability A Qrom.xor Q (fun w H =>
      WireHash.missing k.sys b k.vkDigest64 (fun u => Game.body? f (issue u)) w
        (WireHash.extend outside H)) :=
  (Public.mono A Qrom.xor Q (fun w H => subset p r f k b s issue w (WireHash.extend outside H))).trans
    (WireHash.full_bytes k.sys b k.vkDigest64 (allow p) s p.context table
      (fun u => (issue u).packet) (fun u => Game.body? f (issue u)) extra outside Q A assigned)

def tagged (w : W) (H : WireHash.Domain k.sys extra → WireHash.Reply) :=
  failure p r f k b s issue w (WireHash.oracle (Profile.capped k.sys) extra outside H)

theorem basis (A : Qrom.Prover (WireHash.PhysicalBox k.sys extra) WireHash.Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      failure p r f k b s issue w (WireHash.extend outside H)) =
    Qrom.probability (Qrom.InputEquiv.simulator
      (WireHash.reorder (Profile.capped k.sys) extra).symm A) Qrom.xor Q
      (tagged p r f k b s extra outside issue) :=
  WireHash.probability_eq (Profile.capped k.sys) extra outside A Q (failure p r f k b s issue)

end Ix.Cert.Akita.Binding.Direct.Wire
