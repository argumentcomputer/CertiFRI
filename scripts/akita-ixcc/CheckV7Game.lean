import CheckV7Execution

/-!
# The two-body Route A comparison in the tagged oracle model

Fix the deployment key, public policy, system bounds, APQ2 setup and
sponge seed before the experiment. One measured output chooses the
key bytes, original claims, raw or transparent proof, and APQ2 packet.
The predicates are those of Direct.executed except for the named
oracle instantiations. No hidden opening, compressed Ix proof or
implementation of the inner verifier in APQ2's grid is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Game

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired
open Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64)

abbrev Domain := Combined.Domain k.sys b
abbrev Hash := Combined.Hash k.sys b

def body? (i : Issue) : Option Sponge.Attempt :=
  Decoder.run V7Raw.bodyDecoder (body f i.envelope)

def verifier (i : Issue) (H : Hash k b) :=
  resolves p i r f k b s
    (fun pb => batchPinnedPrunedSpongeAccepts init starkModel (Profile.capped k.sys) true
      (Checked.oracle k.sys b (H ∘ Sum.inr)) pb = true)
    (H ∘ Sum.inl)

def valid (i : Issue) :=
  (∃ a, body? f i = some a ∧ Checked.Good k.sys a) ∧
    ∃ g, Public.Relation s p.context (Public.label i.packet) g

variable {W : Type} (issue : W → Issue) (table : Public.Resolver)

def failure (w : W) (H : Hash k b) :=
  verifier p r f k b s init (issue w) H ∧ ¬ valid p f k s (issue w)

def matrix (w : W) (H : Hash k b) :=
  Public.found s p.context table (fun u => (issue u).packet) w (H ∘ Sum.inl)

theorem cases (w : W) (H : Hash k b) (bad : failure p r f k b s init issue w H) :
    Combined.bad k.sys b init (allow p) s p.context (fun u => (issue u).packet)
      (fun u => body? f (issue u)) w H := by
  obtain ⟨⟨_,_,_,outer,_,_,pb,_,_,read,checks,accepted⟩,missing⟩ := bad
  have fit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks.1).1).2
  refine ⟨pb,read,outer,⟨fit,accepted⟩,?_⟩
  rintro ⟨inner,relation⟩
  exact missing ⟨⟨pb,read,inner⟩,relation⟩

/-- Both fixed system checks are consequences of the guarded program.
The key fixes the same conditions across all proof outputs. -/
theorem checks {i : Issue} {H : Hash k b} (ok : verifier p r f k b s init i H) :
    Profile.prepared k.sys b = true ∧ FixedKey.check (Profile.capped k.sys) b = true := by
  obtain ⟨_,_,key,_,_,_,_,_,_,_,limits,_⟩ := ok
  exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp limits.1).1).1,key⟩

variable [Fintype W] (A : Qrom.Prover (Domain k b) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ)

theorem reduction (assigned : Public.Assigned (allow p) s table)
    (prepared : Profile.prepared k.sys b = true)
    (key : FixedKey.check (Profile.capped k.sys) b = true)
    (limit : Combined.total k.sys b Q ≤ 2^128) :
    Qrom.probability A Qrom.xor Q (failure p r f k b s init issue) ≤
      Qrom.probability A Qrom.xor Q (matrix p k b s issue table) +
        215/256 * Combined.share k.sys b Q := by
  let packet := fun u => (issue u).packet
  let attempt := fun u => body? f (issue u)
  have h := Combined.reduction k.sys b init (allow p) s p.context table packet attempt
    A Q assigned prepared key limit
  exact (Public.mono A Qrom.xor Q (cases p r f k b s init issue)).trans h

theorem at_64 (assigned : Public.Assigned (allow p) s table)
    (prepared : Profile.prepared k.sys b = true)
    (key : FixedKey.check (Profile.capped k.sys) b = true)
    (limit : Combined.total k.sys b Q ≤ 2^64)
    (paid : Qrom.probability A Qrom.xor Q (matrix p k b s issue table) ≤
      41/256 * Combined.share k.sys b Q) :
    Qrom.probability A Qrom.xor Q (failure p r f k b s init issue) ≤ Combined.share k.sys b Q ∧
      Combined.share k.sys b Q ≤ 1/2^128 := by
  have h := Combined.capped k.sys b init (allow p) s p.context table
    (fun u => (issue u).packet) (fun u => body? f (issue u)) A Q assigned prepared key limit paid
  exact ⟨(Public.mono A Qrom.xor Q (cases p r f k b s init issue)).trans h.1,h.2⟩

end Ix.Cert.Akita.Binding.Direct.Game
