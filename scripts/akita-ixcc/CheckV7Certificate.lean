import CheckV7Game
import CryptixProofs.CertiAkita.V7Meter

/-!
# The checked two-body comparison and its exact security boundary

An accepting Ix execution authenticates a key and original claim,
selects a canonical batch, and checks the complete outer packet. For
that fixed key the conclusion contains a fresh tagged-oracle experiment
and its matrix script. A separate pointwise statement identifies the
physical challenger alignment obligation. It is not a statistical
identification of the buffered transcript with independent block tapes.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Game

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open Meter (Word Circuit Format Realization Cost)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup) (init : Digest64)

abbrev portGame (n : ℕ) :=
  Meter.Format (Domain k b) Cryptix.CertiBlake2b.Digest64 (Word n)
    (Option Pinned.MatrixWitness.Witness)

def Information :=
  ∀ (W : Type) [Fintype W] (issue : W → Issue)
    (A : Qrom.Prover (Domain k b) Cryptix.CertiBlake2b.Digest64 W)
    (Q : ℕ) (table : Public.Resolver),
    Public.Assigned (allow p) s table → Combined.total k.sys b Q ≤ 2^128 →
      Qrom.probability A Qrom.xor Q (failure p r f k b s init issue) ≤
        Qrom.probability A Qrom.xor Q (matrix p k b s issue table) +
          215/256 * Combined.share k.sys b Q

def Conditional :=
  ∀ (n : ℕ) (issue : Word n → Issue) (table : Public.Resolver)
    (port : portGame k b n)
    (A : Circuit (Domain k b) Cryptix.CertiBlake2b.Digest64 (Word n))
    (M : Realization port (fun w => (issue w).packet)
      (Combined.extractor k.sys b s p.context table) 100) (cap : Cost),
    Public.Assigned (allow p) s table →
    (M.cost A).Fits cap →
    (M.cost A).calls + Checked.usage k.sys b + 1 ≤ 2^64 →
    Meter.Matrix.Limit port s cap (41/256 * Combined.share k.sys b A.calls) →
    A.probability Qrom.xor (failure p r f k b s init issue) ≤
      Combined.share k.sys b A.calls ∧ Combined.share k.sys b A.calls ≤ 1/2^128

theorem estimates (pre : Profile.prepared k.sys b = true)
    (system : FixedKey.check (Profile.capped k.sys) b = true) :
    Information p r f k b s init ∧ Conditional p r f k b s init := by
  constructor
  · intro W _ issue A Q table assigned limit
    exact reduction p r f k b s init issue table A Q assigned pre system limit
  · intro n issue table port A M cap assigned fit limit paid
    have capQ := (Combined.calls_eq M A).symm.le.trans limit
    exact at_64 p r f k b s init issue table A.prover A.calls assigned pre system
      capQ (Combined.script_limit M A fit paid)

def Align (i : Issue) :=
  ∀ (slots : ℕ) (challenge : V7Duplex.Challenge slots),
    (∃ a, body? f i = some a ∧ V7Duplex.Mismatch init challenge
      (Profile.capped k.sys) k.vkDigest64 a) ∨
    resolves p i r f k b s (fun pb =>
      batchPinnedPrunedSpongeAccepts init starkModel (Profile.capped k.sys)
        true (V7Duplex.oracle challenge) pb = true) Family.concrete

theorem alignment (i : Issue)
    (ok : resolves p i r f k b s (native k) Family.concrete) :
    Align p r f k b s init i := by
  intro slots challenge
  obtain ⟨short,key,fixed,outer,pin,w,pb,host,gates,read,kept,accepted⟩ := ok
  by_cases bad : V7Duplex.Mismatch init challenge (Profile.capped k.sys) k.vkDigest64 pb
  · exact .inl ⟨pb,read,bad⟩
  · refine .inr ⟨short,key,fixed,outer,pin,w,pb,host,gates,read,kept,?_⟩
    have eq := V7Duplex.batch_withMerkle init challenge
      (Profile.capped k.sys) k.vkDigest64 pb bad
    exact eq.symm.trans accepted

theorem accepted (i : Issue) (yes : Admission.verify p b i.vk i.claims i.envelope i.packet = true) :
    ∃ (root : Root) (form : Form) (key : DecodedV7Key) (setup : FirstFold.Setup)
      (pin : Pins) (pb : V7Raw.Body),
      p.route = form.route root ∧ decodeV7Key i.vk = some key ∧
      Fp128.setup? Fp128.seed = some setup ∧ Host p i root form pin ∧
      body? form i = some pb ∧
      Profile.Receipt key.sys b key.vkDigest64 (words p) pb ∧
      FixedKey.check (Profile.capped key.sys) b = true ∧
      resolves p i root form key b setup (native key) Family.concrete ∧
      ∀ initial : Digest64, Align p root form key b setup initial i ∧
        Information p root form key b setup initial ∧ Conditional p root form key b setup initial := by
  obtain ⟨root,form,key,setup,route,seed,real⟩ := (executed p i b).mp yes
  obtain ⟨_,pin,k',_,pb,decode,host,_,checked,_,_,bodyRead,_,_,receipt⟩ :=
    Direct.receipt p i root form b route yes
  cases Option.some.inj (real.2.1.symm.trans decode)
  refine ⟨root,form,key,setup,pin,pb,route,real.2.1,seed,host,bodyRead,receipt,checked,real,?_⟩
  intro initial
  exact ⟨alignment p root form key b setup initial i real,
    estimates p root form key b setup initial receipt.key checked⟩

end Ix.Cert.Akita.Binding.Direct.Game
