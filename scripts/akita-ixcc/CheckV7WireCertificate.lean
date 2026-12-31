import CheckV7WireBounds

/-!
# Checked comparison at one physical BLAKE2b table

The certificate exposes physical execution, the residual inequality
and the conditioned numerical estimate as separate conclusions. Only
the staged and compact comparisons use typed sponge challenge banks.
The last component concerns the actual first extension draw when
the public profile and the dynamic circuit count are present.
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

set_option exponentiation.threshold 2048

def Sampler :=
  ∀ (W : Type) [Fintype W] (A : Qrom.Prover (WireHash.Right k.sys extra) WireHash.Reply W)
    (Q : ℕ), Qrom.probability A Qrom.xor Q (WireHash.abort k.sys extra outside) ≤ 1/2^1402

def Dynamic (pb : V7Raw.Body) :=
  b = Index.dynamicBounds → k.sys.circuits.size = 62 →
    ∀ (H : WireHash.PhysicalBox k.sys extra → WireHash.Reply) (other : WireHash.Table),
      let program := Physical.firstProgram (Profile.capped k.sys) k.vkDigest64 pb
      program.run (WireHash.transcriptPart (WireHash.extend outside H)) =
        program.run (WireHash.transcriptPart (WireHash.extend other H))

def Security (pb : V7Raw.Body) :=
  PhysicalInfo p r f k b s extra outside ∧ PhysicalCost p r f k b s extra outside ∧
  Sampler k extra outside ∧ Dynamic k b extra outside pb ∧
  ∀ init, Intermediate p r f k b s extra outside init ∧
    (b.shards = 1 → Compact p r f k b s init)

theorem security {vk : ByteArray} (key : decodeV7Key vk = some k)
    {pb : V7Raw.Body} (receipt : Profile.Receipt k.sys b k.vkDigest64 (words p) pb)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true) :
    Security p r f k b s extra outside pb := by
  refine ⟨information p r f k b s extra outside,processor p r f k b s extra outside,
    ?_,?_,prices p r f k b s extra outside key receipt.key fixed⟩
  · intro W _ A Q
    exact WireHash.abort_bound k.sys extra outside A Q
  · rintro rfl count H other
    exact WireHash.first_independent k.sys extra count receipt H outside other

theorem accepted_receipt (i : Issue)
    (yes : Admission.verify p b i.vk i.claims i.envelope i.packet = true) :
    ∃ (root : Root) (form : Form) (key : DecodedV7Key) (setup : FirstFold.Setup)
      (pin : Pins) (pb : V7Raw.Body),
      p.route = form.route root ∧ decodeV7Key i.vk = some key ∧
      Fp128.setup? Fp128.seed = some setup ∧ Host p i root form pin ∧
      Game.body? form i = some pb ∧ Profile.Receipt key.sys b key.vkDigest64 (words p) pb ∧
      FixedKey.check (Profile.capped key.sys) b = true ∧
      check p root form key b setup i WireHash.concrete ∧
      (∀ limit outside, Security p root form key b setup limit outside pb) ∧
      ∀ init, Game.Align p root form key b setup init i ∧
        Game.Information p root form key b setup init ∧
        Game.Conditional p root form key b setup init ∧
        (b.shards = 1 → Metered.Bound p root form key b setup init ∧
          Packed.Bound p root form key b setup init) := by
  obtain ⟨root,form,key,setup,pin,pb,route,read,seed,host,body,receipt,fixed,real,estimates⟩ :=
    Packed.accepted_receipt p b i yes
  exact ⟨root,form,key,setup,pin,pb,route,read,seed,host,body,receipt,fixed,
    (concrete ..).mpr real,fun limit fallback =>
      security p root form key b setup limit fallback read receipt fixed,estimates⟩

end Ix.Cert.Akita.Binding.Direct.Wire
