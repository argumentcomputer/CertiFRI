import CheckV7PrefixPcs

/-!
# Admission with physical five-draw and opening costs

Every address capacity used by the new comparison is visible in
the statement. In particular the cap itself is sufficient for the
five draws. The proof provides a pointwise comparison at the actual
hash function and separate bounds for fresh oracle experiments.
The two bodies and public claims are still supplied to admission.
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

def Certificate :=
  Security p r f k b s extra outside ∧ Openings p r f k b s extra outside

theorem certificate (one : b.shards = 1) (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (room : PrefixChain.cap k.sys b ≤ WireHash.span k.sys extra) :
    Certificate p r f k b s extra outside :=
  ⟨security p r f k b s extra outside one prepared fixed room,
    openings p r f k b s extra outside one prepared fixed room⟩

theorem accepted_receipt (i : Issue)
    (yes : Admission.verify p b i.vk i.claims i.envelope i.packet = true) :
    ∃ (root : Root) (form : Form) (key : DecodedV7Key) (setup : FirstFold.Setup)
      (pin : Pins) (pb : V7Raw.Body),
      p.route = form.route root ∧ decodeV7Key i.vk = some key ∧
      Fp128.setup? Fp128.seed = some setup ∧ Host p i root form pin ∧
      Game.body? form i = some pb ∧ Profile.Receipt key.sys b key.vkDigest64 (words p) pb ∧
      FixedKey.check (Profile.capped key.sys) b = true ∧
      Wire.check p root form key b setup i WireHash.concrete ∧
      (∀ limit outside, Wire.Security p root form key b setup limit outside pb) ∧
      Budget key ∧
      (b.shards = 1 →
        (∀ outside, Certificate p root form key b setup (PrefixChain.cap key.sys b) outside) ∧
        ∀ extra outside, PrefixChain.cap key.sys b ≤ WireHash.span key.sys extra →
          Certificate p root form key b setup extra outside) ∧
      ∀ init, Game.Align p root form key b setup init i ∧
        Game.Information p root form key b setup init ∧
        Game.Conditional p root form key b setup init ∧
        (b.shards = 1 → Metered.Bound p root form key b setup init ∧
          Packed.Bound p root form key b setup init) := by
  obtain ⟨root,form,key,setup,pin,pb,route,read,seed,host,body,receipt,fixed,actual,wire,old⟩ :=
    Wire.accepted_receipt p b i yes
  refine ⟨root,form,key,setup,pin,pb,route,read,seed,host,body,receipt,fixed,actual,wire,
    budget key,?_,old⟩
  intro one
  have proof := fun n H => certificate p root form key b setup n H one receipt.key fixed
  exact ⟨fun H => proof _ H (le_trans (le_max_right ..) (le_max_right ..)),proof⟩

end Ix.Cert.Akita.Binding.Direct.Prefix
