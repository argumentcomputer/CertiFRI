import CheckV7RecordedBounds

/-!
# Physical opening costs for the six-input admission verifier

The verifier uses both submitted proof bodies. Acceptance identifies
the exact key and statement. Its one-shard 187-query security reduction
records each challenge against all measured opening depths and keeps
authenticated-row agreement and matrix advantage explicit.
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
      (b.shards = 1 → key.sys.fri.numQueries = 187 →
        (∀ outside, Certificate p root form key b setup (Recovery.cap key.sys b) outside) ∧
        ∀ extra outside, Recovery.cap key.sys b ≤ WireHash.span key.sys extra →
          Certificate p root form key b setup extra outside) ∧
      Prefix.Budget key ∧
      (b.shards = 1 →
        (∀ outside, Prefix.Certificate p root form key b setup (PrefixChain.cap key.sys b) outside) ∧
        ∀ extra outside, PrefixChain.cap key.sys b ≤ WireHash.span key.sys extra →
          Prefix.Certificate p root form key b setup extra outside) ∧
      ∀ init, Game.Align p root form key b setup init i ∧
        Game.Information p root form key b setup init ∧
        Game.Conditional p root form key b setup init ∧
        (b.shards = 1 → Metered.Bound p root form key b setup init ∧
          Packed.Bound p root form key b setup init) := by
  obtain ⟨root,form,key,setup,pin,pb,route,read,seed,host,body,receipt,fixed,actual,wire,
    prefixSize,proofs,old⟩ := Prefix.accepted_receipt p b i yes
  refine ⟨root,form,key,setup,pin,pb,route,read,seed,host,body,receipt,fixed,actual,wire,
    budget key,?_,prefixSize,proofs,old⟩
  intro one count
  have proof := fun n H room =>
    certificate p root form key b setup n H ⟨one,receipt.key,fixed,room⟩ count
  exact ⟨fun H => proof _ H (le_trans (le_max_right ..) (le_max_right ..)),proof⟩

end Ix.Cert.Akita.Binding.Direct.Recorded
