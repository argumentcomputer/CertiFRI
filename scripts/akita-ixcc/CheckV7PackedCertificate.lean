import CheckV7PackedMeter

/-!
# One accepted Ix input and three estimates for fresh fixed-key games

Retain the original verifier checks, bounds and pointwise transcript
alternative. For a single declared shard, also give both costed forms.
The natural-stride form pays twice the adversary's query count in the
information budget. Neither model identifies physical shared addresses.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Packed

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined


theorem accepted_receipt (p : Policy) (b : BatchBounds) (i : Issue)
    (yes : Admission.verify p b i.vk i.claims i.envelope i.packet = true) :
    ∃ (r : Root) (f : Form) (k : DecodedV7Key) (s : FirstFold.Setup)
      (pin : Pins) (pb : V7Raw.Body),
      p.route = f.route r ∧ decodeV7Key i.vk = some k ∧
      Fp128.setup? Fp128.seed = some s ∧ Host p i r f pin ∧
      Game.body? f i = some pb ∧ Profile.Receipt k.sys b k.vkDigest64 (words p) pb ∧
      FixedKey.check (Profile.capped k.sys) b = true ∧
      resolves p i r f k b s (native k) Family.concrete ∧
      ∀ init, Game.Align p r f k b s init i ∧ Game.Information p r f k b s init ∧
        Game.Conditional p r f k b s init ∧
        (b.shards = 1 → Metered.Bound p r f k b s init ∧ Bound p r f k b s init) := by
  obtain ⟨r,f,k,s,pin,pb,route,key,seed,host,read,receipt,fixed,real,all⟩ :=
    Game.accepted p b i yes
  refine ⟨r,f,k,s,pin,pb,route,key,seed,host,read,receipt,fixed,real,?_⟩
  intro init
  obtain ⟨align,information,conditional⟩ := all init
  exact ⟨align,information,conditional,fun one =>
    ⟨Metered.of_checked p r f k b s init key one conditional,
      estimate p r f k b s init key one receipt.key fixed⟩⟩

end Ix.Cert.Akita.Binding.Direct.Packed
