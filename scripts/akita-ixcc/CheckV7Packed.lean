import CheckV7Certificate
import CryptixProofs.CertiAkita.V7DuplexReplay

/-!
# Joint comparison on contiguous v7 squeeze lanes

The per-address layout is fixed before the oracle is drawn. Every
bounded key receives its own bank. Within a bank the field sampler
proceeds at its real variable stride. The statement covers no aliasing
between distinct logical requests.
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
open Qrom.ResponseEquiv
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64)

abbrev Layout := Sponge.X (Profile.capped k.sys) b → ℕ

variable (counts : Layout k b) {W : Type} (issue : W → Issue)

def accepted (i : Issue) (H : Public.Hash) (G : Combined.Inner k.sys b) :=
  resolves p i r f k b s (fun pb =>
    batchPinnedPrunedSpongeAccepts init starkModel (Profile.capped k.sys) true
      (V7Duplex.Pack.source counts (toP3Digest ∘ G)) pb = true) H

def failure (w : W) (H : Game.Hash k b) :=
  accepted p r f k b s init counts (issue w) (H ∘ Sum.inl) (H ∘ Sum.inr) ∧
    ¬ Game.valid p f k s (issue w)

def missing (w : W) (G : Combined.Inner k.sys b) :=
  Sponge.forged (Profile.capped k.sys) b init
    ((Game.body? f (issue w)).getD Checked.empty) (V7Duplex.Pack.blocks counts (toP3Digest ∘ G))

theorem split (w : W) (H : Public.Hash) (G : Combined.Inner k.sys b)
    (bad : failure p r f k b s init counts issue w (Sum.elim H G)) :
    Public.unsound (allow p) s p.context (fun x => (issue x).packet) w H ∨
    missing f k b init counts issue w G := by
  obtain ⟨⟨_,_,_,outer,_,_,pb,_,_,read,checks,yes⟩,invalid⟩ := bad
  by_cases good : Checked.Good k.sys pb
  · exact .inl ⟨outer,fun relation => invalid ⟨⟨pb,read,good⟩,relation⟩⟩
  · refine .inr ?_
    have fit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks.1).1).2
    change Game.body? f (issue w) = some pb at read
    rw [missing,read,Option.getD_some]
    exact ⟨yes,Checked.coverage k.sys b pb fit,good⟩

variable [Fintype W] (A : Qrom.Prover (Checked.Index k.sys b) Cryptix.CertiBlake2b.Digest64 W)
    (Q : ℕ)

theorem individual (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (limit : 2*Q+1+Checked.usage k.sys b ≤ 2^128) :
    Qrom.probability A Qrom.xor Q (missing f k b init counts issue) ≤
      194/256 * (((2*Q+Checked.usage k.sys b+1:ℕ):ℝ)/2^128)^2 := by
  obtain ⟨ad,_,budget⟩ := (Profile.prepared_iff ..).mp prepared
  let read := fun w => (Game.body? f (issue w)).getD Checked.empty
  let event := fun w G => Sponge.forged (Profile.capped k.sys) b init (read w)
    (V7Duplex.Pack.blocks counts G)
  have transfer := digest_eq A Q event
  exact transfer.trans_le (V7Duplex.Pack.scalar_bound counts init read Q (Checked.usage k.sys b)
    ad le_rfl budget fixed le_rfl limit (simulator digest A) p3Xor)

end Ix.Cert.Akita.Binding.Direct.Packed
