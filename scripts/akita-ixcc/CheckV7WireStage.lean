import CheckV7Wire

/-!
# Exact transfer with shared APQ2 and physical Merkle labels

The intermediate game accepts the original input arrays, using
the real Merkle byte oracle for both commitment backends and
a separate challenge register. Only the v7 transcript is staged.
The physical challenger in Wire.check is a different experiment.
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

variable (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b)

abbrev Joint := WireHash.Space k.sys b extra

def stage (i : Issue) (H : Joint k b extra → WireHash.Reply) :=
  resolves p i r f k b s (fun pb =>
    WireHash.staged k.sys b extra counts outside H init pb = true)
    (WireHash.publicPart (WireHash.bytes k.sys b extra outside H))

variable {W : Type} (issue : W → Issue) (table : Public.Resolver)

def stageBad (w : W) (H : Joint k b extra → WireHash.Reply) :=
  stage p r f k b s extra outside init counts (issue w) H ∧ ¬ Game.valid p f k s (issue w)

theorem stage_iff (i : Issue) (H : Joint k b extra → WireHash.Reply) :
    stage p r f k b s extra outside init counts i H ↔
      Packed.accepted p r f k b s init counts i
        (WireHash.pulled k.sys b extra H ∘ Sum.inl)
        (WireHash.pulled k.sys b extra H ∘ Sum.inr) := by
  rw [stage,WireHash.public_pulled,Packed.accepted]
  have compare (pb : V7Raw.Body) (checked : FixedKey.check (Profile.capped k.sys) b = true)
      (kept : keep p k b pb) :=
    WireHash.staged_iff k.sys b extra counts outside H init pb
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept.1).1).1 checked
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept.1).1).2
  constructor
  · rintro ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,inner⟩
    exact ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,(compare pb checked kept).mp inner⟩
  · rintro ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,inner⟩
    exact ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,(compare pb checked kept).mpr inner⟩

theorem stage_eq :
    stageBad p r f k b s extra outside init counts issue =
      (fun w H => Packed.failure p r f k b s init counts issue w (WireHash.pulled k.sys b extra H)) := by
  funext w H
  exact propext (and_congr_left' (stage_iff p r f k b s extra outside init counts (issue w) H))

theorem witness_eq :
    (fun w H => WireHash.witness s p.context table (fun u => (issue u).packet) w
      (WireHash.bytes k.sys b extra outside H)) =
    (fun w H => Game.matrix p k b s issue table w (WireHash.pulled k.sys b extra H)) := by
  funext w H
  rw [WireHash.witness,WireHash.public_pulled]
  rfl

variable [Fintype W]

theorem staged_bound (A : Qrom.Prover (Joint k b extra) WireHash.Reply W) (Q : ℕ)
    (assigned : Public.Assigned (allow p) s table)
    (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (cost : Combined.total k.sys b (2*Q) ≤ 2^128) :
    Qrom.probability A Qrom.xor Q (stageBad p r f k b s extra outside init counts issue) ≤
      Qrom.probability A Qrom.xor Q (fun w H =>
        WireHash.witness s p.context table (fun u => (issue u).packet) w
          (WireHash.bytes k.sys b extra outside H)) +
        215/256 * Combined.share k.sys b (2*Q) := by
  rw [stage_eq,witness_eq]
  let x : Combined.Domain k.sys b := .inl WireHash.initial
  refine Qrom.Restriction.transfer (WireHash.embedding k.sys b extra) A Qrom.xor Q
    (Packed.failure p r f k b s init counts issue) (Game.matrix p k b s issue table) _ x ?_
  intro U _ read M
  exact Packed.reduction p r f k b s init counts (issue ∘ read) table Q assigned prepared fixed cost M

end Ix.Cert.Akita.Binding.Direct.Wire
