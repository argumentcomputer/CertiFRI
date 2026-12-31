import CheckV7PackedCertificate
import CryptixProofs.CertiAkita.V7NarrowMeter

/-!
# Restrict the consecutive-word game to supported addresses

The preamble guard supplies batch coverage even when the measured
issue was chosen adaptively. Single-digest support therefore makes
every completion outside that domain equivalent. The computational
estimate runs the original smaller circuit and the tagged processor.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Reduced

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open scoped Cryptix.CertiAkita.V7.Narrow
open Meter (Cost)
open Meter.Compile.APQ2 (Processor)

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64)

variable (counts : Packed.Layout k b)

theorem completion (i : Issue) (H : Game.Hash k b) :
    let test := fun T : Game.Hash k b =>
      Packed.accepted p r f k b s init counts i (T ∘ Sum.inl) (T ∘ Sum.inr)
    test (Narrow.expand k.sys b (H ∘ Narrow.embedding k.sys b)) ↔ test H := by
  have compare (pb : V7Raw.Body) (checked : FixedKey.check (Profile.capped k.sys) b = true)
      (kept : keep p k b pb) :=
    Narrow.packed k.sys b init (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept.1).1).1
      checked counts H pb (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept.1).1).2
  intro test
  constructor
  · rintro ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,yes⟩
    exact ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,(compare pb checked kept).symm.trans yes⟩
  · rintro ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,yes⟩
    exact ⟨len,key,checked,outer,pin,a,pb,host,gates,body,kept,(compare pb checked kept).trans yes⟩

variable {W : Type} [Fintype W] (issue : W → Issue) (table : Public.Resolver)

def failure (w : W) (H : Narrow.Hash k.sys b) :=
  Packed.failure p r f k b s init counts issue w (Narrow.expand k.sys b H)

attribute [local irreducible] Qrom.probability Public.found

theorem estimate (A : Qrom.Prover (Narrow.Domain k.sys b) Checked.D W) (Q : ℕ)
    (assigned : Public.Assigned (allow p) s table)
    (prepared : Profile.prepared k.sys b = true)
    (checked : FixedKey.check (Profile.capped k.sys) b = true)
    (cost : Combined.total k.sys b (2*Q) ≤ 2^128) :
    Qrom.probability A Qrom.xor Q (failure p r f k b s init counts issue) ≤
      Qrom.probability A Qrom.xor Q (fun w H =>
        Public.found s p.context table (fun u => (issue u).packet) w (H ∘ Sum.inl)) +
      215/256 * Combined.share k.sys b (2*Q) := by
  let M := Qrom.InputEmbed.simulator (Narrow.embedding k.sys b) A
  have left := Narrow.probability_eq k.sys b A Q (Packed.failure p r f k b s init counts issue)
    (fun w T => and_congr_left' (completion p r f k b s init counts (issue w) T))
  have right := Narrow.probability_eq k.sys b A Q (Game.matrix p k b s issue table)
    (fun w T => Iff.rfl)
  have h := Packed.reduction p r f k b s init counts issue table Q assigned prepared checked cost M
  unfold M at h
  rw [← right,← left] at h
  exact h

theorem measured (source : Narrow.Output k.sys b → Issue) (B : Processor)
    (A : Narrow.Strategy k.sys b) {vk : ByteArray} (key : decodeV7Key vk = some k)
    (one : b.shards = 1) (prepared : Profile.prepared k.sys b = true)
    (checked : FixedKey.check (Profile.capped k.sys) b = true)
    (body : B.Realizes (Public.extract s p.context table))
    (assigned : p.cm = Fp128.commit s (table (scope p)))
    {cap : Cost} (fit : (Port.cost B A).Fits cap)
    (calls : A.calls ≤ Workload.available k.sys b / 2)
    (paid : Meter.Matrix.Limit (Narrow.format k.sys b) s cap
      (41/256 * Combined.share k.sys b (2*A.calls))) :
    A.probability Qrom.xor (failure p r f k b s init counts (Metered.output source)) ≤
      Combined.share k.sys b (2*A.calls) ∧ Combined.share k.sys b (2*A.calls) ≤ 1/2^128 := by
  have bound := (Packed.limit_iff k b key one A.calls).mpr calls
  have h := estimate p r f k b s init counts (Metered.output source) table A.prover A.calls
    ((Workload.assigned_iff ..).mpr assigned) prepared checked (bound.trans (by decide))
  have adv := Narrow.witness_bound k.sys b B body A fit paid
  have small : Combined.share k.sys b (2*A.calls) ≤ 1/2^128 := by
    have real : (Combined.total k.sys b (2*A.calls) : ℝ) ≤ 2^64 := by exact_mod_cast bound
    change ((Combined.total k.sys b (2*A.calls) : ℝ)/2^128)^2 ≤ _
    calc
      _ ≤ ((2:ℝ)^64/2^128)^2 := by gcongr
      _ = _ := by norm_num
  exact ⟨h.trans ((add_le_add adv le_rfl).trans_eq (by ring)),small⟩

end Ix.Cert.Akita.Binding.Direct.Reduced
