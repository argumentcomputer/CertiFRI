import CryptixProofs.CertiAkita.V7WireIsolate
import CryptixProofs.CertiAkita.V7PortScript

/-!
# Exact computational premise on the physical byte oracle

A non-APQ2 key is encoded by the initialized 512-bit state, the
length of the message and its bytes with zero padding. The left tag
retains the old APQ2 port. All time, width and ordered log charges
are on this original circuit. The isolated prover appears only in
the remaining information-theoretic inner estimate.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open OuterAir
open Meter (Cost Word)
open Meter.Compile.APQ2 (Processor)

variable (sys : System5) (extra : ℕ)

def span := limit (Profile.capped sys) extra

def width := 512 + (Nat.clog 2 (span sys extra+1) + span sys extra*8)

def encode (x : Right sys extra) : Word (width sys extra) :=
  Fin.append (Index.digest x.val.val.1) (Index.string (span sys extra) x.val.val.2)

theorem encode_injective : Function.Injective (encode sys extra) := by
  intro x y h
  obtain ⟨a,c⟩ := Index.separate h
  exact Subtype.ext (Subtype.ext (Prod.ext (Index.digest_inj a)
    (Index.string_inj x.val.property y.val.property c)))

def port : Right sys extra ↪ Word (width sys extra) :=
  ⟨encode sys extra,encode_injective sys extra⟩

abbrev format := Port.format (port sys extra)
abbrev Strategy := Port.Strategy (Right sys extra) (width sys extra + 1)
abbrev Output := Port.OutputWord (width sys extra + 1)

variable {s : FirstFold.Setup} {ctx : Reply → OuterGkr.Context} {table : Public.Resolver}
    (B : Processor) (body : B.Realizes (Public.extract s ctx table))
    (A : Strategy sys extra)

def implementation (proof : B.Realizes (Public.extract s ctx table)) :=
  Port.lift (port sys extra) B (Public.extract s ctx table) proof (Public.extract_cost s ctx table)

include body

theorem bill : (implementation sys extra B body).cost A = Port.cost B A :=
  Port.measured_cost (port sys extra) B A

variable {cap : Cost} {ε : ℝ}
    (fit : (Port.cost B A).Fits cap)
    (paid : Meter.Matrix.Limit (format sys extra) s cap ε)
include fit paid

theorem matrix :
    Qrom.probability A.prover Qrom.xor A.calls
      (fun w H => Public.found s ctx table Port.frame w (H ∘ Sum.inl)) ≤ ε := by
  have fits : ((implementation sys extra B body).cost A).Fits cap := by rw [bill];exact fit
  have h := Meter.Matrix.script_bound (implementation sys extra B body) A fits paid
  simp only [Sequence.move_run] at h
  exact h

variable (b : BatchBounds) (vk : Digest64) (permit : Public.Statement → Bool)
    (attempt : Output sys extra → Option Sponge.Attempt)
    (outside : Table) (assigned : Public.Assigned permit s table)
include assigned

theorem residual :
    ∃ h : Public.Hash,
    A.probability Qrom.xor (attemptBad sys b vk permit s ctx Port.frame attempt extra outside) ≤
      ε + 21/256 * Pinned.target A.calls + innerScore sys b vk attempt extra outside A.calls A.prover h := by
  obtain ⟨h,le⟩ := isolated sys b vk permit s ctx table Port.frame attempt extra outside
    A.calls A.prover assigned
  exact ⟨h,le.trans (add_le_add (add_le_add (matrix sys extra B body A fit paid) le_rfl) le_rfl)⟩

theorem with_inner {δ : ℝ} (bound : InnerLimit sys b vk extra outside A.calls δ) :
    A.probability Qrom.xor (attemptBad sys b vk permit s ctx Port.frame attempt extra outside) ≤
      ε + 21/256 * Pinned.target A.calls + δ := by
  obtain ⟨h,le⟩ := residual sys extra B body A fit paid b vk permit attempt outside assigned
  exact le.trans (add_le_add le_rfl (apply_limit sys b vk attempt extra outside A.calls A.prover bound h))

end Cryptix.CertiAkita.V7.WireHash
