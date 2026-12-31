import CryptixProofs.CertiAkita.V7RowLogPhysical

/-!
# Original sampled row charges for a common finite log policy

The selector can use the same information as the commitment
interpretation. The conclusion retains the sampled proof's accepted
output and restored frame. Bounding the remaining collision and
missing-query events is separate from this deterministic reduction.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLog

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.Oracle OracleComp MerkleRO
open Cryptix.CertiBlake2b.P3Bridge
open PcsStep (Frame Run)
open WireHash (Table Label Reply merklePart)
open scoped Classical

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open PrefixPrice (physical accepted)
open PcsPart (part Site)
open PinDraw (Pre World)
open WireHash (Right)
open scoped Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

abbrev Selector := Tree → Pre → Finset Query

def interpret (choose : Selector) : PrefixPrice.Interpret :=
  fun T p => com (snapshot (choose T p) T)

abbrev Alternative := Finset Query → Table → Run → Prop

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (fallback : Table) (choose : Selector) {W : Type} (read : W → Option Sponge.Attempt)

def exposure (alt : Alternative) (w : W) (T : World sys extra) :=
  ∃ a hdr π, read w = some a ∧ accepted sys extra b vk fallback a T ∧
    a.batch.preamble.headers[0]? = some hdr ∧ a.batch.proofs[0]? = some π ∧
    let H := physical sys extra fallback T
    let S := choose (merklePart H) a.batch.preamble
    let f := PcsStep.frame (Profile.capped sys) vk a H 0 π
    ∃ ok : f.Shape, f.Restored ok ∧ (Clash S H ∨ alt S H (f.actual ok))

theorem input_part (w : W) (T : World sys extra)
    (hit : part sys extra b vk fallback (interpret choose) read .input w T) :
    exposure sys extra b vk fallback choose read InputOutside w T := by
  obtain ⟨a,hdr,π,ha,passed,_,_,hh,hp,ok,restored,_,_,bad⟩ := hit
  let H := physical sys extra fallback T
  let S := choose (merklePart H) a.batch.preamble
  exact ⟨a,hdr,π,ha,passed,hh,hp,ok,restored,input_physical (S := S) restored bad⟩

theorem fri_part (w : W) (T : World sys extra)
    (hit : part sys extra b vk fallback (interpret choose) read .fri w T) :
    exposure sys extra b vk fallback choose read FriOutside w T := by
  obtain ⟨a,hdr,π,ha,passed,_,_,hh,hp,ok,restored,_,_,bad⟩ := hit
  let H := physical sys extra fallback T
  let S := choose (merklePart H) a.batch.preamble
  exact ⟨a,hdr,π,ha,passed,hh,hp,ok,restored,fri_physical (S := S) restored bad.2⟩

def Limit (alt : Alternative) (Q : ℕ) (ε : ℝ) :=
  ∀ (U : Type) [Fintype U] (attempt : U → Option Sponge.Attempt)
    (A : Qrom.Prover (Right sys extra) Reply U),
    Qrom.probability A Qrom.xor Q (exposure sys extra b vk fallback choose attempt alt) ≤ ε

variable {sys extra b vk fallback choose} {Q : ℕ} {ε : ℝ}

theorem input_limit (bound : Limit sys extra b vk fallback choose InputOutside Q ε) :
    PcsPart.Limit sys extra b vk fallback (interpret choose) Q .input ε := by
  intro U _ attempt A
  exact (OuterAir.Paired.Public.mono A Qrom.xor Q
    (input_part sys extra b vk fallback choose attempt)).trans (bound U attempt A)

theorem fri_limit (bound : Limit sys extra b vk fallback choose FriOutside Q ε) :
    PcsPart.Limit sys extra b vk fallback (interpret choose) Q .fri ε := by
  intro U _ attempt A
  exact (OuterAir.Paired.Public.mono A Qrom.xor Q
    (fri_part sys extra b vk fallback choose attempt)).trans (bound U attempt A)

end Cryptix.CertiAkita.V7.RowLog
