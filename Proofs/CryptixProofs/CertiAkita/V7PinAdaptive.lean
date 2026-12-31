import CryptixProofs.CertiAkita.V7PinSample

/-!
# Rare predicates of the first sampled physical field

A predicate can read the decoded preamble and all oracle values outside
the addressed parent and counter set. The parent and field are linked
in a single standard quantum experiment. The prover selects the
attempt after making its queries. Only the linked database proof uses
a vector oracle, and the bound is stated on the original scalar prover.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PinDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle (FractionLE Balanced)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) (P : Side sys extra → Pre → Fp5Model → Prop)

def parsed (G : Side sys extra) (m : Parent sys extra) (x : Fp5Model) : Prop :=
  ∃ pre, DrawLabel.readKey? (Profile.capped sys) vk (absorption sys extra m) = some pre ∧
    Valid sys b pre ∧ P G pre x

def test (G : Side sys extra) (m : Parent sys extra) (v : Linked.Stream 40) : Prop :=
  ∃ x, OpeningDraw.read41 (toP3Digest ∘ v) = some x ∧ parsed sys extra b vk P G m x

variable {ε : ℝ} (pos : 0 ≤ ε)
  (rare : ∀ G pre, Valid sys b pre → FractionLE (P G pre) ε)

include pos rare in
theorem parse_rate (G : Side sys extra) (m : Parent sys extra) :
    FractionLE (parsed sys extra b vk P G m) ε := by
  by_cases ok : ∃ pre, DrawLabel.readKey? (Profile.capped sys) vk (absorption sys extra m) =
      some pre ∧ Valid sys b pre
  · obtain ⟨pre,h,valid⟩ := ok
    refine (rare G pre valid).mono_left ?_
    rintro x ⟨p,hp,_,yes⟩
    cases Option.some.inj (hp.symm.trans h)
    exact yes
  · refine (FractionLE.false.mono_right pos).mono_left ?_
    rintro x ⟨pre,hp,valid,_⟩
    exact ok ⟨pre,hp,valid⟩

include pos rare in
theorem test_rate (G : Side sys extra) (m : Parent sys extra) :
    FractionLE (test sys extra b vk P G m) ε :=
  (OpeningDraw.rate41 (parse_rate sys extra b vk P pos rare G m)).comap
    (Balanced.of_equiv Qrom.ResponseEquiv.digest).postcomp

variable {W : Type} (attempt : W → Option Sponge.Attempt)

def select (G : Side sys extra) (w : W) :=
  (attempt w).bind (choose sys extra G vk)

def incident (w : W) (T : World sys extra) :=
  ∃ a, attempt w = some a ∧ Valid sys b a.batch.preamble ∧ live sys extra outside vk a T ∧
    P (Restriction.outside (embed sys extra) T) a.batch.preamble (z sys extra outside vk a T)

variable (fixed : FixedKey.check (Profile.capped sys) b = true)
  (capacity : Physical.firstCap (Profile.capped sys) b ≤ span sys extra)
include fixed capacity

theorem linked (G : Side sys extra) (F : Active sys extra) (w : W)
    (failure : incident sys extra b vk outside P attempt w (combine sys extra G F)) :
    Linked.hit (fun _ => ()) (test sys extra b vk P G) (select sys extra vk attempt G) w F := by
  obtain ⟨a,read,valid,success,miss⟩ := failure
  obtain ⟨m,pick⟩ := chosen sys extra G vk a (valid.fits vk extra capacity)
  have abs := selected sys extra outside G F vk a pick
  have parsed := valid.parse vk fixed (transcript sys extra outside G F)
  rw [abs] at parsed
  rw [combine,Restriction.outside_merge] at miss
  have p : select sys extra vk attempt G w = some m := by
    rw [select,read,Option.bind_some,pick]
  exact ⟨m,p,_,(draw_iff sys extra outside G F vk a pick _).mpr ⟨success,rfl⟩,
    a.batch.preamble,parsed,valid,miss⟩

include pos rare in
theorem bound [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability A Qrom.xor Q (incident sys extra b vk outside P attempt) ≤
      Linked.price Q ε := by
  let first : Keys sys extra := .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned (embed sys extra) A Qrom.xor Q _ _ first (seed sys extra) ?_
  intro G U _ read M
  have compare := Linked.scalar (fun _ => ()) (test sys extra b vk P G)
    (select sys extra vk attempt G ∘ read) () Q pos
    (test_rate sys extra b vk P pos rare G) M
  refine le_trans ?_ compare
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (by positivity)
  exact measProb_mono (fun a h =>
    linked sys extra b vk outside P attempt fixed capacity G F (read a.2.2) h) _

end Cryptix.CertiAkita.V7.PinDraw
