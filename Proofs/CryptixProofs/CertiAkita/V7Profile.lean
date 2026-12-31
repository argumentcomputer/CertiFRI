import Cryptix.CertiAkita.V7Profile
import CryptixProofs.CertiAkita.V7Charge

/-!
# Recorded v7 guarantees under one key-selected profile

The reader and its oracle have to be specified before applying
the bound. The guarantee does not postselect on a particular proof,
and no unproved packet-to-transcript implication is included.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Profile

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop3Air
open scoped Classical

set_option exponentiation.threshold 512

variable (sys : Key) (b : BatchBounds)

def Charge :=
  ∀ (X Y W α : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype W] (fslots slots width : ℕ) (d : Recording.Reader X Y fslots slots width)
    (variant : Variant5) (r : ℕ)
    (verifier : W → OracleComp (fun _ : X => Y) α) (A : Qrom.Prover X Y W)
    (op : Y → Equiv.Perm Y) (_x₀ : X) (y₀ : Y) (Q Nv : ℕ),
    Recording.Fair d → 32 ≤ fslots → sys.fri.numQueries + 1 ≤ slots → 32 ≤ width →
    (∀ u, op u y₀ = u) → (∀ z, (verifier z).QueryBound Nv) → 2^512 ≤ Fintype.card Y →
    Qrom.probability A op Q (Recording.escape d (schedule sys) (capped sys) variant
      b.toBounds r verifier) ≤ 97/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2

theorem charge (ok : prepared sys b = true) : Charge sys b := by
  obtain ⟨ad,_,payment⟩ := (prepared_iff ..).mp ok
  intro X Y W α _ _ _ _ _ _ fslots slots width d variant r verifier A op x₀ y₀ Q Nv
    fair f q w blank cost space
  exact Recording.checked (sys := capped sys) (s := schedule sys)
    ad le_rfl payment d fair f q w variant r verifier A op x₀ y₀ blank Q Nv cost space

theorem round (ok : prepared sys b = true) :
    RoundBudget (capped sys) b.toBounds :=
  Budget.round ((prepared_iff ..).mp ok).2.2

structure Receipt (vk : Digest64) (claims : Array (Array Goldilocks)) (pb : Body) : Prop where
  key : prepared sys b = true
  one : pb.batch.preamble.headers.size = 1
  values : v7BatchClaims pb = claims
  body : verifyBatchV7Core sys vk (v7ClaimDigest64 claims) pb = true
  degree : V7Degree.effective sys pb ≤ (schedule sys).maximum
  height : Admissible.heightOk (capped sys) = true
  preamble : Admissible.batchCoveredOk b pb.batch = true
  rows : Admissible.rowBudgetOk (capped sys) b pb.batch.preamble = true
  limits : Budget.Valid (capped sys) b.toBounds
  rounds : RoundBudget (capped sys) b.toBounds
  experiment : Charge sys b

variable {vk : Digest64} {claims : Array (Array Goldilocks)} {pb : Body}

theorem receipt_iff : verify sys b vk claims pb = true ↔ Receipt sys b vk claims pb := by
  rw [verify_iff]
  simp only [within,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨pre,fit⟩,degree⟩,one,values,yes⟩
    obtain ⟨preamble,rows⟩ := (covered_iff ..).mp fit
    have accepted := yes
    simp only [verifyBatchV7Core,Bool.and_eq_true] at accepted
    exact ⟨pre,one,values,yes,degree,V7Degree.fixed_height accepted.2 accepted.1.1.1.2 degree,
      preamble,rows,Budget.valid ((prepared_iff ..).mp pre).2.2,round sys b pre,charge sys b pre⟩
  · intro h
    exact ⟨⟨⟨h.key,(covered_iff ..).mpr ⟨h.preamble,h.rows⟩⟩,h.degree⟩,h.one,h.values,h.body⟩

end Cryptix.CertiAkita.V7.Profile
