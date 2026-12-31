import CryptixProofs.CertiAkita.V7BankTrace

/-!
# Pinned batch witness existence with indexed 512-bit quantum access

Each logical address has its own bounded bank of 512-bit lanes.
The adversary addresses individual lanes in superposition. The
verifier budget counts full logical queries. An indexed call is
simulated by one full query, including when the output packet is
selected adaptively. The adversary never needs to see a fallback
field element. Rejection on any consulted bank is charged separately.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Sponge

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

set_option exponentiation.threshold 512

theorem reject_price (Q Nv : ℕ) {n : ℕ} (large : 2^512 ≤ n) :
    16 * ((Q+1+Nv:ℕ):ℝ)^2 * (1/2^512) + 2 * (Nv:ℝ) / n ≤
      1/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  have h : (2:ℝ)^512 ≤ n := by exact_mod_cast large
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) h)).trans ?_
  push_cast
  have qn : 0 ≤ (Q:ℝ) := Nat.cast_nonneg _
  have vn : 0 ≤ (Nv:ℝ) := Nat.cast_nonneg _
  nlinarith only [qn,vn,sq_nonneg (Q:ℝ),sq_nonneg (Nv:ℝ),mul_nonneg qn vn]

variable {sys : System5} {b : BatchBounds} {s : Schedule} {W : Type} [Fintype W]
  (init : Digest64) (attempt : W → Attempt) (Q Nv : ℕ)
  (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)
  (budget : Budget.check sys b = true) (key : FixedKey.check sys b = true)
  (cost : calls sys b ≤ Nv) (range : Q+1+Nv ≤ 2^128)

section Full
variable (A : Qrom.Prover (X sys b) (Pool.Bank sys.fri) W)
  (op : Pool.Bank sys.fri → Equiv.Perm (Pool.Bank sys.fri)) (blank : Pool.Bank sys.fri)
  (hop : ∀ u, op u blank = u)

include hop cost

theorem rejection :
    Qrom.probability A op Q
      (fun w H => rejected sys b (cleanProgram sys b init (attempt w)) H) ≤
        1/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  let x : X sys b := ⟨.other (.node default default),trivial⟩
  refine (Qrom.trace_bound
    (fun w => lift sys b (cleanProgram sys b init (attempt w)))
    (fun _ row => Pool.lost sys.fri (Pool.real sys.fri row)) (fun _ => rare sys.fri)
    (by positivity) A op x blank hop Q Nv _
    (fun _ => lift_cost sys b _ ((cleanProgram_bound ..).mono cost)) (fun _ _ h => h)).trans
      (reject_price Q Nv (Pool.space sys.fri))

include ad degree budget key range

theorem filled_bound :
    Qrom.probability A op Q
      (fun w H => forged sys b init (attempt w) (filledOracle sys b H)) ≤
      193/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  have gate := conditions sys b key
  have h := project (FixedKey.variant sys b) (Pool.filled sys.fri)
    (Pool.digest_balanced sys.fri) (Pool.coin_balanced sys.fri)
    init attempt A op blank hop Q Nv ad degree budget gate cost
  exact h.trans (price_at (Pool.space sys.fri) Q Nv range)

theorem bank_bound :
    Qrom.probability A op Q
      (fun w H => forged sys b init (attempt w) (rawOracle sys b H)) ≤
      194/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  have x := filled_bound init attempt Q Nv ad degree budget key cost range A op blank hop
  have y := rejection init attempt Q Nv cost A op blank hop
  refine (Qrom.probability_split A op Q _ _ _ (fun w H =>
    split ad key init (attempt w) H)).trans ((add_le_add x y).trans_eq ?_)
  ring

end Full

abbrev Scalar (sys : System5) (b : BatchBounds) := X sys b × Fin (Pool.length sys.fri)

def blocks (sys : System5) (b : BatchBounds) (H : Scalar sys b → Digest64) :=
  fun x => Pool.raw sys.fri (Function.curry H x)

variable (A : Qrom.Prover (Scalar sys b) Digest64 W)
  (op : Digest64 → Equiv.Perm Digest64) (blank : Digest64)
  (hop : ∀ u, op u blank = u)

include ad degree budget key cost range hop in
theorem scalar_bound :
    Qrom.probability A op Q (fun w H => forged sys b init (attempt w) (blocks sys b H)) ≤
      194/256 * (((Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  let pad : Fp5Model → Equiv.Perm Fp5Model := fun u => Equiv.addLeft u
  have padZero : ∀ z, pad z 0 = z := fun z => add_zero z
  let E := fun w (H : X sys b → Pool.Blocks sys.fri) =>
    forged sys b init (attempt w) (Pool.raw sys.fri ∘ H)
  have transfer := Qrom.ProductPad.vector_eq A op pad Q E
  let B := Qrom.VectorSingle.simulator (Qrom.ProductPad.simulator (Z := Fp5Model) A)
  let parse := fun a : Fin (Pool.length sys.fri) × Pool.Lane × W => attempt a.2.2
  let op' := Qrom.VectorOracle.operation (k := Pool.length sys.fri) (Qrom.ProductPad.operation op pad)
  let zero : Pool.Bank sys.fri := fun _ => (blank,0)
  have ok : ∀ u, op' u zero = u :=
    Qrom.ProductPad.vector_blank op pad blank 0 hop padZero
  have h := bank_bound init parse Q Nv ad degree budget key cost range B op' zero ok
  exact transfer.trans_le h

end Cryptix.CertiAkita.V7.Sponge
