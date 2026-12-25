import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcrete
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkFinalScaledPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLevelsPer

/-!
# The relation at the concrete maps, per-circuit widths

`concreteRel` is `wholeRel` at the per-circuit circuit of the key's shape (`HShape.circuitPer`,
circuit `c` with `w c` columns and `S c` slices), the numerators `numAtOf D` and the record map
`toCRec`, together with an honest witness `HonestRowsWit`. An honest witness satisfies it
(`concreteRel_of_honest`), with the loss `lookupLoss D` of one bad pair `(β, γ)` per lookup
message and row.

The decoding reads the randomizer coefficients `cR i` off the column weights of the record, so
the record of run challenges with no column weights decodes to `cR = 0`
(`cR_decOf_runOfSample`), and the good-record condition of the whole-proof theorem fails at the
concrete decoding (`not_hgood_concrete`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

/-! ## The relation -/

section Rel

variable {n R P kOpen mw mo nR : ℕ} {w S : Fin n → ℕ}

/-- **The relation at the concrete maps**: `wholeRel` and an honest witness. -/
def concreteRel (sh : HShape n R) (Num₀ : NumFam n w P) (D : NumDataPer n w)
    (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (εL : ℝ) :
    KStmt → WitBG n w P → Prop :=
  fun s wt =>
    wholeRel (sh.circuitPer (S := S) Num₀) (numOfRec (numAtOf D)) claimsOf pk
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk) εL s wt ∧
    HonestRowsWit D (accBG s.1) wt

/-- The loss of the honesty of the witness: one bad pair `(β, γ)` per lookup message and row. -/
noncomputable def lookupLoss (D : NumDataPer n w) : ℝ :=
  (∑ c, 2 ^ D.k c * (D.circ c).graph.lookups.size : ℕ) / (Goldilocks.order : ℝ) ^ 3

/-- **An honest witness satisfies `concreteRel`**, when there are `P + 1 = n` published sums and
every circuit has a slice. -/
theorem concreteRel_of_honest (sh : HShape n R) (hok : sh.Ok) (D : NumDataPer n w)
    (hk : ∀ c, D.k c = sh.logN (sh.lay c)) (hPn : P + 1 = n) (hS : ∀ c, 1 ≤ S c)
    (Num₀ : NumFam n w P) (pk : ProvingKey) (claimsOf : WitBG n w P → ByteZk.Claims)
    (s : KStmt) (wt : WitBG n w P) (hcl : claimsOf wt = s.1)
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (hw : HonestRowsWit D (accBG s.1) wt)
    (hdeg : ∀ b g α, NumDegOkPer (sh.circuitPer (S := S)
      (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) sh Num₀ D claimsOf pk
      (lookupLoss D) s wt :=
  ⟨wholeRel_of_honest sh hok D hk (fun p => by omega) hS Num₀ pk claimsOf s wt hcl hcov hw hdeg,
    hw⟩

end Rel

/-! ## The good-record condition fails at the concrete decoding -/

section NotGood

variable {n P R WR kOpen mw mo nR : ℕ} {w S : Fin n → ℕ}

/-- The record of run challenges with no column weights decodes to zero randomizer
coefficients. -/
theorem cR_decOf_runOfSample (pk : ProvingKey)
    (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZkPer.Layout n w S P R) (cls : ByteZk.Claims) (s : DecodeZk.AlgSample kOpen)
    (i : Fin WR) :
    (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk cls (runOfSample s))).cR i =
      0 := by
  simp [decOf, decRec, Rec.weight, toRec, runOfSample, GoldilocksExt3.toModel_zero]

/-- **The good-record condition fails at the concrete decoding**: for every `toAlg` equal on
the records of runs to the algebraic sample scaled by `u ≠ 0`, some record has a good algebraic
sample and is not a good record, whatever the FRI maps. -/
theorem not_hgood_concrete (pk : ProvingKey)
    (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (L : DecodeZkPer.Layout n w S P R) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (rs : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) →
      List (ℕ × Fp3Model))
    (Q : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Set Fp3Model)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (sc : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → Fin R →
      Fp3Model)
    (oR : Fin (2 ^ kOpen)) (hk : kOpen < Goldilocks.order)
    (toAlg : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) →
      DecodeZk.AlgSample kOpen)
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toCRec pk cl c) = scaleβ u (algSampleRC kOpen c)) :
    ¬ ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ (numOfRec numAt) rd (decOf (WR := WR) C₀ numAt L) rs Q Pq sc x := by
  intro hg
  obtain ⟨s, hs⟩ := exists_good_sample oR hk
  have hx := hg (toCRec pk #[] (runOfSample (scaleβ u⁻¹ s))) (by
    rw [htoAlg, algSampleRC_runOfSample, scaleβ_scaleβ_inv hu]
    exact hs)
  have hspan := hx.1.span
  have hle : Submodule.span GoldilocksField (Set.range (decOf (WR := WR) C₀ numAt L
      (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk #[]
        (runOfSample (scaleβ u⁻¹ s)))).cR) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [cR_decOf_runOfSample]
    exact Submodule.zero_mem _
  rw [hspan] at hle
  have h1 : (1 : Fp3Model) ∈ (⊥ : Submodule GoldilocksField Fp3Model) := hle Submodule.mem_top
  exact one_ne_zero ((Submodule.mem_bot GoldilocksField).mp h1)

end NotGood

end Cryptix.CertiFRI.Zk.WholeProofPer
