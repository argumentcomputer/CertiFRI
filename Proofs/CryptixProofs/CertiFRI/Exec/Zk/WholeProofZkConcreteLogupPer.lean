import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestLogupPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMainPer

/-!
# The witness of the honest lookup trace satisfies the concrete relation, per-circuit widths

`concreteRel_of_logupWit` of `WholeProofZkConcrete.lean` for the per-circuit model: the witness
`logupWit D t0 (accBG s.1)` built from main columns `t0` (circuit `c` with its own `w c` columns)
satisfies `concreteRel` at the loss `lookupLoss D = (∑ c, 2 ^ k c · #lookups c) / p ^ 3`.

`concreteRel_of_keyOk_logupWit` takes the conditions on the batch from `KeyOkPer`: what remains
are the conditions on the main columns `t0` (degree below the trace heights, the zeros on the
plain rows, the lookup sums balancing against the claims), that the witness publishes the claims
and that the table covers the fixed tree.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

/-- **The witness of the honest lookup trace satisfies `concreteRel`.** -/
theorem concreteRel_of_logupWit {n R P kOpen mw mo nR : ℕ} {w S : Fin n → ℕ} (sh : HShape n R)
    (hok : sh.Ok) (D : NumDataPer n w) (hk : ∀ c, D.k c = sh.logN (sh.lay c))
    (hS : ∀ c, 1 ≤ S c) (Num₀ : NumFam n w P) (pk : ProvingKey)
    (claimsOf : WitBG n w P → ByteZk.Claims) (s : KStmt)
    (t0 : (c : Fin n) → Fin (w c) → GoldilocksField[X])
    (hcl : claimsOf (logupWit (P := P) D t0 (accBG s.1)) = s.1)
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c) (hplain : ∀ c, (D.circ c).PlainOk)
    (hfix : ∀ c j m, ∃ y : GoldilocksField, (D.fixed c j).eval
      (algebraMap GoldilocksField Fp3Model (twoAdicGen (D.k c) ^ m)) =
        algebraMap GoldilocksField Fp3Model y)
    (hwid : ∀ c, lookupGroups (D.circ c).graph.lookups.size (D.circ c).lookupGroupSize * 3 ≤
      (D.cl c).stage2.length)
    (hnodup : ∀ c, (D.cl c).stage2.Nodup) (hdisj : ∀ c, ∀ i ∈ (D.cl c).stage2, i ∉ (D.cl c).main)
    (hPn : P + 1 = n)
    (hzero : ∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hbal : ∀ b g, (∀ (c : Fin n) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0) →
      accBG s.1 b g + ∑ c ∈ Finset.range n, totAt (P := P) D t0 b g c = 0)
    (hdeg : ∀ b g α, NumDegOkPer (sh.circuitPer (S := S)
      (numAtOf (P := P) D b g α (accBG s.1 b g)))) :
    concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) sh Num₀ D claimsOf pk
      (lookupLoss D) s (logupWit (P := P) D t0 (accBG s.1)) :=
  ⟨wholeRel_of_logupWit D sh hok hk hS Num₀ pk claimsOf s t0 hcl hcov htdeg hplain hfix hwid
      hnodup hdisj hPn hzero hbal hdeg,
    honestRowsWit_logupWit D t0 _ htdeg (fun c => by rw [hk c]; exact (hok _).2) hplain hfix
      hwid hnodup hdisj hPn hzero hbal⟩

variable {P WR kOpen mw mo nR : ℕ}

/-- **The witness of the honest lookup trace satisfies `concreteRel`** under `KeyOkPer`, when its
main columns have degree below the trace heights, its plain rows satisfy the zeros, the lookup
sums balance against the claims, it publishes the claims and the table covers the fixed tree. -/
theorem concreteRel_of_keyOk_logupWit (pk : ProvingKey) {w S : Fin (nOf pk) → ℕ}
    (D : NumDataPer (nOf pk) w) (Num₀ : NumFam (nOf pk) w P)
    (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZkPer.Layout (nOf pk) w S P (rOf pk)) (fuel nF B : ℕ)
    (hok : KeyOkPer (S := S) (WR := WR) (kOpen := kOpen) pk D pre L fuel nF B)
    (claimsOf : WitBG (nOf pk) w P → ByteZk.Claims) (s : KStmt)
    (t0 : (c : Fin (nOf pk)) → Fin (w c) → GoldilocksField[X])
    (hcl : claimsOf (logupWit (P := P) D t0 (accBG s.1)) = s.1)
    (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) s.2)
    (htdeg : ∀ c i, (t0 c i).natDegree < 2 ^ D.k c)
    (hzero : ∀ (c : Fin (nOf pk)) (r : ℕ), r < 2 ^ D.k c → ∀ z ∈ (D.circ c).graph.zeros,
      (pBuf (P := P) D t0 c r).getD z 0 = 0)
    (hbal : ∀ b g, (∀ (c : Fin (nOf pk)) (r : ℕ), r < 2 ^ D.k c → ∀ l ∈ (D.circ c).graph.lookups,
        messageVal b g (pBuf (P := P) D t0 c r) l ≠ 0) →
      accBG s.1 b g + ∑ c ∈ Finset.range (nOf pk), totAt (P := P) D t0 b g c = 0) :
    concreteRel (S := S) (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) (keyShape pk.pub) Num₀
      D claimsOf pk (lookupLoss D) s (logupWit (P := P) D t0 (accBG s.1)) :=
  concreteRel_of_logupWit (keyShape pk.pub) (keyShape_ok hok.shape) D hok.hk hok.slices Num₀ pk
    claimsOf s t0 hcl hcov htdeg hok.plain hok.fixBase hok.wid hok.nodup hok.disj hok.pubs hzero
    hbal fun b g α => numDegOk_of_tight_per (keyShape pk.pub) D hok.hk hok.fixDeg hok.numDeg b g α _

end Cryptix.CertiFRI.Zk.WholeProofPer
