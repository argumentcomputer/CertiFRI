import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfDummy

/-!
# Faithfulness of the honest folding rounds to the multi-arity verifier

`foldChainAt` is the verifier's fold chain (`Fri.foldChainMulti`) of query `t` on the algebraic
part of `a` at the run challenges `c`: the reduced openings of the opened input rows
(`Fri.reducedOpeningsTensorMulti`, at the levels of the claims), the siblings of the opened round
rows, and the folding challenges of `c`. `FriFaithful` says that the chain meets, after round
`i`, the entry of the next round's row at the query position, and, after the last round, the
final polynomial at the final point; `HonestFriFaithful` is this for the honest engine.

The verifier's binary fold interpolates the line through `(x, e₀)` and `(-x, e₁)` for `x` a point
of the subgroup of the level, without the coset shift, and evaluates the final polynomial at a
point of the subgroup; the reduced openings are taken at the shifted points `s · x`. If row `i`
holds the values of a polynomial `P` at the points `t · x` of the shifted subgroup, the fold
with `β` gives the values of `fold_{β t}(P)` at the points `t ^ A · x'`. So the chain meets
layers evaluated at the shifted points `s ^ (2 ^ cum) · x` exactly when the layers fold with the
challenges `β_i · s ^ (2 ^ cum_i)`, roll in `W_k(s ^ (1 - 2 ^ cum_k) · X)`, and the final
polynomial is that of the last layer rescaled by `s ^ (2 ^ cum)`; equivalently, the layers are
evaluated at the unshifted points `x` with `G(s · X)` on top and `W_k(s · X)` rolled in.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-- **The verifier's fold chain of query `t`** on the algebraic part of `a` at the run
challenges `c`. -/
def foldChainAt (pk : ProvingKey) (a : HidingAlg) (c : RunChal) (t : ℕ) :
    ℕ → Ext × List (Array Ext) :=
  let cl := claimsOfRun pk.pub (srAt c) (a.opened c.stark)
  let shape := claimShape cl
  let params := pk.pub.sys.fri
  let arities := scheduleOfShape params shape
  let n := logMaxHeight params.logBlowup shape
  let idx := c.indices.getD t 0
  let part := algPartAt pk a c
  let rows := part.inputRows.map fun o => o.getD t #[]
  let ros := reducedOpeningsTensorMulti (F := Goldilocks) n arities
    (fun r => levelOpenings params.logBlowup shape n (cumLogArity arities r)) c.sched
    (claimPoints cl) (claimValues cl) rows idx
  foldChainMulti (F := Goldilocks) n arities ros (fun i => (part.siblings.getD i #[]).getD t #[])
    c.betas idx

/-- **The folding rounds of `a` are faithful to the verifier at `c`**: for every query, the fold
chain after round `i` is the entry of row `i` of the codeword of round `i` at the query position,
and after the last round it is the final polynomial at the final point. -/
def FriFaithful (pk : ProvingKey) (a : HidingAlg) (c : RunChal) : Prop :=
  ∀ t < pk.pub.sys.fri.numQueries,
    (∀ i < (pubSchedule pk.pub).length,
      (foldChainAt pk a c t i).1 =
        ((frozenRound a c i).row
            (c.indices.getD t 0 >>> cumLogArity (pubSchedule pk.pub) (i + 1))).getD
          ((c.indices.getD t 0 >>> cumLogArity (pubSchedule pk.pub) i) %
            2 ^ (pubSchedule pk.pub).getD i 1) 0) ∧
    (foldChainAt pk a c t (pubSchedule pk.pub).length).1 =
      horner (a.finalPoly c.stark c.sched c.betas)
        (ExtensionOps.embed (domainPoint (F := Goldilocks) (pubLogMaxHeight pk.pub)
          (pubSchedule pk.pub).sum (c.indices.getD t 0 >>> (pubSchedule pk.pub).sum)))

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- **The honest engine is faithful to the verifier** at every witness, randomness and run
challenges. -/
def HonestFriFaithful (pk : ProvingKey) (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
    (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (sc : Fin R → Fp3Model) (D : ℕ)
    (claimsOf : WitBG n w P → ByteZk.Claims) : Prop :=
  ∀ (wt : WitBG n w P) (r : Rand C₀ WR) (c : RunChal),
    FriFaithful pk
      (algHonest (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR) pk C₀ numAt cl pre L W sc D
        claimsOf wt r) c

end Cryptix.CertiFRI.Zk.WholeProof
