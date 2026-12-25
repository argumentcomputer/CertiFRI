import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshStark

/-!
# Counted freshness of a salted tree

A salted tree makes the same number of queries on every path, so its counted non-freshness is the
probability that its log does not grow by that number, the quantity that
`avg_prob_notFresh_mmcs` bounds for the computation `mmcsNodeG`:

* `withCount_of_queryExact`, `nfP_eq_of_queryExact`: for a computation with exactly `n` queries,
  the count is `n` on every path, and `nfP c l` is the probability that the log does not grow by
  `n`.
* `nfP_bind_pure_eq`: a function of the result changes neither the log nor the count.
* `bind_fst_nodeFromTO_mmcs`: **`nodeFromTO` without its table is `mmcsNodeG`** of the same tree:
  leaf key `lk h j` the leaf input of the group row at `(h, j)`, node key the node input, `has h`
  whether a matrix has log height `h`; the queries are the same, in the same order.
* `nfP_nodeFromTO`: hence `nfP (nodeFromTO …) l` is the probability that the run of `mmcsNodeG`
  does not grow the log by `mmcsQ`, the left side of `avg_prob_notFresh_mmcs`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Exact counts -/

section Exact

theorem withCount_of_queryExact {α : Type} :
    ∀ (c : OracleComp ByteAns α) {n : ℕ}, QueryExact c n →
      withCount c = c.bind fun a => OracleComp.pure (a, n)
  | .pure a, n, hc => by
    have hn : n = 0 := hc
    subst hn
    rfl
  | .queryBind x k, n, hc => by
    cases n with
    | zero => exact (hc : False).elim
    | succ m =>
      rw [withCount, queryBind_bind]
      congr 1
      funext y
      rw [withCount_of_queryExact (k y) (hc y), OracleComp.bind_assoc]
      simp only [OracleComp.pure_bind]

/-- For a computation with exactly `n` queries, the counted non-freshness is the probability that
the log does not grow by `n`. -/
theorem nfP_eq_of_queryExact {α : Type} {c : OracleComp ByteAns α} {n : ℕ}
    (hc : QueryExact c n) (l : Log ByteAns) :
    nfP c l = prob (fun _ l' => l'.length ≠ l.length + n) c l := by
  unfold nfP
  rw [withCount_of_queryExact c hc, prob_bind_pure]

/-- A function of the result changes neither the log nor the count. -/
theorem nfP_bind_pure_eq {α β : Type} (c : OracleComp ByteAns α) (f : α → β)
    (l : Log ByteAns) : nfP (c.bind fun a => OracleComp.pure (f a)) l = nfP c l := by
  unfold nfP
  rw [withCount_bind]
  simp only [withCount, OracleComp.pure_bind, Nat.add_zero]
  rw [prob_bind_pure]

end Exact

/-! ## The tree as `mmcsNodeG` -/

section Tree

variable (sep : DomainSep) {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))

/-- Whether a matrix of `ms` has log height `h`. -/
def hasOf (h : ℕ) : Bool := ms.any fun M => M.logHeight = h

/-- The leaf key of the group row at `(h, j)`. -/
def lkOf (h j : ℕ) : DomainSep.KeyedInput :=
  sep.leafInput (enc (Merkle.Tree.groupAt ms h j).toArray)

/-- **`nodeFromTO` without its table is `mmcsNodeG`** of the same tree. -/
theorem bind_fst_nodeFromTO_mmcs : ∀ dist h j,
    (nodeFromTO sep enc ms dist h j).bind (fun p => OracleComp.pure p.1) =
      mmcsNodeG (hasOf ms) (lkOf sep enc ms) (fun a b => sep.nodeInput a b) dist h j
  | 0, _, _ => rfl
  | dist + 1, h, j => by
    rw [mmcsNodeG_succ]
    simp only [pairG]
    rw [← bind_fst_nodeFromTO_mmcs dist (h + 1) (2 * j),
      ← bind_fst_nodeFromTO_mmcs dist (h + 1) (2 * j + 1)]
    simp only [nodeFromTO, OracleComp.bind_assoc, OracleComp.pure_bind, OracleComp.bind_pure]
    try rfl

/-- **Counted freshness of a salted tree** is the fixed-count freshness of `mmcsNodeG`. -/
theorem nfP_nodeFromTO (dist h j : ℕ) (l : Log ByteAns) :
    nfP (nodeFromTO sep enc ms dist h j) l =
      prob (fun _ l' => l'.length ≠ l.length + mmcsQ (hasOf ms) dist h)
        (mmcsNodeG (hasOf ms) (lkOf sep enc ms) (fun a b => sep.nodeInput a b) dist h j) l := by
  rw [← nfP_bind_pure_eq (nodeFromTO sep enc ms dist h j) Prod.fst l,
    bind_fst_nodeFromTO_mmcs sep enc ms dist h j,
    nfP_eq_of_queryExact (queryExact_mmcsNodeG _ _ _ dist h j) l]

end Tree

end Cryptix.CertiFRI.Zk.WholeProof
