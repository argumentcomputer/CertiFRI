import CryptixProofs.CertiAkita.V7PhysicalBank

/-!
# Physical addresses and the typed duplex answer

This module gives a lookup-by-lookup bridge. A typed request is
computed from the actual single-digest split history. The caller
supplies its physical state before the flush. There is no assumption
about the decoded field samples, bit positions or rejection stride.
The matching of different histories to one physical state function
and a joint distribution on addresses remain separate obligations.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open V7Duplex (Typed)
open Sponge

variable {sys : System5} {b : BatchBounds}
    (H : Hash) (states : X sys b → V7Challenger)

/-- Each scalar lookup uses the actual chained absorption followed
by the counter-mode squeeze when the lane is nonzero. -/
def replies (i : Scalar sys b) : Digest64 :=
  (lane sys.fri (states i.1) i.2).run H

theorem replies_zero (x : X sys b) :
    replies H states (x,0) = ((flush (states x)).run H).state :=
  lane_zero H _ _

theorem replies_succ (x : X sys b) (i : Fin (V7Duplex.Pack.tailSize sys.fri)) :
    replies H states (x,i.succ) = H (squeezeKey ((flush (states x)).run H) i.val) :=
  lane_succ H _ _ _

attribute [local irreducible] concrete V7Sample.block

/-- The digest in lane zero is the new chained state, with no
independent digest supplied to the concrete replay. -/
theorem replies_eq (tags : ∀ x, Tagged (states x)) :
    replies concrete states = V7Duplex.Pack.concrete
      (fun x => (states x).flushIfPending) (fun x => (states x).flushIfPending.state) := by
  funext ⟨x,i⟩
  cases i using Fin.cases with
  | zero =>
    rw [replies_zero,flush_eq (tags x),V7Duplex.Pack.concrete,Fin.cases_zero]
  | succ j =>
    rw [replies_succ,flush_eq (tags x),block_eq (tags x).flush,
      V7Duplex.Pack.concrete,Fin.cases_succ]

variable {states} {init : Digest64} {counts : X sys b → ℕ} {t : Typed}
    {s : State} {n : ℕ} {x : X sys b}

/-- A match only at the observed request suffices. The framing tags
and the entire input to the absorption must agree at that request. -/
theorem linked (valid : Valid s) (matched : states x = s.inner)
    (hit : V7Duplex.Pack.request init counts (replies concrete states) t = some x)
    (count : counts x = n) :
    V7Duplex.Pack.Linked init counts (replies concrete states) t s n x := by
  refine ⟨hit,count,?_⟩
  intro j
  rw [replies_succ,matched,flush_eq valid,block_eq (Tagged.flush valid)]

theorem typed_reply (valid : Valid s) (matched : states x = s.inner)
    (hit : V7Duplex.Pack.request init counts (replies concrete states) t = some x)
    (count : counts x = n) :
    V7Duplex.answer init (V7Duplex.Pack.source counts (replies concrete states)) t =
      V7Duplex.Pack.coins sys.fri n s.inner.flushIfPending.state s := by
  rw [(linked valid matched hit count).reply,replies_zero,matched,flush_eq valid]

/-- Matching the pre-flush state suffices to recover the entire
ordered run of fields up to the declared slot count, or charge an
actual rejection. The allocation of 32 supports every prefix length. -/
theorem tensor_or_reject (valid : Valid s) (matched : states x = s.inner)
    (hit : V7Duplex.Pack.request init counts (replies concrete states) t = some x)
    (count : counts x = 32) (W M : ℕ) (boundary : V7Sample.Boundary s.inner)
    (fresh : t.nfields = 0) (fit : tensorNumChallenges W + tensorNumChallenges M ≤ 32)
    (live : s.ok = true) :
    V7Duplex.Pack.rejected counts (replies concrete states) x ∨
    (TensorSchedule.sample v7BatchChallenger s W M).1 =
      (TensorSchedule.sample
        (V7Duplex.ideal init (V7Duplex.Pack.source counts (replies concrete states))) t W M).1 ∧
      (TensorSchedule.sample v7BatchChallenger s W M).2.ok = true :=
  (linked valid matched hit count).schedule_or_reject W M boundary fresh fit live

/-- Positive PoW and all query indices use the same ordered bank.
No condition on the field sampler is needed for this step. -/
theorem query_eq (w : Goldilocks) {height : ℕ} (valid : Valid s)
    (matched : states x = (v7BatchChallenger.observe s (.base w)).inner)
    (hit : V7Duplex.Pack.request init counts (replies concrete states)
      ((V7Duplex.ideal init (V7Duplex.Pack.source counts (replies concrete states))).observe
        t (.base w)) = some x)
    (count : counts x = 0) (width : height ≤ 32) (live : s.ok = true)
    (grinding : sys.fri.queryPowBits = 28)
    (fresh : ((V7Duplex.ideal init (V7Duplex.Pack.source counts (replies concrete states))).observe
      t (.base w)).nbits = 0) :
    let host := V7Duplex.ideal init (V7Duplex.Pack.source counts (replies concrete states))
    let a := v7BatchChallenger.checkWitness s sys.fri.queryPowBits w
    let u := host.checkWitness t sys.fri.queryPowBits w
    a.1 = u.1 ∧ v7BatchChallenger.sampleIndices height sys.fri.numQueries a.2 =
      host.sampleIndices height sys.fri.numQueries u.2 :=
  (linked (valid.observe (.base w)) matched hit count).query_eq w width live grinding fresh

end Cryptix.CertiAkita.V7.Physical
