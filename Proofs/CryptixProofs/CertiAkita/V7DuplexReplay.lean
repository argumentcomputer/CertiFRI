import CryptixProofs.CertiAkita.V7DuplexAddress

/-!
# Replay certificate for a concrete v7 squeeze

Each typed key can be assigned a BLAKE2b squeeze state and a next-state
digest. The construction below realizes every scalar answer at that
address. Only the request, schedule and physical state have to line up.
No byte-oracle distribution claim is made for these assignments.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiWHIR.Hop3Air
open V7Sample V7.Sponge
open scoped Classical

variable {sys : V7.System5} {b : BatchBounds}

def concrete (state : X sys b → V7Challenger) (digest : X sys b → Digest64) :
    Scalar sys b → Digest64 :=
  fun xi => Fin.cases (digest xi.1)
    (fun j : Fin (tailSize sys.fri) => block (state xi.1) j.val) xi.2

variable {init : Digest64} {counts : X sys b → ℕ} {H : Scalar sys b → Digest64}
  {s : Typed} {c : State} {n : ℕ} {x : X sys b}

attribute [local irreducible] block repack bank v7BatchChallenger ideal

theorem concrete_link {state : X sys b → V7Challenger} {digest : X sys b → Digest64}
    (hit : request init counts (concrete state digest) s = some x) (count : counts x = n)
    (matched : state x = c.inner.flushIfPending) :
    Linked init counts (concrete state digest) s c n x := by
  refine ⟨hit,count,?_⟩
  intro j
  rw [concrete, Fin.cases_succ, matched]

def rejected (counts : X sys b → ℕ) (H : Scalar sys b → Digest64) (x : X sys b) :=
  V7.Pool.lost sys.fri (repack sys.fri (counts x) (Function.curry H x))

theorem Linked.exhausted (h : Linked init counts H s c 32 x)
    (boundary : Boundary c.inner) (start : c.ok = true)
    (fit : n ≤ 32) (dead : (step c n).ok = false) :
    rejected counts H x := by
  have eq : Function.curry H x = actual sys.fri (H (x,0)) c := by
    apply (separate sys.fri).injective
    rw [actual,Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext j
    exact h.raw j
  rw [rejected,h.count,eq]
  have fail := failed sys.fri (H (x,0)) boundary start fit fit dead
  rw [bank] at fail
  exact fail

/-- Rejection is the only possible field failure on a linked, live
squeeze with a valid slot count. -/
theorem Linked.fields (h : Linked init counts H s c 32 x)
    (boundary : Boundary c.inner) (fresh : s.nfields = 0) (start : c.ok = true)
    (fit : n ≤ 32) (clean : ¬ rejected counts H x) :
    ¬ Fields init (source counts H) n s c := by
  rw [Fields,h.reply,fresh,fields_iff_live sys.fri _ boundary fit fit]
  exact Bool.eq_true_of_not_eq_false fun dead => clean (h.exhausted boundary start fit dead)

/-- End-to-end tensor schedule agreement, including both weight
arrays. The first disjunct is the same raw bank event bounded by
`Pack.rate` under a uniform bank. -/
theorem Linked.schedule_or_reject (h : Linked init counts H s c 32 x)
    (W M : ℕ) (boundary : Boundary c.inner) (fresh : s.nfields = 0)
    (fit : tensorNumChallenges W + tensorNumChallenges M ≤ 32) (start : c.ok = true) :
    rejected counts H x ∨
    ((TensorSchedule.sample v7BatchChallenger c W M).1 =
      (TensorSchedule.sample (ideal init (source counts H)) s W M).1 ∧
      (TensorSchedule.sample v7BatchChallenger c W M).2.ok = true) := by
  by_cases lost : rejected counts H x
  · exact .inl lost
  · have live : (step c (tensorNumChallenges W + tensorNumChallenges M)).ok = true :=
      Bool.eq_true_of_not_eq_false fun dead => lost (h.exhausted boundary start fit dead)
    exact .inr (schedule init _ W M s c (h.tensor W M boundary fresh fit live))

/-- A positive 28-bit witness check and all immediately following
physical query indices agree with the typed bank, even if the
witness check fails. No field rejection side condition is used. -/
theorem Linked.query_eq (w : Goldilocks) {height : ℕ}
    (h : Linked init counts H
      ((ideal init (source counts H)).observe s (.base w))
      (v7BatchChallenger.observe c (.base w)) 0 x)
    (width : height ≤ 32) (live : c.ok = true) (grinding : sys.fri.queryPowBits = 28)
    (fresh : ((ideal init (source counts H)).observe s (.base w)).nbits = 0) :
    let host := ideal init (source counts H)
    let dev := v7BatchChallenger
    let a := dev.checkWitness c sys.fri.queryPowBits w
    let b := host.checkWitness s sys.fri.queryPowBits w
    a.1 = b.1 ∧ dev.sampleIndices height sys.fri.numQueries a.2 =
      host.sampleIndices height sys.fri.numQueries b.2 :=
  query init _ _ _ _ _ _ _ (h.indices w width live grinding fresh)

end Cryptix.CertiAkita.V7Duplex.Pack
