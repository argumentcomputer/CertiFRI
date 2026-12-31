import CryptixProofs.CertiAkita.V7DuplexBound
import CryptixProofs.CertiAkita.V7DuplexAlignment

/-!
# From a typed sponge request to ordered v7 squeeze blocks

Compute the address of the last chunk from the actual typed history
and the single-digest message splitting function. To instantiate the
deterministic laws, the address must fit the bounded domain and supply
the contiguous physical squeeze blocks. There is no hypothesis about
the decoded fields, the sampler's cursor or any index residues.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Fri Cryptix.CertiWHIR.Hop3Air V7Sample
open Cryptix.CertiFRI.Qrom
open V7.Sponge
open scoped Classical

abbrev Chunk := SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64
abbrev Address := ℕ × Digest64 × Chunk

variable {slots : ℕ} (init : Digest64) (f : Sponge slots)

def last : ℕ → Digest64 → List Chunk → Address
  | i,d,[] => (i,d,.squeeze [])
  | i,d,[o] => (i,d,o)
  | i,d,o :: t :: rest => last (i+1) (f (.chal i d o)).1 (t :: rest)

theorem last_eq (i : ℕ) (d : Digest64) (os : List Chunk) (ne : os ≠ []) :
    let a := last f i d os
    (spongeRunSteps f i d os).2.2 = (f (.chal a.1 a.2.1 a.2.2)).2 := by
  induction os generalizing i d with
  | nil => contradiction
  | cons o os ih =>
    cases os with
    | nil => rfl
    | cons t ts => exact ih _ _ (by simp)

def address (s : Typed) :=
  let prev := spongeRunMsgs f init ((List.range s.round).map s.hist)
  last f prev.1 prev.2 (splitToSponge s.cur)

theorem answer_eq (s : Typed) :
    let a := address init f s
    answer init f s = (f (.chal a.1 a.2.1 a.2.2)).2 := by
  let previous := spongeRunMsgs f init (fsTranscript (spongeToFS init f) s.hist s.round).msgs
  intro a
  change (spongeRunMsg f previous.1 previous.2 s.cur).2.2 = _
  unfold previous
  rw [fsTranscript_msgs]
  let r := spongeRunMsgs f init ((List.range s.round).map s.hist)
  exact last_eq f r.1 r.2 (splitToSponge s.cur) (splitToSponge_ne_nil s.cur)

variable {sys : V7.System5} {b : BatchBounds}
    (counts : X sys b → ℕ) (H : Scalar sys b → Digest64)

abbrev source := V7.Sponge.oracle sys b (blocks counts H)

def request (s : Typed) :=
  let a := address init (source counts H) s
  encode sys b (.chal a.1 a.2.1 a.2.2)

theorem request_eq {s : Typed} {x : X sys b} (hit : request init counts H s = some x) :
    answer init (source counts H) s = (blocks counts H x).2 := by
  rw [answer_eq]
  let a := address init (source counts H) s
  change (source counts H (.chal a.1 a.2.1 a.2.2)).2 = _
  change encode sys b (.chal a.1 a.2.1 a.2.2) = some x at hit
  unfold source V7.Sponge.oracle SpongeDbBridge.oracleOf
  rw [hit]
  rfl

/-- The bank address and its raw, contiguous block answers. The first
lane is reserved for the state digest and is not a squeeze block. -/
structure Linked (s : Typed) (c : State) (n : ℕ) (x : X sys b) : Prop where
  hit : request init counts H s = some x
  count : counts x = n
  raw (j : Fin (tailSize sys.fri)) :
    H (x,j.succ) = block c.inner.flushIfPending j.val

variable {init counts H} {s : Typed} {c : State} {n : ℕ} {x : X sys b}

attribute [local irreducible] block repack

theorem Linked.reply (h : Linked init counts H s c n x) :
    answer init (source counts H) s = coins sys.fri n (H (x,0)) c := by
  have eq : Function.curry H x = actual sys.fri (H (x,0)) c := by
    apply (separate sys.fri).injective
    rw [actual,Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext j
    exact h.raw j
  rw [request_eq init counts H h.hit,blocks,h.count,eq,coins,bank]

theorem Linked.tensor (h : Linked init counts H s c 32 x)
    (W M : ℕ) (boundary : Boundary c.inner) (fresh : s.nfields = 0)
    (fit : tensorNumChallenges W + tensorNumChallenges M ≤ 32)
    (live : (step c (tensorNumChallenges W + tensorNumChallenges M)).ok = true) :
    ¬ ScheduleBad init (source counts H) W M s c :=
  schedule_clean sys.fri init _ s W M _ boundary fresh h.reply fit live

theorem Linked.indices (w : Goldilocks) {height : ℕ}
    (h : Linked init counts H
      ((ideal init (source counts H)).observe s (.base w))
      (v7BatchChallenger.observe c (.base w)) 0 x)
    (width : height ≤ 32) (live : c.ok = true) (grinding : sys.fri.queryPowBits = 28)
    (fresh : ((ideal init (source counts H)).observe s (.base w)).nbits = 0) :
    ¬ QueryBad init (source counts H) sys.fri.queryPowBits w height sys.fri.numQueries s c :=
  query_clean sys.fri init _ s w _ width live grinding fresh h.reply

end Cryptix.CertiAkita.V7Duplex.Pack
