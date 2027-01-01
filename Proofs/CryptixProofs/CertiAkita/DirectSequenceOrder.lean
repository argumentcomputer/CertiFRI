import CryptixProofs.CertiAkita.DirectSequenceConcrete

/-!
# Prior inputs stay fixed when the current domain is resampled

The second verifier may depend on every answer to the first.
The trace verifier may depend on both. No product of independent
success probabilities is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Sequential

open DigitCheck (Edge Shape Ready Ticket Register localTo)
open TraceLine (Hash Claim)
open Reduction (Claims Pending)
open Qrom (Prover xor probability)
open LinkDigest (Space blake)
open OracleSplit (hide join)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

abbrev omitEdge (e : Edge) := hide (localTo e)

theorem range_ne_line {s : Edge} {z : Space} (inRange : localTo s z) :
    z.personal ≠ TraceLine.tag := by
  rcases inRange.1 with same | same <;> rw [same] <;> decide +kernel

theorem reserve (e : Edge) (z : Space) (ok : localTo e z) : reserved z := by
  cases e
  · exact .inl ok
  · exact .inr (.inl ok)

theorem outside_range (e : Edge) (H : Hash) : outside (omitEdge e H) = outside H := by
  funext z
  by_cases here : localTo e z
  · simp only [outside,hide,ite_eq_left (reserve _ _ here)]
  · simp only [outside,omitEdge,hide,ite_eq_right here]

theorem outside_line (H : Hash) : outside (TraceLine.view H) = outside H := by
  funext z
  by_cases here : z.personal = TraceLine.tag
  · have used : reserved z := .inr (.inr here)
    simp only [outside,hide,ite_eq_left used]
  · simp only [outside,hide,TraceLine.view,ite_eq_right here]

theorem line_range (e : Edge) (H : Hash) :
    TraceLine.view (omitEdge e H) = omitEdge e (TraceLine.view H) := by
  funext z
  by_cases here : z.personal = TraceLine.tag <;> by_cases hit : localTo e z <;>
    simp [omitEdge,hide,TraceLine.view,here,hit]

theorem local_run {e : Edge} (z : Ticket e) {H G : Hash}
    (same : ∀ k, localTo e k → H k = G k) :
    z.verify.run H = z.verify.run G := by
  have eq : join (localTo e) G H = H := by
    funext k
    by_cases hit : localTo e k
    · exact (ite_eq_left hit).trans (same k hit).symm
    · exact ite_eq_right hit
  have h : z.verify.run (join (localTo e) G H) = z.verify.run G :=
    DigitCheck.run_join (s:=z.schema) G H z.header z.wire
  rwa [eq] at h

theorem first_stable (f : Surround) (p : Packet) {G H : Hash}
    (fixed : outside G = outside H) (same : ∀ k, localTo .first k → G k = H k) :
    first f p G = first f p H := by
  have run (z : Ticket .first) := local_run z same
  have pass : afterFirst f p G = afterFirst f p H := by
    funext h
    simp only [afterFirst,fixed,run]
  simp only [first,start,fixed,pass]

theorem select_stable (f : Surround) (p : Packet) (H : Hash) (e : Edge) :
    select f p (omitEdge e H) e = select f p H e := by
  cases e with
  | first => simp only [select,start,outside_range]
  | second =>
    have stable : first f p (omitEdge .second H) = first f p H := by
      apply first_stable f p (outside_range ..)
      intro k hit
      exact OracleSplit.outside _ (fun bad => Edge.noConfusion (DigitCheck.disjoint hit bad)) H
    rw [select,select,middle,middle,stable]

theorem line_stable (f : Surround) (p : Packet) (H : Hash) :
    last f p (TraceLine.view H) = last f p H := by
  have same (e : Edge) (k : Space) (hit : localTo e k) : TraceLine.view H k = H k :=
    ite_eq_right (range_ne_line hit)
  have prev := first_stable f p (outside_line H) (same .first)
  have run (z : Ticket .second) := local_run z (same .second)
  have pass : afterSecond f p (TraceLine.view H) = afterSecond f p H := by
    funext h
    simp only [afterSecond,outside_line,run]
  simp only [last,second,middle,prev,pass]

end Cryptix.CertiAkita.Direct.Sequential
