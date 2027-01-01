import CryptixProofs.CertiAkita.DirectForkObserved

/-!
# Diagnosing a missing third observation on an issued packet

The diagnostic checks only the proposed third array against the
actual pending claim. Both its shape and its image come from that
same successful run. No proposed predecessor column is an input.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (F)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Reduction (Pending)
open TraceLine (Hash)
open Direct.Tail (Header tape header_exact)
open Direct.Tail.Check (third third_iff)
open Direct.Tail.Replay (Route Before Done Explained Matches Opened done_shape selected)
open Direct.Tail.Replay.Route (fromWork)
open ExtractRegistry (World Samples born mass marginal born_nonneg)
open scoped Classical

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (read : W → Array F)

def bad (w : W) (H : Hash) :=
  Accepted r x s w H ∧ ¬∃ h, Observed r x s read w H h

def diagnostic (w : W) (H : Hash) :=
  ∃ h p, Issued r x s w H h p ∧ third x.profile s (read w) p = false

variable {r x s read} {w : W} {H : Hash} {h k : Header} {p q : Pending}

theorem Issued.unique (left : Issued r x s w H h p) (right : Issued r x s w H k q) :
    h = k ∧ p = q := by
  have eq := congrArg Direct.Tail.Replay.Request.h
    (Option.some.inj (left.picked.symm.trans right.picked))
  change h = k at eq
  subst k
  exact ⟨rfl,Option.some.inj (left.2.2.1.2.2.2.symm.trans right.2.2.1.2.2.2)⟩

theorem Issued.third_exact (ok : Issued r x s w H h p) (u : Array F) :
    third x.profile s u p = true ↔ Matches h.a s h.next u ∧ Opened u p := by
  have shape := done_shape ok.2.2.1
  rw [third_iff,← ok.shape.1,shape.1,and_iff_right shape.2.1]

theorem seen_iff (ω : World W) :
    r.Seen x s (fromWork read) ω ↔
    ∃ h p, Issued r x s ω.2.2.2 ω.1 h p ∧ third x.profile s (read ω.2.2.2) p = true := by
  constructor
  · rintro ⟨input,c,z,t,prev,done,later,good⟩
    have issued : Issued r x s ω.2.2.2 ω.1 z t :=
      (issued_iff prev done).mpr ⟨input,later⟩
    exact ⟨z,t,issued,(issued.third_exact _).mpr good⟩
  · rintro ⟨z,t,issued,good⟩
    exact ⟨issued.1,z.prev,z,t,issued.2.1,issued.2.2.1,issued.2.2.2,
      (issued.third_exact _).mp good⟩

theorem not_seen_iff (ω : World W) (accepted : Accepted r x s ω.2.2.2 ω.1) :
    ¬r.Seen x s (fromWork read) ω ↔ diagnostic r x s read ω.2.2.2 ω.1 := by
  rw [seen_iff]
  constructor
  · intro miss
    obtain ⟨z,t,issued⟩ := accepted
    refine ⟨z,t,issued,?_⟩
    exact Bool.eq_false_iff.mpr fun pass => miss ⟨z,t,issued,pass⟩
  · rintro ⟨z,t,issued,no⟩ ⟨z',t',other,yes⟩
    obtain rfl := (issued.unique other).2
    exact Bool.noConfusion (no.symm.trans yes)

theorem diagnostic_bad (fail : diagnostic r x s read w H) : bad r x s read w H := by
  obtain ⟨z,t,issued,no⟩ := fail
  refine ⟨⟨z,t,issued⟩,?_⟩
  rintro ⟨z',t',other,exp⟩
  obtain rfl := (issued.unique other).2
  have yes := (other.third_exact (read w)).mpr ⟨exp.1,exp.2.1⟩
  exact Bool.noConfusion (no.symm.trans yes)

theorem diagnostic_bytes {pin : Sequential.Public} (valid : pin.input = some x)
    (setup : QuadSetup.derive? x.profile.capacity = some s) :
    diagnostic r x s read w blake ↔ (r.input w).x = x ∧
      ∃ q, Direct.Tail.Replay.native pin r.front (r.input w) (r.proof w) = some q ∧
        r.later w blake q ∧ third x.profile s (read w) q = false := by
  constructor
  · rintro ⟨a,t,issued,miss⟩
    have fixed := valid.trans (congrArg some issued.1.symm)
    exact ⟨issued.1,t,(Direct.Tail.Replay.native_iff fixed ..).mpr
      ⟨a.prev,a,s,issued.2.1,issued.2.2.1⟩,issued.2.2.2,miss⟩
  · rintro ⟨input,t,yes,later,miss⟩
    have fixed := valid.trans (congrArg some input.symm)
    obtain ⟨c,a,table,prev,done⟩ := (Direct.Tail.Replay.native_iff fixed ..).mp yes
    have eq := done.2.2.1
    rw [input,setup] at eq
    obtain rfl := Option.some.inj eq
    exact ⟨a,t,(issued_iff prev done).mpr ⟨input,later⟩,miss⟩

end Cryptix.CertiAkita.Direct.Fork.Tail
