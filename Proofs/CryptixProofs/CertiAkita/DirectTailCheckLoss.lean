import CryptixProofs.CertiAkita.DirectTailCheck
import CryptixProofs.CertiAkita.DirectTailCheckRecorded
import CryptixProofs.CertiAkita.DirectTailSignPinned

/-!
# A single private readout failure event

A full readout consists of the live column, the two carried columns
and the signed tail column. A failure on an otherwise successful
packet is charged at most once, even when several columns are absent.
No claim of recovery probability is built into this executable test.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F)
open DigitCheck (Edge shape)
open Cryptix.CertiAkita.Direct.Sequential (Packet Record Ran)
open Product.Physical (reader)
open TraceLine (Hash Claim)
open ExtractRegistry (World Trial)
open Reduction (Pending)
open Replay (Before Done Route)
open Replay.Route (fromWork)
open scoped Classical

def verify (p : Packet) (s : Array F) (radius : ℕ) (cells first second last : Array F)
    (q : Pending) : Bool :=
  decide (s.size = p.x.profile.capacity) &&
  third p.x.profile s last q &&
  base p s radius cells first second

theorem verify_iff (p : Packet) (s : Array F) (radius : ℕ) (cells u v t : Array F) (q : Pending) :
    verify p s radius cells u v t q = true ↔
    (s.size = p.x.profile.capacity ∧ third p.x.profile s t q = true) ∧
    base p s radius cells u v = true := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]

noncomputable section
variable {W : Type} [Fintype W] (T : Trial W) (r : Route W) (x : Input)
    (cells u : W → Array F)

def issued (ω : World W) (q : Pending) :=
  let w := ω.2.2.2
  (r.input w).x = x ∧ ∃ c h, Before r.front (r.input w) ω.1 = some c ∧
    Done (r.input w) (r.proof w) ω.1 c h T.setup q ∧ r.later w ω.1 q

def failed (ω : World W) :=
  let w := ω.2.2.2
  ∃ q, issued T r x ω q ∧
    verify (r.input w) T.setup T.radius (cells w) (T.read .first ω) (T.read .second ω)
      (u w) q = false

theorem to_issued (setup : QuadSetup.derive? x.profile.capacity = some T.setup)
    {ω : World W} {c : Claim}
    (fixed : (r.input ω.2.2.2).x = x) (prev : Before r.front (r.input ω.2.2.2) ω.1 = some c)
    (last : r.passed ω.2.2.2 ω.1 c) : ∃ q, issued T r x ω q := by
  obtain ⟨h,s,q,run,cont⟩ := last
  have eq := run.2.2.1
  rw [fixed] at eq
  cases Option.some.inj (eq.symm.trans setup)
  exact ⟨q,fixed,c,h,prev,run,cont⟩

theorem exact_third {ω : World W} {q : Pending}
    (ok : issued T r x ω q) (check : third (r.input ω.2.2.2).x.profile T.setup (u ω.2.2.2) q = true) :
    r.Seen x T.setup (fromWork u) ω := by
  obtain ⟨input,c,h,prev,done,later⟩ := ok
  obtain ⟨_,matchOK,value⟩ := (third_iff ..).mp check
  have profile := (header_exact done.2.1).2.2.1
  rw [(Replay.done_shape done).1,← profile] at matchOK
  exact ⟨input,c,h,q,prev,done,later,matchOK,value⟩

theorem full {ω : World W} {q : Pending} (input : T.input = r.input)
    (ok : issued T r x ω q) (no : ¬failed T r x cells u ω) :
    baseOK T cells ω ∧ r.Seen x T.setup (fromWork u) ω := by
  have verified := Bool.eq_true_of_not_eq_false
    (fun bad => no ⟨q,ok,bad⟩)
  have both := (verify_iff ..).mp verified
  unfold baseOK
  rw [input]
  exact ⟨both.2,exact_third T r x u ok both.1.2⟩

theorem cover (impl : T.verifier = reader r.front) (input : T.input = r.input)
    (later : T.later = r.passed) (fit : T.wide = (shape .first x.profile).wide)
    (radius : T.radius ≤ 8) (setup : QuadSetup.derive? x.profile.capacity = some T.setup)
    (v : W → Array F) (second : ∀ ω, T.read .second ω = v ω.2.2.2)
    (ω : World W) (hit : Product.Physical.unfinished T r.front x cells ω) :
    failed T r x cells u ω ∨
      Sign.gap r x T.setup v ω.2.2.2 ω.1 ∧ r.Seen x T.setup (fromWork u) ω := by
  by_cases loss : failed T r x cells u ω
  · exact .inl loss
  right
  rcases Sign.earlier_split T r.front x cells impl fit radius ω hit with early|miss
  · obtain ⟨fixed,⟨a,ran,cont⟩,bad⟩ := base_failure T r.front x cells impl fit setup early
    rw [input] at fixed
    rw [impl,input] at ran
    rw [later] at cont
    obtain ⟨q,issued⟩ := to_issued T r x setup fixed (Sequential.ran_iff.mpr ⟨a,ran,rfl⟩) cont
    exact False.elim (bad (full T r x cells u input issued loss).1)
  · rw [input,second,later] at miss
    refine ⟨miss,?_⟩
    obtain ⟨fixed,c,prev,cont,_⟩ := miss
    obtain ⟨q,issued⟩ := to_issued T r x setup fixed prev cont
    exact (full T r x cells u input issued loss).2

end

end Cryptix.CertiAkita.Direct.Tail.Check
