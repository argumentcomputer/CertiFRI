import CryptixProofs.CertiAkita.DirectProductOrder

/-!
# Exact predecessor and successor claims for each product

Both records come from the same measured packet and physical oracle.
Each product is tied to the five range outputs and to its outgoing
point and scalar. The right product hands its result to the line.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Evaluation Book Record Ran select start middle last firstTicket
  secondTicket nextHeader lineTicket afterFirst afterSecond outside lookup enter)

variable {front : Front} {b : Packet} {H : Hash} {c : Claims} {prev : Pending}

theorem range_run {f : Edge} (t : DigitCheck.Ticket f) (e : Edge)
    (run : t.verify.run H = some c) :
    t.verify.run (omitProduct e H) = some c :=
  (range_same t e H).trans run

def StageLink (front : Front) (b : Packet) (H : Hash) {e : Edge}
    (z : DigitCheck.Ticket e) (c : Claims) (out : Pending) :=
  ∃ req, choose front b H e = some req ∧
    Registered b.x (omitProduct e H) e req.problem req.sumProof ∧
    req.problem.layout = z.schema ∧ req.problem.image = z.header.next ∧
    req.problem.claims = c ∧ req.run.run H = some (out.point,out.value)

theorem link_first {h : Reduction.Header}
    (entered : start (pipeline front) b H = some h)
    (run : (firstTicket b h).verify.run H = some c)
    (done : afterFirst (pipeline front) b H h = some prev) :
    StageLink front b H (firstTicket b h) c prev := by
  obtain ⟨hx,ready⟩ := issued_first entered
  obtain ⟨c',run',done⟩ := Option.bind_eq_some_iff.mp done
  obtain rfl := Option.some.inj (run'.symm.trans run)
  obtain ⟨v,finished,last⟩ := Option.bind_eq_some_iff.mp done
  obtain rfl := Option.some.inj last
  obtain ⟨req,issued,finished⟩ := Option.bind_eq_some_iff.mp
    (show process₁ (outside H) b h c' = some v from finished)
  obtain ⟨⟨pt,y⟩,endpoint,last⟩ := Option.bind_eq_some_iff.mp finished
  obtain rfl := Option.some.inj last
  have hit : choose front b H .first = some req := by
    rw [choose,entered]
    simp only [Option.bind_eq_bind,Option.bind_some,run,issued]
  obtain ⟨s,setup,issued⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp issued
  obtain rfl := Option.some.inj eq
  have restore : (Instance.source h c' s).layout = (firstTicket b h).schema := by
    change shape .first h.x.profile = shape .first b.x.profile
    rw [hx]
  change ((Instance.source h c' s).verify _ _).run (outside H) = _ at endpoint
  rw [unmasked] at endpoint
  refine ⟨_,hit,?_,restore,rfl,rfl,endpoint⟩
  unfold guard at pass
  split at pass
  · next valid =>
    refine ⟨rfl,?_,?_,?_,?_,?_⟩
    · change h.x = b.x ∧ Valid b.x h.cm h.q ∧ _ = some s
      exact ⟨hx,hx ▸ valid.2.1,setup⟩
    · rw [restore]; exact ready
    · rw [restore]; exact measured_size run
    · rw [restore]; exact range_run (firstTicket b h) .first run
    · exact valid.2.2.1.trans (DigitCheck.first_shape h.x.profile).1.symm
  · cases pass

theorem link_second {h : Second.Header}
    (entered : Sequential.middle (pipeline front) b H = some h)
    (run : (secondTicket b h).verify.run H = some c)
    (done : afterSecond (pipeline front) b H h = some prev) :
    StageLink front b H (secondTicket b h) c prev := by
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp entered
  obtain ⟨ha,_,ready⟩ := issued_second parsed
  obtain ⟨c',run',done⟩ := Option.bind_eq_some_iff.mp done
  obtain rfl := Option.some.inj (run'.symm.trans run)
  obtain ⟨v,finished,last⟩ := Option.bind_eq_some_iff.mp done
  obtain rfl := Option.some.inj last
  obtain ⟨req,issued,finished⟩ := Option.bind_eq_some_iff.mp
    (show process₂ (outside H) b h c' = some v from finished)
  obtain ⟨⟨pt,y⟩,endpoint,last⟩ := Option.bind_eq_some_iff.mp finished
  obtain rfl := Option.some.inj last
  have hit : choose front b H .second = some req := by
    rw [choose,entered]
    simp only [Option.bind_eq_bind,Option.bind_some,run,issued]
  obtain ⟨s,setup,issued⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp issued
  obtain rfl := Option.some.inj eq
  have restore : (Instance.carried h c' s).layout = (secondTicket b h).schema := by
    change shape .second h.a = shape .second b.x.profile
    rw [ha]
  change ((Instance.carried h c' s).verify _ _).run (outside H) = _ at endpoint
  rw [unmasked] at endpoint
  refine ⟨_,hit,?_,restore,rfl,rfl,endpoint⟩
  unfold guard at pass
  split at pass
  · next valid =>
    refine ⟨rfl,⟨ha,setup⟩,?_,?_,?_,?_⟩
    · rw [restore]; exact ready
    · rw [restore]; exact measured_size run
    · rw [restore]; exact range_run (secondTicket b h) .second run
    · exact valid.2.2.1.trans (DigitCheck.second_shape h.a).1.symm
  · cases pass

theorem chain {r : Record} (ok : Ran (pipeline front) b H r) :
    ∃ p, Sequential.first (pipeline front) b H = some p ∧
      StageLink front b H r.left r.firstValues p ∧
      StageLink front b H r.right r.secondValues r.ticket.prev := by
  obtain ⟨left,run₁,right,run₂,endAt,_⟩ := ok
  obtain ⟨p,prev,line⟩ := Option.bind_eq_some_iff.mp endAt
  have tie : r.ticket.prev = p := by
    unfold lineTicket at line
    split at line
    · cases line
    · split at line
      · cases line
      · next _ _ =>
        exact congrArg TraceLine.Ticket.prev (Option.some.inj line).symm
  obtain ⟨h,entered,done⟩ := Option.bind_eq_some_iff.mp prev
  obtain ⟨q,firstHit,_⟩ := Option.bind_eq_some_iff.mp entered
  obtain ⟨f,head,finish⟩ := Option.bind_eq_some_iff.mp firstHit
  rw [select,head,Option.map_some] at left
  rw [select,entered,Option.map_some] at right
  have l := Option.some.inj left
  have rr := Option.some.inj right
  rw [← l] at run₁
  rw [← rr] at run₂
  rw [tie,← l,← rr]
  exact ⟨q,firstHit,link_first head run₁ finish,link_second entered run₂ done⟩

end Cryptix.CertiAkita.Direct.Product
