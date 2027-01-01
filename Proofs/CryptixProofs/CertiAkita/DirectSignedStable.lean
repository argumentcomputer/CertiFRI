import CryptixProofs.CertiAkita.DirectSignedJoint
import CryptixProofs.CertiAkita.DirectSignedMaskProblem

/-!
# The seed of the carried fold is fixed off the second lane domain

The first endpoint includes the terminal scalar of its product
check, so stability needs the whole first product execution. The
second header is then parsed against exactly that endpoint.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open SignedMask (rest rest_off)
open Cryptix.CertiAkita.Direct.Sequential (afterFirst)

theorem other_lane (H : Hash) (d : Digest64) :
    @readLane _ (tape (rest .second H)) .first d = @readLane _ (tape H) .first d := by
  funext i
  have ne : (laneAddress .first d i).personal ≠ Extract.label .second := by
    change Extract.label .first ≠ Extract.label .second
    decide +kernel
  rw [draw,draw,rest_off _ _ ne]

theorem same_source (h : Header) (c : Claims) (s : Array F) (H : Hash) :
    @Product.first _ (tape (rest .second H)) h c s = @Product.first _ (tape H) h c s := by
  funext a
  unfold Product.first
  rw [other_lane]

theorem source_run (h : Header) (c : Claims) (s : Array F) (H : Hash) (sc raw : ByteArray) :
    let p := Instance.source h c s
    (@Instance.verify _ (tape (rest .second H)) p sc raw).run (outside (rest .second H)) =
      (@Instance.verify _ (tape H) p sc raw).run (outside H) := by
  intro p
  have same : @Instance.verify _ (tape (rest .second H)) p sc raw =
      @Instance.verify _ (tape H) p sc raw := by
    have e1 : @Instance.initial _ (tape (rest .second H)) p =
        @Instance.initial _ (tape H) p := by
      funext a
      simp only [p,Instance.initial]
      rw [same_source]
    have e2 : @Instance.publicWeight _ (tape (rest .second H)) p =
        @Instance.publicWeight _ (tape H) p := by
      funext a
      simp only [p,Instance.publicWeight]
      rw [same_source]
    unfold Instance.verify
    rw [e1,e2]
  rw [same,@unmasked _ (tape H),@unmasked _ (tape H)]
  apply @run_local _ (tape H)
  intro z hit
  have ne : z.personal ≠ Extract.label .second := by rw [region_tag hit];decide +kernel
  exact rest_off _ _ ne

theorem process_same (h : Header) (c : Claims) (b : Packet) (H : Hash) :
    @process₁ _ (tape (rest .second H)) (outside (rest .second H)) b h c =
      @process₁ _ (tape H) (outside H) b h c := by
  simp only [process₁,left,Request.run,Option.bind_eq_bind,Option.bind_assoc,Option.pure_def,
    Option.bind_some,source_run]

theorem range_same (t : Ticket .first) (H : Hash) :
    t.verify.run (rest .second H) = t.verify.run H := by
  apply Sequential.local_run
  intro z localTo
  apply rest_off
  exact fun eq => (separate_signed (z:=z) ⟨.second,eq⟩).1 (.inl localTo)

theorem start_same (f : Front) (b : Packet) (H G : Hash) :
    start (reader f) b H = start (reader f) b G := by simp only [start,reader]

theorem first_stable (f : Front) (b : Packet) (H : Hash) :
    Sequential.first (reader f) b (rest .second H) = Sequential.first (reader f) b H := by
  have step : afterFirst (reader f) b (rest .second H) = afterFirst (reader f) b H := by
    funext h
    simp only [afterFirst,reader,range_same]
    rw [tape_outside,tape_outside]
    simp only [process_same]
  rw [Sequential.first,Sequential.first,start_same _ _ _ H,step]

def seedAt (front : Front) (b : Packet) (H : Hash) : Edge → Digest64
  | .first => ((start (reader front) b H).map (fun h => seed h.x h.q h.opening)).getD default
  | .second => ((Sequential.middle (reader front) b H).map Second.seed).getD default

theorem seed_stable (front : Front) (b : Packet) (H : Hash) (e : Edge) :
    seedAt front b (rest e H) e = seedAt front b H e := by
  cases e
  · rw [seedAt,seedAt,start_same _ _ _ H]
  · rw [seedAt,seedAt,Sequential.middle,Sequential.middle,first_stable]

variable {front : Front} {b : Packet} {H : Hash} {r : Record}

theorem seed_parent (h : Header) (ran : start (frozen front H) b H = some h) :
    seedAt front b H .first = seed h.x h.q h.opening := by
  have inputs : start (reader front) b H = start (frozen front H) b H := by
    simp only [start,reader,frozen,pipeline]
  rw [seedAt,inputs,ran,Option.map_some,Option.getD_some]

theorem seed_child (h : Second.Header) (ran : Sequential.middle (frozen front H) b H = some h) :
    seedAt front b H .second = Second.seed h := by
  rw [seedAt,middle_eq,ran];rfl

end Cryptix.CertiAkita.Direct.Product.Physical
