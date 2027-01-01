import CryptixProofs.CertiAkita.DirectTailSignMeasure

/-!
# Isolating the packed claim of the preceding physical run

The two selected tickets determine the actual shapes of both
readouts. Their lengths follow from the held observations. The
trace-line output retains the second commitment, so the remaining
endpoint failure is precisely a false packed claim on the same
radius-eight predecessor vector.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open TraceLine (Hash Claim)
open DigitCheck (Shape shape)
open Cryptix.CertiAkita.Direct.Sequential (Packet Record Ran Surround)
open Product.Fold (Frame ChildReport Explains₂ ParentReport InitialOK Endpoint)
open ExtractRegistry (World Trial mass born born_nonneg)
open Product.Physical (reader unfinished)
open scoped Classical

def Prior (a : Profile) (s v : Array F) (c : Claim) : Prop :=
  ExtractRegistry.Matches (shape .second a) s 8 c.cm v

def Missing (front : Front) (b : Packet) (x : Input) (s v : Array F)
    (later : Claim → Prop) (H : Hash) : Prop :=
  b.x = x ∧ ∃ c, Sequential.execute (reader front) b H = some c ∧ later c ∧
    Prior x.profile s v c ∧ ¬TraceLine.Correct v c

theorem output_cm {f : Surround} {b : Packet} {H : Hash} {r : Record}
    (run : Ran f b H r) : r.output.cm = r.ticket.prev.cm := by
  have yes := run.2.2.2.2.2.2
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp finish
  exact congrArg Claim.cm (Option.some.inj out).symm

theorem selected_shapes {f : Surround} {b : Packet} {H : Hash} {r : Record}
    (run : Ran f b H r) :
    r.left.schema = shape .first b.x.profile ∧ r.right.schema = shape .second b.x.profile := by
  have left := run.1
  have right := run.2.2.1
  rw [Sequential.select] at left
  rw [Sequential.select] at right
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨_,_,eq'⟩ := Option.map_eq_some_iff.mp right
  rw [← eq,← eq']
  exact ⟨rfl,rfl⟩

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

def earlier (ω : World W) : Prop :=
  letI := Product.Physical.tape ω.1
  let w := ω.2.2.2
  let u := T.read .first ω
  let v := T.read .second ω
  (T.input w).x = x ∧ ∃ r, T.takes ω r ∧
    (¬T.held .first ω ∨ ¬T.held .second ω ∨
      ∃ g : Frame front (T.input w) ω.1 r,
        ChildReport g v ∧ Explains₂ g.child u v ∧ ParentReport g u ∧ ¬InitialOK g (cells w))

theorem prior_held {ω : World W} {r : Record}
    (wide : T.wide = (shape .first x.profile).wide) (radius : T.radius ≤ 8)
    (takes : T.takes ω r) (held : T.held .second ω) :
    Prior x.profile T.setup (T.read .second ω) r.output := by
  have schema : (⟨.second,T.wide⟩ : Shape) = shape .second x.profile := by rw [wide]; rfl
  have image : T.image .second ω = r.output.cm :=
    (Product.Readout.image_choice T takes).2.trans
      ((output_cm takes.1).trans takes.1.2.2.2.2.2.1).symm
  rw [Trial.held,schema,image] at held
  exact ⟨held.1,fun i => (held.2.1 i).trans radius,held.2.2⟩

theorem endpoint_correct {ω : World W} {r : Record}
    (wide : T.wide = (shape .first x.profile).wide)
    (fixed : (T.input ω.2.2.2).x = x) (takes : T.takes ω r)
    (left : T.held .first ω) (right : T.held .second ω)
    (ok : TraceLine.Correct (T.read .second ω) r.output) :
    Endpoint r (T.read .first ω) (T.read .second ω) := by
  obtain ⟨l,r⟩ := selected_shapes takes.1
  rw [fixed] at l r
  rw [Endpoint,l,r]
  have a := left.1
  have b := right.1
  rw [wide] at a b
  exact ⟨a,b,ok⟩

theorem earlier_split (implementation : T.verifier = reader front)
    (wide : T.wide = (shape .first x.profile).wide) (radius : T.radius ≤ 8)
    (ω : World W) (hit : unfinished T front x cells ω) :
    earlier T front x cells ω ∨
      Missing front (T.input ω.2.2.2) x T.setup (T.read .second ω) (T.later ω.2.2.2 ω.1) ω.1 := by
  obtain ⟨fixed,r,takes,gap⟩ := hit
  by_cases left : T.held .first ω
  · by_cases right : T.held .second ω
    · rcases (gap.resolve_left (not_not.mpr left)).resolve_left (not_not.mpr right) with fail|prev
      · have run := takes.1
        rw [implementation] at run
        exact .inr ⟨fixed,r.output,Sequential.ran_iff.mpr ⟨r,run,rfl⟩,takes.2,
          prior_held T x wide radius takes right,
          fun ok => fail (endpoint_correct T x wide fixed takes left right ok)⟩
      · exact .inl ⟨fixed,r,takes,.inr (.inr prev)⟩
    · exact .inl ⟨fixed,r,takes,.inr (.inl right)⟩
  · exact .inl ⟨fixed,r,takes,.inl left⟩

theorem earlier_cost (implementation : T.verifier = reader front)
    (wide : T.wide = (shape .first x.profile).wide) (radius : T.radius ≤ 8) :
    mass T.prover T.queries (unfinished T front x cells) ≤
      mass T.prover T.queries (earlier T front x cells) +
      mass T.prover T.queries (fun ω =>
        let w := ω.2.2.2
        Missing front (T.input w) x T.setup (T.read .second ω) (T.later w ω.1) ω.1) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have nn := born_nonneg T.prover T.queries ω
  split
  · next hit =>
    rcases earlier_split T front x cells implementation wide radius ω hit with l|r
    · rw [ite_eq_left l]
      split <;> linarith only [nn]
    · rw [ite_eq_left r]
      split <;> linarith only [nn]
  · split_ifs <;> linarith only [nn]

end Cryptix.CertiAkita.Direct.Tail.Sign
