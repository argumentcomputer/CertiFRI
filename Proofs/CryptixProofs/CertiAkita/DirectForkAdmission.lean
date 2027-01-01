import CryptixProofs.CertiAkita.DirectForkAdmissionTape

/-!
# Bounded physical admission of an adaptive signed anchor

Admission runs the prefix, the seed and lane bank, the packed-tail
product and the supplied continuation. It never consults the private
diagnostic, a selected neighbor, or the relation to be proved.
The retained table and the seed-only result share the same query cap.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (F)
open QuadShell (Challenge)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Reduction (Pending)
open TraceLine (Hash)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind)
open DigitCheck (Program andThen? run_next bound_next)
open Direct.Tail (Header blocks seedAddress seedFrom seedFrom_live seedMessage tape
  laneReads laneReads_bound laneReads_trace laneAddress readTape readTape_run cachedTape
  header? headerBytes header_fields parsed_seed_room evaluate_cached)
open Direct.Tail.Replay (Route Before Done program program_run finish)
open Direct.Tail.Sign (selectHeader selectHeader_bound atSeed)

abbrev Later (W : Type) := W → Pending → Calls Bool

def afterHeader (s : Array F) (proof : ByteArray) (check : Pending → Calls Bool)
    (h : Header) : Program Cache :=
  andThen? (prefetch h) fun out =>
    andThen? (program h s (fun i => out.2[i]!) proof) fun q =>
      (check q).bind fun ok => .pure (if ok then some out.1 else none)

theorem afterHeader_bound (s : Array F) (proof : ByteArray) (check : Pending → Calls Bool)
    (h : Header) {L : ℕ} (bound : ∀ q, (check q).QueryBound L) :
    (afterHeader s proof check h).QueryBound (93+L) := by
  rw [show 93+L = 70+(23+L) by omega]
  refine bound_next (prefetch_bound h) fun out => ?_
  refine bound_next (Direct.Tail.Replay.cost ..) fun q => ?_
  exact (bound q).bind (m:=0) fun _ => by trivial

theorem afterHeader_iff (s : Array F) (proof : ByteArray) (check : Pending → Calls Bool)
    (h : Header) (H : Hash) (out : Cache) (room : (seedMessage h).size ≤ DigitCheck.limit) :
    (afterHeader s proof check h).run H = some out ↔
      ∃ q, (program h s (tape H h) proof).run H = some q ∧ (check q).run H = true ∧
        cacheOf h.a H (seedFrom H h) = out := by
  rw [afterHeader,run_next,prefetch_run h H room,Option.bind_some,run_next,
    Option.bind_eq_some_iff,← cached_program]
  refine exists_congr fun q => ?_
  apply and_congr_right
  intro _
  rw [OracleComp.run_bind,OracleComp.run_pure]
  cases (check q).run H <;> simp

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (later : Later W)

def precheck (w : W) : Prop :=
  (r.input w).x = x ∧ Direct.Tail.Replay.Fits (r.input w) (r.proof w) ∧
    QuadSetup.derive? x.profile.capacity = some s

instance (w : W) : Decidable (precheck r x s w) := by
  unfold precheck Direct.Tail.Replay.Fits
  infer_instance

def admissionCache (w : W) : Program Cache :=
  if precheck r x s w then
    andThen? (selectHeader r.front (r.input w) (r.proof w))
      (afterHeader s (r.proof w) (later w))
  else .pure none

def admission (w : W) : Program Digest64 :=
  andThen? (admissionCache r x s later w) fun out => .pure (some out.seed)

theorem admissionCache_bound {L : ℕ} (bound : ∀ w q, (later w q).QueryBound L) (w : W) :
    (admissionCache r x s later w).QueryBound (1592+L) := by
  unfold admissionCache
  split
  · rw [show 1592+L = 1499+(93+L) by omega]
    exact bound_next (selectHeader_bound ..) (fun h => afterHeader_bound _ _ _ h (bound w))
  · trivial

theorem admission_bound {L : ℕ} (bound : ∀ w q, (later w q).QueryBound L) (w : W) :
    (admission r x s later w).QueryBound (1592+L) :=
  bound_next (m:=0) (admissionCache_bound r x s later bound w) fun _ => by trivial

theorem select_iff (w : W) (H : Hash) (h : Header) :
    (selectHeader r.front (r.input w) (r.proof w)).run H = some h ↔
      Before r.front (r.input w) H = some h.prev ∧
      header? (r.input w).x.profile h.prev ((r.proof w).extract 0 headerBytes) = some h := by
  rw [selectHeader,run_next,Direct.Tail.Sign.stream_exact]
  constructor
  · intro ok
    obtain ⟨c,prev,read⟩ := Option.bind_eq_some_iff.mp ok
    rw [OracleComp.run_pure] at read
    obtain rfl := (header_fields read).1
    exact ⟨prev,read⟩
  · rintro ⟨prev,read⟩
    rw [prev,Option.bind_some,OracleComp.run_pure,read]

variable (exec : ∀ w q H, (later w q).run H = true ↔ r.later w H q)
include exec

theorem admissionCache_iff (w : W) (H : Hash) (out : Cache) :
    (admissionCache r x s later w).run H = some out ↔
      Accepted r x s w H ∧ cacheOf x.profile H (atSeed r w H) = out := by
  constructor
  · intro yes
    rw [admissionCache] at yes
    split at yes
    · next good =>
      obtain ⟨input,fit,setup⟩ := good
      rw [run_next] at yes
      obtain ⟨h,hit,final⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨before,read⟩ := (select_iff r w H h).mp hit
      obtain ⟨q,run,pass,eq⟩ := (afterHeader_iff _ _ _ _ _ _ (parsed_seed_room read)).mp final
      rw [← input] at setup
      have issue : Issued r x s w H h q :=
        ⟨input,before,⟨fit,read,setup,run⟩,(exec w q H).mp pass⟩
      exact ⟨⟨h,q,issue⟩,by rw [issue.seed,← issue.shape.1];exact eq⟩
    · cases yes
  · rintro ⟨⟨h,q,issue⟩,eq⟩
    obtain ⟨fit,read,setup,run⟩ := issue.2.2.1
    have gate : precheck r x s w := ⟨issue.1,fit,by rwa [← issue.1]⟩
    rw [admissionCache,ite_eq_left gate,run_next,(select_iff r w H h).mpr ⟨issue.2.1,read⟩,
      Option.bind_some,afterHeader_iff _ _ _ _ _ _ (parsed_seed_room read)]
    exact ⟨q,run,(exec w q H).mpr issue.2.2.2,by rwa [issue.shape.1,← issue.seed]⟩

theorem admission_iff (w : W) (H : Hash) (d : Digest64) :
    (admission r x s later w).run H = some d ↔
      Accepted r x s w H ∧ atSeed r w H = d := by
  rw [admission,run_next,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨out,read,ok⟩
    obtain ⟨accepted,rfl⟩ := (admissionCache_iff r x s later exec w H out).mp read
    exact ⟨accepted,Option.some.inj ok⟩
  · rintro ⟨accepted,rfl⟩
    exact ⟨_,(admissionCache_iff r x s later exec w H _).mpr ⟨accepted,rfl⟩,rfl⟩

theorem admissionCache_data {w : W} {H : Hash} {out : Cache}
    (ok : (admissionCache r x s later w).run H = some out) :
    Accepted r x s w H ∧ atSeed r w H = out.seed ∧ out.lanes.size = blocks x.profile ∧
    ∀ i : Index x.profile, out.lanes[i.val]! = H (addr out.seed i) := by
  obtain ⟨acc,rfl⟩ := (admissionCache_iff r x s later exec w H out).mp ok
  exact ⟨acc,rfl,cache_size ..,cache_lane x.profile H (atSeed r w H)⟩

/-- The executable bank can use the returned digests without any
additional reads of the anchor oracle. -/
theorem admissionCache_bank {w : W} {H : Hash} {out : Cache}
    (ok : (admissionCache r x s later w).run H = some out)
    (read : W → Array F) (zs : Replies W x.profile) :
    bank x.profile (fun i => out.lanes[i.val]!) (read w) (fun i => ((zs i).1,read (zs i).2)) =
      run x.profile read out.seed H w zs := by
  have agree := (admissionCache_data r x s later exec ok).2.2.2
  rw [funext agree]
  rfl

theorem admission_bytes {pin : Sequential.Public} (valid : pin.input = some x)
    (setup : QuadSetup.derive? x.profile.capacity = some s) (w : W) (d : Digest64) :
    (admission r x s later w).run LinkDigest.blake = some d ↔
      ((r.input w).x = x ∧
        ∃ p, Direct.Tail.Replay.native pin r.front (r.input w) (r.proof w) = some p ∧
          r.later w LinkDigest.blake p) ∧ atSeed r w LinkDigest.blake = d := by
  rw [admission_iff r x s later exec,accepted_bytes valid setup]

end Cryptix.CertiAkita.Direct.Fork.Tail
