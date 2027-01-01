import CryptixProofs.CertiAkita.DirectTailNative
import CryptixProofs.CertiAkita.DirectTailCommit
import CryptixProofs.CertiAkita.DirectPairSound

/-!
# Recorded readout for the third commitment

The terminal continuation uses only the issued pending claim.
The decoder gets the measured basis. The mathematical mode ranges
over actual measured executions, grouped by the outside table and
the commitment. Neither the proof nor its last point is a key field.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)
open Product.Physical (failed failure)
open ExtractRegistry (Basis World Samples mass marginal born born_nonneg disturbance)

theorem done_shape {b : Packet} {proof : ByteArray} {H : Hash} {c : TraceLine.Claim}
    {h : Header} {s : Array F} {p : Pending} (done : Done b proof H c h s p) :
    p.cm = h.next ∧ p.point.length = Tail.variables h.a ∧
    p.session = nextSession c proof p.point p.value := by
  obtain ⟨_,read,_,ok⟩ := done
  rw [program_run] at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,len,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj ok
  obtain rfl := (header_exact read).2.1
  unfold guard at len
  split at len
  · exact ⟨rfl,by assumption,rfl⟩
  · cases len

def Matches (a : Profile) (s : Array F) (cm : Image) (u : Array F) :=
  u.size = active a ∧ Sum.Weak u ∧ commit a s u = cm

def Explained (h : Header) (s : Array F) (H : Hash) (p : Pending) (u : Array F) :=
  Matches h.a s h.next u ∧ Opened u p ∧ Sum.MatrixHolds h s (tape H h) u ∧
    Sum.actualEnergy u = h.energy ∧ ∀ i, Sum.magnitude u i ≤ h.energy.sqrt

structure Route (W : Type) where
  front : Front
  input : W → Packet
  proof : W → ByteArray
  later : W → Hash → Pending → Prop

namespace Route

variable {W : Type} (r : Route W)

def pull {U : Type} (f : U → W) : Route U :=
  ⟨r.front,r.input ∘ f,r.proof ∘ f,r.later ∘ f⟩

def passed (w : W) (H : Hash) (c : TraceLine.Claim) :=
  ∃ h s p, Done (r.input w) (r.proof w) H c h s p ∧ r.later w H p

def backed (w : W) (H : Hash) (c : TraceLine.Claim) :=
  ∃ h s p u, Done (r.input w) (r.proof w) H c h s p ∧ r.later w H p ∧ Explained h s H p u

def bad (pin : Public) := failed pin r.front r.input r.passed

theorem bad_bytes (pin : Public) (w : W) :
    r.bad pin w blake ↔ pin.input = some (r.input w).x ∧
      (∃ p, native pin r.front (r.input w) (r.proof w) = some p ∧ r.later w blake p) ∧
      ¬Product.Fold.Relation pin r.front (r.input w) := by
  unfold bad failed
  apply and_congr_right
  intro valid
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨c,prev,h,s,p,ok,k⟩
    exact ⟨p,(native_iff valid ..).mpr ⟨c,h,s,prev,ok⟩,k⟩
  · rintro ⟨p,exec,k⟩
    obtain ⟨c,h,s,prev,done⟩ := (native_iff valid ..).mp exec
    exact ⟨c,prev,h,s,p,done,k⟩

def pick (G : Hash) (w : W) := choose r.front (r.input w) (r.proof w) G

def key (ω : World W) : Hash × Image :=
  let G := hide region ω.1
  (G,((r.pick G ω.2.2.2).map (fun z => z.h.next)).getD default)

variable (x : Input) (s : Array F) (read : Basis W → Array F)

def Seen (ω : World W) :=
  let w := ω.2.2.2
  (r.input w).x = x ∧ ∃ c h p,
    Before r.front (r.input w) ω.1 = some c ∧ Done (r.input w) (r.proof w) ω.1 c h s p ∧
    r.later w ω.1 p ∧ Matches h.a s h.next (read ω.2) ∧ Opened (read ω.2) p

theorem held {ω : World W} (ok : r.Seen x s read ω) :
    Matches x.profile s (r.key ω).2 (read ω.2) := by
  obtain ⟨input,_,h,_,prev,done,_,eq,_⟩ := ok
  have prof := (header_exact done.2.1).2.2.1
  rw [input] at prof
  simp only [key,pick,selected prev done,Option.map_some,Option.getD_some]
  rwa [prof] at eq

variable [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)

def samples : Samples (World W) (Hash × Image) (Array F) where
  key := r.key
  read ω := read ω.2
  mass ω := if r.Seen x s read ω then born A Q ω else 0
  nonneg ω := by
    split
    · exact born_nonneg ..
    · exact le_rfl

def book (G : Hash) : Register := fun row => (r.samples x s read A Q).mode (G,row)

omit [Fintype W] in
theorem same_commit {l t : World W} (left : r.Seen x s read l) (right : r.Seen x s read t)
    (same : r.key l = r.key t) (different : read l.2 ≠ read t.2) :
    hide region l.1 = hide region t.1 ∧
    Matches x.profile s (r.key l).2 (read l.2) ∧
    Matches x.profile s (r.key l).2 (read t.2) ∧ read l.2 ≠ read t.2 := by
  have second := r.held x s read right
  rw [← same] at second
  exact ⟨(Prod.mk.inj same).1,r.held x s read left,second,different⟩

end Route

end Cryptix.CertiAkita.Direct.Tail.Replay
