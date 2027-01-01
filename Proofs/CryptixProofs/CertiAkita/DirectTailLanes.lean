import Cryptix.CertiAkita.DirectTailBase
import CryptixProofs.CertiAkita.DirectOracleSplit
import CryptixProofs.CertiAkita.DirectRangeFrame
import CryptixProofs.CertiAkita.QuadShellValid

/-!
# Direct packed-tail lanes in the physical oracle

The seed uses the PFold03 frame of the previous claim and opening.
Each PLane03 frame uses the whole seed and the eight-byte index.
Both kinds of addresses survive hiding all NProd03 answers.
The total seed function uses the executable value for messages
outside the finite oracle space. Every parsed header fits that space.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open DigitCheck (frame_size frame_nil frame_inj limit)
open OracleSplit (hide join)

def seedMessage (h : Header) := framed [h.prev.bytes,encodeRow h.opening,le 4 2]

def seedAddress (h : Header) (room : (seedMessage h).size ≤ limit) : Space :=
  ⟨"IX.Akita.PFold03".toUTF8,seedMessage h,rfl,room⟩

def laneAddress (d : Digest64) (i : ℕ) : Space :=
  ⟨"IX.Akita.PLane03".toUTF8,framed [d.toBytes,le 8 i],rfl,by
    rw [frame_size,frame_size,Digest64.toBytes_size,le_size,frame_nil]
    decide⟩

def seedFrom (G : Hash) (h : Header) : Digest64 :=
  if room : (seedMessage h).size ≤ limit then G (seedAddress h room) else seed h

def tape (G : Hash) (h : Header) (i : ℕ) : QuadShell.Challenge :=
  QuadShell.draw (G (laneAddress (seedFrom G h) i))

theorem seedFrom_live (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit) :
    seedFrom G h = G (seedAddress h room) := by rw [seedFrom,dite_eq_left room]

theorem seedFrom_blake (h : Header) : seedFrom blake h = seed h := by
  unfold seedFrom
  split <;> rfl

theorem tape_blake (h : Header) : tape blake h = lane (seed h) := by
  funext i
  rw [tape,seedFrom_blake]
  rfl

theorem tape_valid (G : Hash) (h : Header) (i : ℕ) : QuadShell.Valid (tape G h i) :=
  QuadShell.draw_valid _

theorem laneAddress_size (d : Digest64) (i : ℕ) : (laneAddress d i).message.size = 88 := by
  simp only [laneAddress,frame_size,Digest64.toBytes_size,le_size,frame_nil]

theorem laneAddress_injective {d d' : Digest64} {i j : ℕ} (hi : i < 2^32) (hj : j < 2^32)
    (eq : laneAddress d i = laneAddress d' j) : d = d' ∧ i = j := by
  have msg := frame_inj (laneAddress d i).messageBound (congrArg Space.message eq)
  simp only [List.cons.injEq] at msg
  exact ⟨Digest64.toBytes_injective msg.1,DigitCheck.layout_word hi hj msg.2.1⟩

theorem lane_index_limit (a : Profile) : blocks a < 2^32 := by cases a <;> decide +kernel

theorem live_lane_unique {h k : Header} {d d' : Digest64} {i j : ℕ}
    (hi : i < blocks h.a) (hj : j < blocks k.a)
    (eq : laneAddress d i = laneAddress d' j) : d = d' ∧ i = j :=
  laneAddress_injective (hi.trans (lane_index_limit h.a)) (hj.trans (lane_index_limit k.a)) eq

theorem lane_injective (h : Header) (d : Digest64) :
    Function.Injective (fun i : Fin (blocks h.a) => laneAddress d i.val) := by
  intro i j eq
  exact Fin.ext (live_lane_unique (h:=h) (k:=h) i.isLt j.isLt eq).2

theorem seed_ne_lane (h : Header) (room : (seedMessage h).size ≤ limit) (d : Digest64) (i : ℕ) :
    seedAddress h room ≠ laneAddress d i := by
  intro eq
  have ne : "IX.Akita.PFold03".toUTF8 ≠ "IX.Akita.PLane03".toUTF8 := by decide +kernel
  exact ne (congrArg Space.personal eq)

theorem seed_off (h : Header) (room : (seedMessage h).size ≤ limit) :
    (seedAddress h room).personal ≠ productTag.toUTF8 := by
  exact (by decide +kernel : "IX.Akita.PFold03".toUTF8 ≠ productTag.toUTF8)

theorem lane_off (d : Digest64) (i : ℕ) :
    (laneAddress d i).personal ≠ productTag.toUTF8 := by
  exact (by decide +kernel : "IX.Akita.PLane03".toUTF8 ≠ productTag.toUTF8)

theorem seedFrom_stable {G J : Hash} (h : Header)
    (agree : ∀ z : Space, z.personal ≠ productTag.toUTF8 → G z = J z) :
    seedFrom G h = seedFrom J h := by
  unfold seedFrom
  split
  · exact agree _ (seed_off _ _)
  · rfl

theorem tape_stable {G J : Hash} (h : Header)
    (agree : ∀ z : Space, z.personal ≠ productTag.toUTF8 → G z = J z) :
    tape G h = tape J h := by
  funext i
  rw [tape,tape,seedFrom_stable h agree,agree _ (lane_off _ _)]

theorem tape_hide (G : Hash) (h : Header) :
    tape (hide (fun z => z.personal = productTag.toUTF8) G) h = tape G h :=
  tape_stable h (fun _ off => OracleSplit.outside _ off _)

theorem tape_join (G J : Hash) (h : Header) :
    tape (join (fun z => z.personal = productTag.toUTF8) G J) h = tape J h :=
  tape_stable h (fun _ off => ite_eq_right off)

end Cryptix.CertiAkita.Direct.Tail
