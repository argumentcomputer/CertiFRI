import CryptixProofs.CertiAkita.DirectTailLanes
import CryptixProofs.CertiAkita.DirectTailWire

/-!
# Address uniqueness and support of the parsed tail tape

The seed binds exactly the prior trace claim and the opening row.
Its input excludes the next commitment and the energy. Reading this
one address and the lanes for the live block indices suffices to
determine the complete signed tape used by the fold.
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

theorem seedMessage_size (h : Header) :
    (seedMessage h).size = 700 + 32*h.prev.point.length := by
  simp only [seedMessage,frame_size,frame_nil,claim_size,encodeRow_size,le_size]
  omega

theorem seed_room (h : Header) (len : h.prev.point.length = pointSize h.a) :
    (seedMessage h).size ≤ limit := by
  rw [seedMessage_size,len]
  cases h.a <;> decide +kernel

theorem parsed_seed_room {a : Profile} {prev : TraceLine.Claim} {raw : ByteArray}
    {h : Header} (ok : header? a prev raw = some h) : (seedMessage h).size ≤ limit := by
  obtain ⟨input,profile,_,_,valid⟩ := header_fields ok
  apply seed_room
  rw [input,profile,valid.1]

theorem seedAddress_injective {h k : Header}
    {hr : (seedMessage h).size ≤ limit} {kr : (seedMessage k).size ≤ limit}
    (same : seedAddress h hr = seedAddress k kr) :
    h.prev = k.prev ∧ h.opening = k.opening := by
  have frames := frame_inj hr (congrArg Space.message same)
  simp only [List.cons.injEq] at frames
  exact ⟨claim_bytes_inj frames.1,Option.some.inj
    (((image_iff ..).mpr rfl).symm.trans ((image_iff ..).mpr frames.2.1))⟩

theorem seedAddress_eq_iff {h k : Header}
    (hr : (seedMessage h).size ≤ limit) (kr : (seedMessage k).size ≤ limit) :
    seedAddress h hr = seedAddress k kr ↔ h.prev = k.prev ∧ h.opening = k.opening := by
  refine ⟨seedAddress_injective,?_⟩
  rintro ⟨prev,op⟩
  apply Space.label_injective
  simp only [Space.label,seedAddress,seedMessage,prev,op]

def tapeAddress (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit) :
    Option (Fin (blocks h.a)) → Space
  | none => seedAddress h room
  | some i => laneAddress (G (seedAddress h room)) i.val

theorem tape_at (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit)
    (i : Fin (blocks h.a)) :
    tape G h i.val = QuadShell.draw (G (tapeAddress G h room (some i))) := by
  rw [tape,seedFrom_live G h room,tapeAddress]

theorem tape_parsed (G : Hash) {a : Profile} {prev : TraceLine.Claim} {raw : ByteArray}
    {h : Header} (ok : header? a prev raw = some h) (i : ℕ) :
    tape G h i = QuadShell.draw (G (laneAddress (G (seedAddress h (parsed_seed_room ok))) i)) := by
  rw [tape,seedFrom_live G h (parsed_seed_room ok)]

theorem tapeAddress_off (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit)
    (i : Option (Fin (blocks h.a))) :
    (tapeAddress G h room i).personal ≠ productTag.toUTF8 := by
  cases i
  · exact seed_off h room
  · exact lane_off _ _

theorem tapeAddress_injective (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit) :
    Function.Injective (tapeAddress G h room) := by
  rintro (_|i) (_|j) eq
  · rfl
  · exact False.elim (seed_ne_lane h room _ _ eq)
  · exact False.elim (seed_ne_lane h room _ _ eq.symm)
  · exact congrArg some (lane_injective h _ eq)

theorem tapeAddress_count (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit) :
    (Finset.univ.image (tapeAddress G h room)).card = blocks h.a + 1 := by
  rw [Finset.card_image_of_injective _ (tapeAddress_injective G h room),Finset.card_univ,
    Fintype.card_option,Fintype.card_fin]

theorem tape_support {G J : Hash} (h : Header) (room : (seedMessage h).size ≤ limit)
    (agree : ∀ i, G (tapeAddress G h room i) = J (tapeAddress G h room i))
    (i : Fin (blocks h.a)) : tape G h i.val = tape J h i.val := by
  have seedEq : G (seedAddress h room) = J (seedAddress h room) := agree none
  rw [tape_at G h room,tape_at J h room,agree,tapeAddress,tapeAddress,seedEq]

end Cryptix.CertiAkita.Direct.Tail
