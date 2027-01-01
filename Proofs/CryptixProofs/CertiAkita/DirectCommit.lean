import CryptixProofs.CertiAkita.DirectOpeningCodec
import CryptixProofs.CertiAkita.QuadMatrixCommit
import CryptixProofs.CertiAkita.QuadCompress

/-!
# Direct commitment on the full live prefix

The two layouts share a setup across both matrix views and compression.
For two distinct columns at the selected length, equal public F rows
give a concrete disagreement at one of the four stages. This statement
retains the computational event and does not price it.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (p F E)
open QuadProduct (encodeRow encodeRow_at encodeRow_size)
open Fp128 (le le_size)

open QuadMatrixCommit (outer images padded)

def rawRow (a : Profile) (setup cells : Array F) :=
  outer setup (images setup cells a.width a.width) a.width

variable {x : Input} {setup cells other : Array F} {cm : Image}

theorem commit_iff :
    commit? x setup cells = some cm ↔
    x.allowed ∧ setup.size = x.profile.capacity ∧ cells.size = x.live ∧
    QuadCompress.compress setup (rawRow x.profile setup cells) = cm := by
  constructor
  · intro ok
    obtain ⟨_,pass,last⟩ := Option.bind_eq_some_iff.mp ok
    unfold guard at pass
    split at pass
    · next h => exact ⟨h.1,h.2.1,h.2.2,Option.some.inj last⟩
    · cases pass
  · rintro ⟨active,len,exactSize,rfl⟩
    simp only [commit?,guard,active,len,exactSize,and_self,ite_true,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,rawRow]

theorem receipt (ok : commit? x setup cells = some cm) :
    QuadMatrixCommit.Receipt setup cells x.profile.width x.profile.width
      (rawRow x.profile setup cells).toArray ∧
    QuadCompress.compress? setup (rawRow x.profile setup cells) = some cm := by
  obtain ⟨active,len,exactSize,eq⟩ := commit_iff.mp ok
  obtain ⟨volume,pos,_,outerRoom,room,_⟩ := geometry x.profile
  constructor
  · apply (QuadMatrixCommit.commit?_iff ..).mp
    apply (QuadMatrixCommit.accepted ..).mpr
    refine ⟨⟨pos,pos,?_,outerRoom.trans_eq len.symm,?_⟩,rfl⟩
    · rw [len,Profile.capacity,Nat.mul_comm 8]
    · rw [volume,exactSize]
      exact active.2.1
  · rw [QuadCompress.compress?,len,ite_eq_left room,eq]

def Disagreement (a : Profile) (setup left right : Array F) : Prop :=
  QuadMatrixCommit.Collision setup left right a.width a.width ∨
    QuadCompress.Collision setup (rawRow a setup left) (rawRow a setup right)

theorem commitment_binding (first : commit? x setup cells = some cm)
    (second : commit? x setup other = some cm) (ne : cells ≠ other) :
    Disagreement x.profile setup cells other := by
  obtain ⟨live,_,size,left⟩ := commit_iff.mp first
  obtain ⟨_,_,size',right⟩ := commit_iff.mp second
  have fit : cells.size ≤ x.profile.width*x.profile.width*1024 := by
    rw [(geometry x.profile).1,size]
    exact live.2.1
  have different := mt (QuadMatrixCommit.padded_eq_iff (size.trans size'.symm) fit).mp ne
  exact QuadCompress.commitment_binding_bytes different
    (congrArg encodeRow (left.trans right.symm))

theorem derived_receipt {front : Front} {q : OpeningRequestV1} {sectionBytes : ByteArray}
    (ok : commit? x setup cells = some cm)
    (read : derive? front x (encodeRow cm) sectionBytes = some q) :
    q.root = root x cm ∧ q.point.length = x.profile.nv ∧
    front x sectionBytes (root x cm) = some q ∧
    QuadMatrixCommit.Receipt setup cells x.profile.width x.profile.width
      (rawRow x.profile setup cells).toArray ∧
    QuadCompress.compress? setup (rawRow x.profile setup cells) = some cm := by
  obtain ⟨row,same,_,actual,_,rootOk,len⟩ := derive_iff.mp read
  obtain rfl := QuadMatrixCommit.encodeRow_injective same
  exact ⟨rootOk,len,actual,receipt ok⟩

end Cryptix.CertiAkita.Direct
