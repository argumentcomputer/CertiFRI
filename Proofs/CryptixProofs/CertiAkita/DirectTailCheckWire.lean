import CryptixProofs.CertiAkita.DirectTailSignPrior

/-!
# Reading the actual carry commitments

Read both images from the corresponding range headers. In any
successful physical prefix they equal the selected tickets' images.
The data for this projection consist of public bytes only.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F)
open DigitCheck (Edge shape)
open Cryptix.CertiAkita.Direct.Sequential (Packet Record Ran)
open Product.Physical (reader)
open TraceLine (Hash Claim)

def readCarry (a : Profile) (e : Edge) (raw : ByteArray) :=
  let n := match e with
    | .first => Reduction.headerBytes a
    | .second => Second.headerBytes a
  readImage? ((raw.extract 256 (256+n)).extract 8 264)

theorem first {p : Packet} {h : Reduction.Header} {front : Front}
    (hit : Sequential.enter front p = some h) :
    readCarry p.x.profile .first p.first = some h.next := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := Option.some.inj done
  exact read

theorem second {p : Packet} {h : Second.Header} {prev : Reduction.Pending}
    (hit : Sequential.nextHeader p prev = some h) :
    readCarry p.x.profile .second p.second = some h.next := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := Option.some.inj done
  exact read

theorem selected {front : Front} {p : Packet} {H : Hash} {r : Record}
    (run : Ran (reader front) p H r) :
    readCarry p.x.profile .first p.first = some r.left.header.next ∧
      readCarry p.x.profile .second p.second = some r.right.header.next := by
  have left := run.1
  have right := run.2.2.1
  rw [Sequential.select] at left
  rw [Sequential.select] at right
  obtain ⟨h,head,eq⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨_,_,entry⟩ := Option.bind_eq_some_iff.mp head
  obtain ⟨k,mid,paired⟩ := Option.map_eq_some_iff.mp right
  obtain ⟨prev,_,parse⟩ := Option.bind_eq_some_iff.mp mid
  rw [← eq,← paired]
  exact ⟨first (p:=p) (front:=front) (h:=h) entry,second parse⟩

end Cryptix.CertiAkita.Direct.Tail.Check
