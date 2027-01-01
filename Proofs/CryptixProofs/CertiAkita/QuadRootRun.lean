import CryptixProofs.CertiAkita.QuadRootSupport
import CryptixProofs.CertiAkita.QuadWidths
import CryptixProofs.CertiAkita.LinkLiftAxisTarget

/-! # The authenticated input of the public AIR and the matrix request -/

noncomputable section
namespace Cryptix.CertiAkita.QuadRoot

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkPath (Hash)
open QuadPath (channel)
open QuadProduct (encodeRow)
open QuadKernel (Checked)
open WideAir (Public)

theorem key_iff (b : Packet) (k : Key) :
    b.key? = some k ↔ b.size < 100000 ∧ b.ctx = k.ctx ∧ b.cm = encodeRow k.row ∧
      b.tail.size = QuadWire.size k.profile.nv + 32 := by
  constructor
  · intro ok
    unfold Packet.key? at ok
    obtain ⟨_,shape,rest⟩ := Option.bind_eq_some_iff.mp ok
    have small : b.size < 100000 := by
      unfold guard at shape
      split at shape
      · assumption
      · cases shape
    split at rest
    · obtain ⟨a,sel,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨v,read,last⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj last
      exact ⟨small,rfl,(parse_iff ..).mp read,(select_iff ..).mp sel⟩
    · cases rest
  · rintro ⟨small,ctx,cm,len⟩
    have sz : b.ctx.size = 280 := ctx ▸ k.size
    have hit := (select_iff ..).mpr len
    have read := (parse_iff ..).mpr cm
    simp only [Packet.key?,guard,ite_eq_left small,dite_eq_left sz,
      Option.bind_eq_bind,Option.pure_def,Option.bind_some,hit,read]
    cases k
    simp only at ctx
    subst_vars
    rfl

theorem key_unique {b : Packet} {k l : Key} (a : b.key? = some k) (c : b.key? = some l) :
    k = l := Option.some.inj (a.symm.trans c)

variable {H : Hash} {A : WhirHashOracle} {x : Public} {b : Packet} {k : Key}
  {o : OuterAirTransparentResult} {c : Checked} {a : LinkAxis.Axes}

theorem linked_root (r : QuadGame.Run A x b.link H o c a)
    (read : Digest64.ofBytes? (b.air.extract 4 68) = some (oracle H k)) :
    o.root0 = oracle H k := by
  have p := r.prepared
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp p
  obtain ⟨root,sel,replay⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,_,same,_,_⟩ := (WideAir.request_iff ..).mp replay
  exact same.trans (Option.some.inj (sel.symm.trans read))

theorem linked_nv (r : QuadGame.Run A x b.link H o c a) (key : b.key? = some k) :
    c.header.nv = k.profile.nv := by
  have len := (key_iff b k).mp key |>.2.2.2
  have size := r.header.length
  change (b.tail.extract 0 (b.tail.size-32)).size = QuadWire.size c.header.nv at size
  rw [ByteArray.size_extract,len] at size
  unfold QuadWire.size QuadWire.roundBytes at size
  omega

theorem linked_log (r : QuadGame.Run A x b.link H o c a) (key : b.key? = some k) :
    o.zWhir.size = k.profile.logN := by
  have h := (LinkAxis.nv_iff ..).mp r.dim
  rw [linked_nv r key] at h
  cases e : k.profile <;> rw [e] at h <;> simp only [Profile.nv,Profile.logN] at h ⊢ <;> omega

structure Run (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash)
    (o : OuterAirTransparentResult) (c : Checked) (k : Key) (a : LinkAxis.Axes) : Prop where
  key : b.key? = some k
  root : o.root0 = oracle H k
  dimension : c.header.nv = k.profile.nv
  log : o.zWhir.size = k.profile.logN
  link : QuadGame.Run A x b.link H o c a

theorem run (ok : reduceWith A (oracle H) (channel H) x b = some (o,c)) :
    ∃ k a, Run A x b H o c k a := by
  obtain ⟨⟨k,hk,read⟩,accepted⟩ := (reduce_iff ..).mp ok
  obtain ⟨a,r⟩ := QuadGame.run accepted
  exact ⟨k,a,hk,linked_root r read,linked_nv r hk,linked_log r hk,r⟩

end Cryptix.CertiAkita.QuadRoot
