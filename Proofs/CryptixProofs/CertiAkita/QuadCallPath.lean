import CryptixProofs.CertiAkita.QuadCallRows
import CryptixProofs.CertiAkita.QuadPathWalk

/-! # The header and the sequential work checks use the listed inputs -/

noncomputable section
namespace Cryptix.CertiAkita.QuadCalls

open Cryptix.CertiFRI
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Space toDigest)
open LinkPath (Hash)
open LinkCoin.Calls (blocks)
open QuadPath (channel parent drawPlace)
open QuadWire (Header Progress)

open QuadPath (prefix? slice)
open QuadWire (start round? offset)

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64} {t : Header}

attribute [local irreducible] QuadDraw.post? LinkWire.unsigned? LinkWire.report? LinkWire.moment?
  List.mapM QuadPath.channel QuadField.read? QuadDraw.draw?

theorem header (h : QuadHeader.Receipt H nv ctx root air wire t) :
    Access H 85 ((379+air.size)/128+225) (fun G =>
      QuadWire.header? (channel G) nv ctx root air wire = some t) := by
  have acc := (((seed h).and (bind h)).and (gold H t.seed)).and (post H t.state)
  refine acc.map ?_
  rintro G ⟨⟨⟨hs,hb⟩,hg⟩,hp⟩
  have ok := h.selected
  have shape : (LinkWire.validContext ctx && air.size != 0 && air.size ≤ 2^20 &&
      wire.size == QuadWire.size nv) = true := by
    simp only [LinkWire.validContext,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
    exact ⟨⟨⟨⟨h.ctxSize,h.context⟩,h.nonempty⟩,h.airBound⟩,h.length⟩
  simp only [QuadWire.header?,guard,ite_eq_left ok,ite_eq_left shape,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,h.nonce,ite_eq_left h.work,hs,hg,
    h.gold,h.reports,h.moments,hb,QuadPath.channel_post_row,hp,h.post,Array.toArray_toList]
  rw [← h.nv_eq]

theorem rounds (len : wire.size = QuadWire.size t.nv) (cap : t.nv ≤ 32)
    {j : ℕ} (lt : j ≤ t.nv) {u : Progress} (run : prefix? H wire t j = some u) :
    Access H (2*j) (3*j) (fun G => prefix? G wire t j = some u) := by
  induction j generalizing u with
  | zero => exact ⟨[],rfl,rfl,fun _ _ => run⟩
  | succ j ih =>
    obtain ⟨v,a,b,r,hv,ha,hb,hr,rfl⟩ := QuadPath.prefix_succ u run
    have hi : j < 32 := by omega
    have size := QuadPath.slice_size len lt
    let m : QuadPath.Message := ⟨toDigest v.state,⟨j,hi⟩,slice wire j,size⟩
    let d := QuadPath.next H wire j v.state
    have charge : blocks (parent (.step m)) = 2 := by
      rw [blocks,QuadPath.step_message,QuadPath.step_size]
    have acc := ((ih (Nat.le_of_succ_le lt) hv).and (single H _ _ charge)).and
      (single H _ _ (draw_blocks (toDigest d) 3))
    rw [Nat.mul_succ,Nat.mul_succ]
    refine acc.map ?_
    rintro G ⟨⟨past,hs⟩,hd⟩
    have state : (channel G).step v.state j (slice wire j) = d := by
      unfold d QuadPath.next
      rw [QuadPath.channel_step _ _ _ _ hi size,QuadPath.channel_step _ _ _ _ hi size]
      exact congrArg toP3Digest hs
    have draw : (channel G).draw d 3 = (channel H).draw d 3 := by
      rw [QuadPath.channel_draw,QuadPath.channel_draw]
      exact hd
    change QuadDraw.draw? ((channel H).draw d 3) = some r at hr
    have split : prefix? G wire t (j+1) =
        (prefix? G wire t j).bind (fun u => round? (channel G) wire u j) := by
      simp only [prefix?,List.range_succ,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,
        bind_pure,Option.bind_eq_bind]
    unfold slice at state
    simp only [split,past,round?,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      ha,hb,state,draw,hr]
    rfl

end Cryptix.CertiAkita.QuadCalls
