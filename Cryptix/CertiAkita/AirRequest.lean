import Cryptix.CertiAkita.AirWire

/-!
# Shape of every accepted opening request

The reduction fixes all row coordinates before the column draw.
Neither the claimed packed value nor the column point comes from the
opening backend. These properties hold for adversarial bytes as well.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr

variable {n : Nat} {H : Oracle n} {ctx : Context} {cm : Commitment}
  {b : ByteArray} {req : Request}

def OpeningAt (H : Oracle n) (h : Head n) (p : Packet) (req : Request) : Prop :=
  ∃ (link : Cryptix.CertiBlake2b.Digest64) (z : List Ext) (len : z.length = n) (r : Ext),
    req.link = H (.batch h link z len p.targets p.width p.nonce) ∧
    OuterRound.draw? req.link = some r ∧ req.point = z ++ powers 5 r ∧
    req.value = eval (powers 5 r) p.val

private theorem chain_shape {h : Head n} {p : Packet} {c : Cursor}
    (run : chainWith H ctx h p c = some req) : OpeningAt H h p req := by
  unfold chainWith at run
  split at run
  · obtain ⟨⟨link,lam⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨out,_,run⟩ := Option.bind_eq_some_iff.mp run
    unfold batchWith at run
    split at run
    · next ok =>
      obtain ⟨r,draw,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact ⟨out.link,out.point,ok.1,r,rfl,draw,rfl,rfl⟩
    · cases run
  · cases run

private theorem after_shape {p : Packet} {s : OuterGkr.State}
    (run : afterTree H ctx p s = some req) :
    ∃ size, OpeningAt H ⟨ctx.anchor,s,size⟩ p req := by
  unfold afterTree at run
  split at run
  · next size =>
    obtain ⟨c,_,run⟩ := Option.bind_eq_some_iff.mp run
    exact ⟨size,chain_shape run⟩
  · cases run

private theorem reduce_shape (st : Context)
    (run : (do
      let p ← parse? n b
      let s ← V2.replayWith (fun k => H (.tree k)) st (n+5) p.tree
      afterTree H st p s) = some req) :
    n ≤ 252 ∧ b.size = byteSize n ∧ ∃ (p : Packet) (h : Head n),
      parse? n b = some p ∧ h.anchor = st.anchor ∧
      V2.replayWith (fun k => H (.tree k)) st (n+5) p.tree = some h.state ∧
      OpeningAt H h p req := by
  obtain ⟨p,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨s,hs,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨size,shape⟩ := after_shape run
  exact ⟨((parse_iff ..).mp hp).1, parse_size _ _ _ hp, p,
    ⟨st.anchor,s,size⟩,hp,rfl,hs,shape⟩

/-- Recover the actual last query, its 32 targets and the opening
requested at the point derived from its checked answer. -/
theorem request_shape (run : requestWith H ctx cm b = some req) :
    n ≤ 252 ∧ b.size = byteSize n ∧ ∃ (p : Packet) (h : Head n),
      parse? n b = some p ∧ h.anchor = (bindTrace n ctx cm).anchor ∧
      V2.replayWith (fun k => H (.tree k)) (bindTrace n ctx cm) (n+5) p.tree = some h.state ∧
      OpeningAt H h p req :=
  reduce_shape (bindTrace n ctx cm) run

theorem request_length (run : requestWith H ctx cm b = some req) :
    req.point.length = n+5 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,len,_,_,_,point,_⟩ := request_shape run
  rw [point, List.length_append, len, powers_length]

end Cryptix.CertiAkita.OuterAir
