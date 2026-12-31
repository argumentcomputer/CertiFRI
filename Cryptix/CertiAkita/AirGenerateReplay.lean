import Cryptix.CertiAkita.AirProver

/-!
# Replay of the AIR prover's nonce and sum-check streams

Track the number of bytes emitted before a recursive call. At each
step the verifier reconstructs the same request at the scheduled
offset, with the same previous link, coordinates and incoming claim.
-/

namespace Cryptix.CertiAkita.OuterAir.Prover

open Fp128 OuterGkr OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

variable {n : Nat}

theorem search_sound {tries : Nat} {key : V2.Nonce → Key n} {nonce : V2.Nonce}
    {digest : Digest64} {r : Ext} (h : search? tries key = some (nonce,digest,r)) :
    digest = (key nonce).blake ∧ OuterRound.draw? digest = some r := by
  exact WorkSearch.search_sound (hash := fun x => (key x).blake) h

private theorem slice (pre part rest : ByteArray) {i j : Nat}
    (start : i = pre.size) (stop : j = pre.size + part.size) :
    (pre ++ (part ++ rest)).extract i j = part := by
  rw [← ByteArray.append_assoc, ByteArray.extract_append,
    ByteArray.extract_append_eq_right start stop, ByteArray.size_append, stop, Nat.sub_self,
    ByteArray.extract_eq_empty_iff.mpr (by omega), ByteArray.append_empty]

private theorem draw_replay {h : Head n} {tries : Nat} {c : Cursor}
    {nonce : V2.Nonce} {digest : Digest64} {r : Ext} {short : c.past.length ≤ n}
    (found : search? tries (Key.draw h c.link c.past short) = some (nonce,digest,r))
    (p : Packet) (pre rest : ByteArray) (full : p.nonces = pre ++ (nonce.val ++ rest))
    (start : pre.size = 4*c.past.length) :
    drawWith Key.blake h p c = some (digest,r) := by
  have hn : V2.nonce? p.nonces (4*c.past.length) = some nonce := by
    rw [V2.nonce_iff, full]
    exact slice pre nonce.val rest start.symm (by rw [start,nonce.property])
  have ⟨hd,hr⟩ := search_sound found
  rw [drawWith, dite_eq_left short]
  simp only [hn, bind, Option.bind_some, ← hd, hr, pure]

/-- The final four bytes supply the mixing challenge after the last
row challenge. Earlier challenges are read in their original order. -/
theorem draws_replay {h : Head n} {tries k : Nat} {c last : Cursor}
    {bs : ByteArray} {link : Digest64} {lam : Ext}
    (run : draws? h tries k c = some (bs,last,link,lam)) :
    bs.size = 4*(k+1) ∧
      ∀ (p : Packet) (pre : ByteArray), p.nonces = pre ++ bs →
        pre.size = 4*c.past.length →
        weightsWith Key.blake h p k c = some last ∧
        drawWith Key.blake h p last = some (link,lam) := by
  induction k generalizing c bs with
  | zero =>
    rw [draws?] at run
    simp only [weight_eq] at run
    split at run
    · obtain ⟨⟨nonce,d,r⟩,found,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      refine ⟨nonce.property, fun p pre full start => ⟨rfl, ?_⟩⟩
      exact draw_replay found p pre .empty (by rw [ByteArray.append_empty]; exact full) start
    · cases run
  | succ k ih =>
    rw [draws?] at run
    simp only [weight_eq] at run
    split at run
    · obtain ⟨⟨nonce,d,r⟩,found,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨tail,final⟩,step,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨size,replay⟩ := ih step
      refine ⟨by rw [ByteArray.size_append, nonce.property, size]; omega, ?_⟩
      intro p pre full start
      have aligned : (pre ++ nonce.val).size = 4*(c.past ++ [r]).length := by
        rw [ByteArray.size_append, start, nonce.property, List.length_append, List.length_singleton]
        omega
      have rest := replay p (pre ++ nonce.val) (by rw [ByteArray.append_assoc]; exact full) aligned
      refine ⟨?_,rest.2⟩
      rw [weightsWith, draw_replay found p pre tail full start]
      exact rest.1
    · cases run

private theorem round_step {h : Head n} {ys : List Ext} {len : ys.length = n}
    {anchor : Digest64} {lam : Ext} {prev : OuterRound.Result} {m : OuterRound.Message}
    {nonce : V2.Nonce} {digest : Digest64} {r : Ext}
    {size : (m.encode nonce.val).size = OuterRound.Stage.air.size}
    {bound : prev.point.length ≤ n}
    (hd : digest = (Key.sc h ys len lam
      ⟨anchor,prev.link,prev.value,m.encode nonce.val,prev.point,size,bound⟩).blake)
    (hr : OuterRound.draw? digest = some r)
    (c : OuterRound.Claim) (j : Nat) (start : c.anchor = anchor)
    (atFrame : c.frame .air prev.point.length = m.encode nonce.val) :
    c.walk (fun k => (Key.sc h ys len lam k).blake) (j+1) prev.link prev.point prev.value =
      c.walk (fun k => (Key.sc h ys len lam k).blake) j digest (prev.point ++ [r])
        (m.next prev.value r) := by
  have width : m.higher.length + 1 = OuterRound.Stage.air.degree := by
    rw [OuterRound.Message.encode, ByteArray.size_append, nonce.property, Ext.encodeList_size,
      List.length_cons, OuterRound.Stage.size] at size
    omega
  have parse := (OuterRound.Stage.parse_iff .air (m.encode nonce.val) m).mpr
    ⟨width,nonce.val,nonce.property,rfl⟩
  rw [OuterRound.Claim.walk]
  dsimp only
  rw [dite_eq_left ⟨(congrArg ByteArray.size atFrame).trans size,bound⟩]
  simp only [atFrame, start, ← hd, OuterRound.Key.request, OuterRound.Request.reply?,
    parse, hr, bind, pure, Option.bind_some]

theorem rounds_replay {h : Head n} {tries : Nat} {ys : List Ext} {len : ys.length = n}
    {anchor : Digest64} {lam : Ext} {msg : List Ext → Ext → OuterRound.Message}
    {j : Nat} {prev out : OuterRound.Result} {bs : ByteArray}
    (run : rounds? h tries ys len anchor lam msg j prev = some (bs,out)) :
    bs.size = j * OuterRound.Stage.air.size ∧
      ∀ (c : OuterRound.Claim) (pre : ByteArray), c.anchor = anchor →
        c.proof = pre ++ bs → pre.size = prev.point.length * OuterRound.Stage.air.size →
        c.walk (fun k => (Key.sc h ys len lam k).blake)
          j prev.link prev.point prev.value = some out := by
  induction j generalizing prev bs with
  | zero =>
    rw [rounds?] at run
    cases run
    exact ⟨rfl,fun _ _ _ _ _ => rfl⟩
  | succ j ih =>
    rw [rounds?] at run
    dsimp only at run
    split at run
    · next ok =>
      obtain ⟨⟨nonce,digest,r⟩,found,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨tail,last⟩,step,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      let m := msg prev.point prev.value
      let packet := m.encode nonce.val
      have size : packet.size = OuterRound.Stage.air.size := by
        rw [show packet = Ext.encodeList (m.constant :: m.higher) ++ nonce.val from rfl,
          ByteArray.size_append,nonce.property]
        exact ok.1
      have found := (cached_eq ..).symm.trans found
      obtain ⟨hd,hr⟩ := search_sound found
      obtain ⟨sz,rest⟩ := ih step
      change (packet ++ tail).size = _ ∧ _
      refine ⟨by rw [ByteArray.size_append, size, sz, Nat.succ_mul, Nat.add_comm], ?_⟩
      intro c pre start full aligned
      have frame : c.frame .air prev.point.length = packet := by
        rw [OuterRound.Claim.frame, full]
        exact slice pre packet tail aligned.symm (by rw [aligned,size,Nat.succ_mul])
      rw [round_step (h := h) (ys := ys) (len := len) (lam := lam) (prev := prev)
        (m := m) (nonce := nonce) (size := size) (bound := ok.2) hd hr c j start frame]
      refine rest c (pre ++ packet) start ?_ ?_
      · rw [ByteArray.append_assoc]; exact full
      · change (pre ++ packet).size = (prev.point ++ [r]).length * OuterRound.Stage.air.size
        rw [ByteArray.size_append, aligned, size, List.length_append,
          List.length_singleton, Nat.succ_mul]
    · cases run

end Cryptix.CertiAkita.OuterAir.Prover
