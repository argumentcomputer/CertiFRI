import Cryptix.CertiAkita.AirGenerateReplay
import Cryptix.CertiAkita.AirWire

/-!
# Replaying a generated outer AIR packet

The raw generator uses the checked indexed GKR subprover. Its own
nonce, chain and target streams are verified here directly from
generation, before the optional outer replay and evaluation checks.
-/

namespace Cryptix.CertiAkita.OuterAir.Prover

open Fp128 OuterGkr OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

variable {n tries : Nat} {ctx : Context} {t : Trace} {h : Head n}
  {p : Packet} {req : Request}

private theorem chain_replay {c : Cursor} {len : c.past.length = n}
    {link : Digest64} {lam : Ext} {out : OuterRound.Result}
    (small : n ≤ 252)
    (draw : drawWith Key.blake h p c = some (link,lam))
    (rounds : rounds? h tries c.past len link lam (message ctx h c.past lam t) n
      ⟨link,[],mix lam h.state.node⟩ = some (p.rounds,out))
    (done : batchWith Key.blake ctx h p c.past lam out = some req) :
    p.rounds.size = n*OuterRound.Stage.air.size ∧
      chainWith Key.blake ctx h p c = some req := by
  obtain ⟨size,walk⟩ := rounds_replay rounds
  have run : (claim h p link lam).replayWith
      (fun k => (Key.sc h c.past len lam k).blake) = some out := by
    rw [OuterRound.Claim.replayWith, ite_eq_left ⟨by omega,size⟩]
    exact walk (claim h p link lam) .empty rfl (ByteArray.empty_append.symm) rfl
  refine ⟨size,?_⟩
  rw [chainWith, dite_eq_left len]
  simp only [bind, draw, Option.bind_some, run, done]

private theorem batch_replay {ys : List Ext} {lam : Ext} {out : OuterRound.Result}
    {d : Digest64} {r : Ext}
    (size : out.point.length = n)
    (eq : out.value = combine ctx h ys lam out.point p.val)
    (found : search? tries (.batch h out.link out.point size p.targets p.width) =
      some (p.nonce,d,r))
    (done : finish p out d = some req) :
    batchWith Key.blake ctx h p ys lam out = some req ∧
      req.point = out.point ++ powers 5 r ∧ req.value = eval (powers 5 r) p.val := by
  have ⟨digest,draw⟩ := search_sound found
  refine ⟨?_,?_⟩
  · rw [batchWith, dite_eq_left ⟨size,eq⟩, ← digest]
    exact done
  · rw [finish, draw] at done
    cases done
    exact ⟨rfl,rfl⟩

private theorem make_replay {tree : ByteArray} (small : n ≤ 252)
    (gen : make? ctx h tries t tree = some (p,req)) :
    p.tree = tree ∧ p.nonces.size = 4*(n+1) ∧ p.rounds.size = n*OuterRound.Stage.air.size ∧
    (∃ c, weightsWith Key.blake h p n ⟨h.state.link,[]⟩ = some c ∧
      chainWith Key.blake ctx h p c = some req) ∧
    ∃ z r, z.length = n ∧ p.targets = (List.range 32).map (row z t) ∧
      req.point = z ++ powers 5 r ∧ req.value = eval (powers 5 r) p.val := by
  unfold make? at gen
  obtain ⟨⟨ns,c,link,lam⟩,draws,gen⟩ := Option.bind_eq_some_iff.mp gen
  dsimp only at gen
  split at gen
  · next len =>
    obtain ⟨⟨proof,out⟩,rounds,gen⟩ := Option.bind_eq_some_iff.mp gen
    dsimp only at gen
    split at gen
    · next size =>
      obtain ⟨⟨nonce,d,r⟩,found,gen⟩ := Option.bind_eq_some_iff.mp gen
      dsimp only at gen
      split at gen
      · next eq =>
        obtain ⟨final,done,endp⟩ := Option.bind_eq_some_iff.mp gen
        cases endp
        let packet : Packet := ⟨tree,ns,proof,(List.range 32).map (row out.point t),
          by simp, nonce⟩
        have found := (cached_eq ..).symm.trans found
        have ⟨batch,point,value⟩ := batch_replay (p := packet) (ctx := ctx) (h := h)
          (ys := c.past) (lam := lam) (out := out) (r := r) size eq found done
        obtain ⟨sz,steps⟩ := draws_replay draws
        obtain ⟨weight,draw⟩ := steps packet .empty (ByteArray.empty_append.symm) rfl
        have ⟨width,chain⟩ := chain_replay (t := t) (len := len) small draw rounds batch
        exact ⟨rfl,sz,width,⟨c,weight,chain⟩,out.point,r,size,rfl,point,value⟩
      · cases gen
    · cases gen
  · cases gen

private theorem tree_replay {st : Context} {bits : Nat} {groups : Array (List Entry)}
    {tree : ByteArray} {s : State}
    (gen : V2.Cache.prove? st bits tries groups = some (tree,s)) :
    tree.size = V2.byteSize bits ∧ V2.replay? st bits tree = some s := by
  unfold V2.Cache.prove? V2.checked? at gen
  obtain ⟨⟨b, result⟩,_,gen⟩ := Option.bind_eq_some_iff.mp gen
  dsimp only at gen
  split at gen
  · next checks =>
    cases gen
    obtain ⟨root,init,_⟩ := Option.bind_eq_some_iff.mp checks.1
    exact ⟨((V2.initial_iff ..).mp init).2.1,checks.1⟩
  · cases gen

variable {cm : Commitment} {proof : ByteArray}

/-- The emitted frame parses canonically and replays the exact request.
The targets are all 32 evaluations of the provided trace at one row
point, and the sampled column challenge supplies the remaining bits. -/
theorem generate_trace (gen : generate? n tries ctx cm t = some (proof,req)) :
    request? n ctx cm proof = some req ∧
    ∃ p z r, parse? n proof = some p ∧ z.length = n ∧
      p.targets = (List.range 32).map (row z t) ∧
      req.point = z ++ powers 5 r ∧ req.value = eval (powers 5 r) p.val := by
  unfold generate? at gen
  split at gen
  · cases gen
  next bound =>
    have small : n ≤ 252 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at bound
      exact Nat.le_of_not_lt bound.1
    obtain ⟨⟨tree,s⟩,gkr,gen⟩ := Option.bind_eq_some_iff.mp gen
    dsimp only at gen
    split at gen
    · next size =>
      obtain ⟨⟨a,final⟩,made,endp⟩ := Option.bind_eq_some_iff.mp gen
      cases endp
      obtain ⟨treeLen,treeOK⟩ := tree_replay gkr
      obtain ⟨treeEq,nonceLen,roundLen,⟨cursor,weight,chain⟩,z,r,hz,vals,hp,hv⟩ :=
        make_replay small made
      have parse := parse_encode n a small ((congrArg ByteArray.size treeEq).trans treeLen)
        nonceLen roundLen
      refine ⟨?_,a,z,r,parse,hz,vals,hp,hv⟩
      have replay : V2.replayWith (fun k => Key.blake (n := n) (.tree k))
          (bindTrace n ctx cm) (n+5) a.tree = some s := by
        rw [treeEq]
        exact treeOK
      unfold request? requestWith
      refine Option.bind_eq_some_iff.mpr ⟨a,parse, Option.bind_eq_some_iff.mpr ⟨s,replay,?_⟩⟩
      rw [afterTree, dite_eq_left size]
      exact Option.bind_eq_some_iff.mpr ⟨cursor,weight,chain⟩
    · cases gen

theorem generate_replay (gen : generate? n tries ctx cm t = some (proof,req)) :
    request? n ctx cm proof = some req :=
  (generate_trace gen).1

theorem generate_length (gen : generate? n tries ctx cm t = some (proof,req)) :
    req.point.length = n + 5 := by
  obtain ⟨_,_,_,_,_,hz,_,hp,_⟩ := generate_trace gen
  rw [hp, List.length_append, hz, powers_length]

end Cryptix.CertiAkita.OuterAir.Prover
