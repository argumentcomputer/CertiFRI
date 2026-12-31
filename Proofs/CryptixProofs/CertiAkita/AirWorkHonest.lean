import Cryptix.CertiAkita.AirPublic
import Cryptix.CertiAkita.AirWorkProver
import Cryptix.CertiAkita.AirGenerateReplay
import CryptixProofs.CertiAkita.AirMle

/-!
# Honest generation for the mixed-work AIR profile

The generator's two selective searches are cached. The prover uses the
original sum-check and GKR algorithms. Here the emitted bytes determine
the request and scalar before applying the driver's extra self-check.
-/

namespace Cryptix.CertiAkita.OuterAir.Work

open Fp128 OuterGkr OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

variable {n tries : ℕ} {ctx : Context} {cm : Commitment} {t : Trace}
  {p : Packet} {req : Request} {h : Head n}

private theorem draw_replay {c : Cursor} {nonce : V2.Nonce} {digest : Digest64}
    {r : Ext} (short : c.past.length ≤ n)
    (found : weight? h tries c = some (nonce,digest,r)) (p : Packet) (pre rest : ByteArray)
    (full : p.nonces = pre ++ (nonce.val ++ rest)) (start : pre.size = 4*c.past.length) :
    drawWith challenge h p c = some (digest,r) := by
  have hn : V2.nonce? p.nonces (4*c.past.length) = some nonce := by
    rw [V2.nonce_iff, full, ← ByteArray.append_assoc, ByteArray.extract_append,
      ByteArray.extract_append_eq_right start.symm (by rw [start,nonce.property]),
      ByteArray.size_append, start, nonce.property, Nat.sub_self,
      ByteArray.extract_eq_empty_iff.mpr (by omega), ByteArray.append_empty]
  rw [weight_eq _ _ _ short] at found
  have ⟨hd,hr⟩ := WorkSearch.search_sound found
  rw [drawWith, dite_eq_left short]
  simp only [hn, bind, Option.bind_some, ← hd, hr, pure]

/-- Precisely k ordinary row draws remain before the strict mix nonce. -/
private theorem draws_replay {k : ℕ} {c last : Cursor} {bs : ByteArray}
    {link : Digest64} {lam : Ext} (remaining : c.past.length + k = n)
    (run : draws? h tries k c = some (bs,last,link,lam)) :
    bs.size = 4*(k+1) ∧
      ∀ (p : Packet) (pre : ByteArray), p.nonces = pre ++ bs →
        pre.size = 4*c.past.length →
        weightsWith challenge h p k c = some last ∧
        drawWith challenge h p last = some (link,lam) := by
  induction k generalizing c bs with
  | zero =>
    rw [draws?] at run
    obtain ⟨⟨nonce,d,r⟩,found,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    refine ⟨nonce.property, fun p pre full start => ⟨rfl, ?_⟩⟩
    exact draw_replay (by omega) found p pre .empty (by rw [ByteArray.append_empty]; exact full) start
  | succ k ih =>
    rw [draws?] at run
    obtain ⟨⟨nonce,d,r⟩,found,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨tail,final⟩,step,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    have length : (c.past ++ [r]).length = c.past.length + 1 := by simp
    obtain ⟨size,replay⟩ := ih (c := ⟨d,c.past ++ [r]⟩) (by dsimp; omega) step
    refine ⟨by rw [ByteArray.size_append, nonce.property, size]; omega, ?_⟩
    intro p pre full start
    have aligned : (pre ++ nonce.val).size = 4*(c.past ++ [r]).length := by
      rw [ByteArray.size_append, start, nonce.property, length]; omega
    have rest := replay p (pre ++ nonce.val) (by rw [ByteArray.append_assoc]; exact full) aligned
    refine ⟨?_,rest.2⟩
    rw [weightsWith, draw_replay (by omega) found p pre tail full start]
    exact rest.1

private theorem chain_replay {c : Cursor} {len : c.past.length = n}
    {link : Digest64} {lam : Ext} {out : OuterRound.Result}
    (small : n ≤ 252)
    (draw : drawWith challenge h p c = some (link,lam))
    (rounds : Prover.rounds? h tries c.past len link lam (Prover.message ctx h c.past lam t) n
      ⟨link,[],mix lam h.state.node⟩ = some (p.rounds,out))
    (done : batchWith challenge ctx h p c.past lam out = some req) :
    p.rounds.size = n*OuterRound.Stage.air.size ∧
      chainWith challenge ctx h p c = some req := by
  obtain ⟨size,walk⟩ := Prover.rounds_replay rounds
  have run : (claim h p link lam).replayWith
      (fun k => challenge (.sc h c.past len lam k)) = some out := by
    rw [OuterRound.Claim.replayWith, ite_eq_left ⟨by omega,size⟩]
    exact walk (claim h p link lam) .empty rfl (ByteArray.empty_append.symm) rfl
  refine ⟨size,?_⟩
  rw [chainWith, dite_eq_left len]
  simp only [bind, draw, Option.bind_some, run, done]

private theorem batch_replay {ys : List Ext} {lam : Ext} {out : OuterRound.Result}
    {d : Digest64} {r : Ext}
    (size : out.point.length = n)
    (eq : out.value = combine ctx h ys lam out.point p.val)
    (found : batch? h tries out p.targets = some (p.nonce,d,r))
    (done : finish p out d = some req) :
    batchWith challenge ctx h p ys lam out = some req ∧
      req.point = out.point ++ powers 5 r ∧ req.value = eval (powers 5 r) p.val := by
  rw [batch_eq _ _ _ size _ p.width] at found
  have ⟨digest,draw⟩ := WorkSearch.search_sound found
  refine ⟨?_,?_⟩
  · rw [batchWith, dite_eq_left ⟨size,eq⟩, ← digest]
    exact done
  · rw [finish, draw] at done
    cases done
    exact ⟨rfl,rfl⟩

private theorem make_replay {tree : ByteArray} (small : n ≤ 252)
    (gen : make? ctx h tries t tree = some (p,req)) :
    p.tree = tree ∧ p.nonces.size = 4*(n+1) ∧ p.rounds.size = n*OuterRound.Stage.air.size ∧
    (∃ c, weightsWith challenge h p n ⟨h.state.link,[]⟩ = some c ∧
      chainWith challenge ctx h p c = some req) ∧
    ∃ z r, z.length = n ∧ p.targets = (List.range 32).map (row z t) ∧
      req.point = z ++ powers 5 r ∧ req.value = eval (powers 5 r) p.val := by
  unfold make? at gen
  obtain ⟨⟨ns,c,link,lam⟩,draws,gen⟩ := Option.bind_eq_some_iff.mp gen
  dsimp only at gen
  split at gen
  · next len =>
    obtain ⟨⟨proof,out⟩,rounds,gen⟩ := Option.bind_eq_some_iff.mp gen
    obtain ⟨⟨nonce,d,r⟩,found,gen⟩ := Option.bind_eq_some_iff.mp gen
    dsimp only at gen
    split at gen
    · next ok =>
      obtain ⟨final,done,endp⟩ := Option.bind_eq_some_iff.mp gen
      cases endp
      let packet : Packet := ⟨tree,ns,proof,(List.range 32).map (row out.point t),
        by simp, nonce⟩
      have ⟨batch,point,value⟩ := batch_replay (p := packet) (ctx := ctx) (h := h)
        (ys := c.past) (lam := lam) (out := out) (r := r) ok.1 ok.2 found done
      obtain ⟨sz,steps⟩ := draws_replay (c := ⟨h.state.link,[]⟩) (k := n) (n := n) (by simp) draws
      obtain ⟨weight,draw⟩ := steps packet .empty (ByteArray.empty_append.symm) rfl
      have ⟨width,chain⟩ := chain_replay (t := t) (len := len) small draw rounds batch
      exact ⟨rfl,sz,width,⟨c,weight,chain⟩,out.point,r,ok.1,rfl,point,value⟩
    · cases gen
  · cases gen

private theorem tree_replay {st : Context} {bits : ℕ} {groups : Array (List Entry)}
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

variable {proof : ByteArray}

/-- Correctness of the raw generator, including the packed value. -/
theorem generate_checked (gen : generate? n tries ctx cm t = some (proof,req)) :
    request? n ctx cm proof = some req ∧ proof.size = byteSize n ∧
    req.point.length = n+5 ∧ req.value = eval req.point (packed n t) := by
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
      have treeSize := (congrArg ByteArray.size treeEq).trans treeLen
      have parse := parse_encode n a small treeSize nonceLen roundLen
      refine ⟨?_, a.encode_size n treeSize nonceLen roundLen, ?_, ?_⟩
      · have replay : V2.replayWith (fun k => challenge (n := n) (.tree k))
            (bindTrace n ctx cm) (n+5) a.tree = some s := by
          rw [treeEq]
          exact treeOK
        unfold request? requestWith
        refine Option.bind_eq_some_iff.mpr ⟨a,parse, Option.bind_eq_some_iff.mpr ⟨s,replay,?_⟩⟩
        rw [afterTree, dite_eq_left size]
        exact Option.bind_eq_some_iff.mpr ⟨cursor,weight,chain⟩
      · rw [hp, List.length_append, hz, powers_length]
      · have eq := packed_eval z (powers 5 r) t
        rw [hz] at eq
        rw [hv, hp, eq]
        apply eval_congr
        intro j hj
        rw [powers_length] at hj
        simp [Packet.val, target_eq, vals, List.getElem?_range (show j < 32 from hj)]
    · cases gen

theorem generate_verify (gen : generate? n tries ctx cm t = some (proof,req))
    (opening : ByteArray) (check : Check) :
    verify n ctx cm proof opening check = check cm req opening := by
  change (request? n ctx cm proof).any (fun x => check cm x opening) = _
  rw [(generate_checked gen).1]
  rfl

theorem self_check_eq (n tries : ℕ) (ctx : Context) (cm : Commitment) (t : Trace) :
    prove? n tries ctx cm t = generate? n tries ctx cm t := by
  unfold prove?
  cases gen : generate? n tries ctx cm t with
  | none => rfl
  | some p =>
    obtain ⟨b,r⟩ := p
    obtain ⟨run,_,_,val⟩ := generate_checked gen
    simp only [bind, Option.bind_some, run, val, and_self, ↓reduceIte, pure]

/-- Closing the callback with the public disclosure requires exactly the
width, padding and commitment conditions on the source grid. -/
theorem public_verify (s : Disclosure.Setup) (g : Grid) (small : Disclosure.Small g)
    (pad : padded g = true)
    (gen : generate? 9 tries ctx (commit s g) (asTrace g) = some (proof,req)) :
    Disclosure.verifyWith challenge s ctx (commit s g) (proof ++ Disclosure.encode g) = true := by
  obtain ⟨run,size,len,value⟩ := generate_checked gen
  have frame : (proof ++ Disclosure.encode g).size = Disclosure.frameSize := by
    rw [ByteArray.size_append,size,Disclosure.encode_size]
  rw [Disclosure.verifyWith, ite_eq_right (by simp [frame]), verify_iff,
    Disclosure.prefixBytes, Disclosure.openingBytes, ByteArray.extract_append_eq_left size.symm,
    ByteArray.extract_append_eq_right size.symm ByteArray.size_append]
  exact ⟨req,run,(Disclosure.check_iff ..).mpr ⟨len,g,Disclosure.decode_encode g small,pad,rfl,value⟩⟩

end Cryptix.CertiAkita.OuterAir.Work
