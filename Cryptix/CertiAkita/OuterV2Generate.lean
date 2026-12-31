import Cryptix.CertiAkita.OuterV2ChainProof

/-!
# Replay of an indexed GKR proof directly from generation

Use the successful mixing, chain and folding searches to recover the
exact layer packets. Concatenation preserves the previously verified
prefix. This argument starts at `Prover.generate?` and does not rely
on the additional replay check in the public prover wrapper.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Prover

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

private theorem folds_replay {l : Layer} {tries : Nat} {r : OuterRound.Result}
    {c : Children} {prior bytes : ByteArray} {out : State} (point : l.point = r.point)
    (h : folds? l tries r c prior = some (bytes,out)) :
    ∃ low high : Nonce,
      (c.fan = .two → high = zeroNonce) ∧
      bytes = prior ++ c.encode ++
        (low.val ++ if c.fan = .four then high.val else ByteArray.empty) ∧
      descendWith Key.blake l r.link r.value c low high = some out := by
  unfold folds? at h
  obtain ⟨⟨low,d,x⟩,search,h⟩ := Option.bind_eq_some_iff.mp h
  have search := (cached_eq ..).symm.trans search
  have ⟨dEq, hx⟩ := search_sound search
  subst d
  cases c with
  | two a b =>
    cases h
    refine ⟨low,zeroNonce,fun _ => rfl,?_,?_⟩
    · simp [Children.fan]
    · simp only [descendWith, hx, bind, Option.bind_some, point, pure]
  | four a b u w =>
    obtain ⟨⟨high,d',y⟩,search',finish⟩ := Option.bind_eq_some_iff.mp h
    have search' := (cached_eq ..).symm.trans search'
    have ⟨dEq', hy⟩ := search_sound search'
    subst d'
    cases finish
    refine ⟨low,high,by simp [Children.fan],?_,?_⟩
    · simp [Children.fan, ByteArray.append_assoc]
    · simp only [descendWith, hx, hy, bind, Option.bind_some, point, pure]

private theorem run_packet {l : Layer} {link : Digest64} {v : Node} {p : Packet l.fan}
    {lam : Ext} {chain : OuterRound.Claim} {r : OuterRound.Result} {out : State}
    (seed : chain.anchor = (Key.mc l link v p.mc).blake)
    (sample : OuterRound.draw? chain.anchor = some lam)
    (initial : chain.initial = mix lam v) (bytes : p.chain = chain.proof)
    (run : chain.replayWith (fun k => (Key.sc l lam k).blake) = some r)
    (len : r.point.length = l.n)
    (gate : equality l.point r.point * p.children.gate lam = r.value)
    (hd : descendWith Key.blake (l.atPoint r.point len) r.link r.value p.children p.lo p.hi =
      some out) : l.run Key.blake link v p = some out := by
  have hs : (⟨chain.anchor,mix lam v,p.chain⟩ : OuterRound.Claim) = chain := by
    rw [← initial, bytes]
  simp only [Layer.run, ← seed, sample, bind, Option.bind_some, hs, run]
  rw [Layer.finish, dite_eq_left ⟨len,gate⟩]
  exact hd

private theorem assemble_packet {l : Layer} {link : Digest64} {v : Node} {tries : Nat}
    {mc : Nonce} {digest : Digest64} {lam : Ext} {chain : OuterRound.Claim}
    {r : OuterRound.Result} {table : Array Node} {bytes : ByteArray} {out : State}
    (mixSearch : search? tries (Key.mc l link v) = some (mc,digest,lam))
    (chainOk : chain? l tries digest lam v table = some (chain,r))
    (len : r.point.length = l.n)
    (gate : equality l.point r.point * (atChildren l.fan r.point (lookup table)).gate lam = r.value)
    (folds : folds? (l.atPoint r.point len) tries r (atChildren l.fan r.point (lookup table))
      (mc.val ++ chain.proof) = some (bytes,out)) :
    (∃ p : Packet l.fan, parse? l.fan l.n bytes = some p ∧ l.run Key.blake link v p = some out) ∧
    (∃ (m : Layer) (d : Digest64) (e : Ext) (low high : Nonce), descendWith Key.blake m d e
      (atChildren l.fan m.point (lookup table)) low high = some out) := by
  obtain ⟨dEq, draw⟩ := search_sound mixSearch
  obtain ⟨anchor, initial, size, run⟩ := chain_replay chainOk
  obtain ⟨low, high, implicitHigh, serial, descend⟩ := folds_replay rfl folds
  let c := atChildren l.fan r.point (lookup table)
  have shape : c.fan = l.fan := atChildren_fan ..
  let p : Packet l.fan := ⟨chain.proof,c,mc,low,high,shape⟩
  have serial' : bytes = p.encode := by
    rw [serial, ByteArray.append_assoc (a := mc.val) (b := chain.proof)]
    unfold Packet.encode
    rw [atChildren_fan]
  have parsed : parse? l.fan l.n bytes = some p := by
    rw [serial']
    exact parse_encode p l.n size (fun h => implicitHigh (shape.trans h))
  exact ⟨⟨p,parsed,run_packet (anchor.trans dEq) (anchor.symm ▸ draw) initial rfl run
      len gate descend⟩,
    ⟨l.atPoint r.point len, r.link, r.value, low, high, descend⟩⟩

/-- Successful generation fixes the layer size and all replayed
challenges. It also identifies the source table of the folded node. -/
theorem layer_sound {anchor : Digest64} {fan : Fan} {n remain tries : Nat}
    {s out : State} {table : Array Node} {bytes : ByteArray}
    (h : layer? anchor fan n remain tries s table = some (bytes,out)) :
    layerWith Key.blake anchor fan n remain s bytes = some out ∧
    bytes.size = layerSize fan n ∧
    ∃ (l : Layer) (link : Digest64) (v : Ext) (low high : Nonce), descendWith Key.blake l link v
      (atChildren fan l.point (lookup table)) low high = some out := by
  unfold layer? layerBy at h
  split at h
  · next shape =>
    let l : Layer := ⟨fan,n,remain,anchor,s.point,shape.1,shape.2.1,shape.2.2.1⟩
    obtain ⟨⟨mc,digest,lam⟩,mixSearch,h⟩ := Option.bind_eq_some_iff.mp h
    have mixSearch := (cached_eq ..).symm.trans mixSearch
    obtain ⟨⟨chain,r⟩,chainOk,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · next len =>
      rw [fastChildren_eq] at h
      split at h
      · cases h
      · next he =>
        have gate : equality s.point r.point * (atChildren fan r.point (lookup table)).gate lam =
            r.value := by simpa using he
        obtain ⟨⟨p,parsed,run⟩,descend⟩ := assemble_packet (l := l) (link := s.link) (v := s.node)
          (table := table) mixSearch chainOk len gate h
        refine ⟨?_, ((parse_iff ..).mp parsed).1, descend⟩
        rw [layerWith, dite_eq_left ⟨shape.1,shape.2.1,shape.2.2.1⟩]
        exact Option.bind_eq_some_iff.mpr ⟨p,parsed,run⟩
    · cases h
  · cases h

private theorem extract_append {xs : ByteArray} (ys : ByteArray) (i : Nat)
    {j : Nat} (le : j ≤ xs.size) :
    (xs ++ ys).extract i j = xs.extract i j := by
  rw [ByteArray.extract_append, ByteArray.extract_eq_empty_iff.mpr
    (show min (j-xs.size) ys.size ≤ i-xs.size by omega), ByteArray.append_empty]

private theorem walk_append (H : Oracle) (anchor : Digest64) (s : State) (xs ys : ByteArray)
    (bits remain : Nat) (bound : byteSize bits ≤ xs.size) :
    walkWith H anchor s (xs ++ ys) bits remain = walkWith H anchor s xs bits remain := by
  induction bits using byteSize.induct generalizing remain with
  | case1 => rfl
  | case2 => rw [walkWith, walkWith, extract_append _ _ bound]
  | case3 d ih =>
    have prior : byteSize d ≤ xs.size := Nat.le_trans (Nat.le_add_right _ _) bound
    rw [walkWith, walkWith, ih _ prior, extract_append _ _ bound]

/-- Prefix induction uses the same remaining-layer index as the
prover. Every successful layer is consumed at its exact byte offset. -/
theorem emit_sound {anchor : Digest64} {s : State} {levels : Array (Array Node)}
    {tries bits remain : Nat} {bytes : ByteArray} {out : State}
    (h : emit? anchor s levels tries bits remain = some (bytes,out)) :
    bytes.size = byteSize bits ∧ bytes.extract 0 32 = s.node.den.encode ∧
      walkWith Key.blake anchor s bytes bits remain = some out := by
  induction bits using byteSize.induct generalizing bytes out remain with
  | case1 =>
    rw [emit?, emitBy, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Ext.encode_size _, by rw [← Ext.encode_size s.node.den, ByteArray.extract_zero_size], rfl⟩
  | case2 =>
    rw [emit?, emitBy] at h
    obtain ⟨table,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨packet,next⟩,hp,he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have ⟨pass,size,_⟩ := layer_sound hp
    have sz : byteSize 1 = s.node.den.encode.size + packet.size := by
      rw [byteSize, Ext.encode_size, size]
    refine ⟨by rw [ByteArray.size_append, sz],
      ByteArray.extract_append_eq_left (Ext.encode_size _).symm, ?_⟩
    rw [walkWith, ByteArray.extract_append_eq_right (Ext.encode_size _).symm sz]
    exact pass
  | case3 d ih =>
    rw [emit?, emitBy] at h
    obtain ⟨⟨prior,prev⟩,hprev,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨table,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨packet,next⟩,hp,he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have ⟨pass,size,_⟩ := layer_sound hp
    have ⟨len,start,run⟩ := ih hprev
    have sz : byteSize (d+2) = prior.size + packet.size := by
      rw [byteSize, len, size]
    have low : 32 ≤ prior.size := by
      have hh := congrArg ByteArray.size start
      rw [ByteArray.size_extract, Ext.encode_size] at hh
      omega
    refine ⟨by rw [ByteArray.size_append, sz], by rw [extract_append _ _ low, start], ?_⟩
    rw [walkWith, walk_append Key.blake anchor s prior packet d (remain+1) (Nat.le_of_eq len.symm),
      run, ByteArray.extract_append_eq_right len.symm sz]
    exact pass

variable {ctx : Context} {bits tries : Nat} {groups : Array (List Entry)}
  {proof : ByteArray} {out : State}

theorem generate_spec (h : generate? ctx bits tries groups = some (proof,out)) :
    bits ≤ 257 ∧ ∃ tree s, OuterLogUp.prove? ctx.alpha ctx.beta bits groups = some tree ∧
      OuterGkr.start? ctx bits tree.root.den = some s ∧ s.node = tree.root ∧
      emit? ctx.anchor s tree.children tries bits 0 = some (proof,out) := by
  unfold generate? generateBy at h
  split at h
  · cases h
  next bound =>
    have small : bits ≤ 257 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at bound
      exact Nat.le_of_not_lt bound.1
    obtain ⟨tree,built,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,start,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · next eq => exact ⟨small,tree,s,built,start,by simpa using eq,h⟩

/-- The raw generator replays to the same state before the wrapper
performs any self-check. No success assumption on the nonce search is
needed beyond the generator having returned the specified output. -/
theorem generate_replay (h : generate? ctx bits tries groups = some (proof,out)) :
    V2.replay? ctx bits proof = some out := by
  obtain ⟨depth,tree,s,_,start,root,hemit⟩ := generate_spec h
  obtain ⟨size,header,run⟩ := emit_sound hemit
  rw [root] at header
  have read := (Ext.read_iff proof 0 tree.root.den).mpr header
  have init : initial? ctx bits proof = some s := by
    simp only [initial?, show ¬bits > 257 by omega, size, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, read, bind, Option.bind_some, start]
  exact Option.bind_eq_some_iff.mpr ⟨s,init,run⟩

end Cryptix.CertiAkita.OuterGkr.V2.Prover
