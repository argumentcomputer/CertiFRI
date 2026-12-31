import CryptixProofs.CertiAkita.OuterV2Marks

/-!
# Propagating an exact evaluation from the leaf to the rational boundary

On a clean trace, a correct final evaluation forces both interpolants
at a four-way gate, then all transmitted child values. The sum-check
and the mixing step recover the complete parent node. Iterate this
argument through every layer of the verifier-selected tree.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)

private theorem eval_quad (xs : List Ext) (x y : Ext) (f : ℕ → Node) :
    evaluate (x :: y :: xs) f =
    foldQuad x y (evaluate xs (fun i => f (4*i))) (evaluate xs (fun i => f (4*i+1)))
      (evaluate xs (fun i => f (4*i+2))) (evaluate xs (fun i => f (4*i+3))) := by
  simp only [foldQuad, evaluate]
  rw [← evaluate_fold, ← evaluate_fold, ← evaluate_fold]
  apply congrArg (evaluate xs)
  funext i
  rw [show 2*(2*i) = 4*i by omega, show 2*(2*i+1) = 4*i+2 by omega]

private theorem recover_pair {z : Digest64} {x : Ext} {a b c d : Node}
    (clean : ¬ pairMark a b c d z) (hx : OuterRound.draw? z = some x)
    (ok : foldPair x a b = foldPair x c d) : a = c ∧ b = d :=
  ⟨by_contra fun h => clean ⟨x,hx,Or.inl h,ok⟩,
    by_contra fun h => clean ⟨x,hx,Or.inr h,ok⟩⟩

private theorem recover_quad {lo hi : Digest64} {x y : Ext} {a b c d u v w z : Node}
    (clean : ¬quadMark a b c d u v w z lo)
    (clean' : ¬highMark lo (.four a b c d) (.four u v w z) hi)
    (hx : OuterRound.draw? lo = some x) (hy : OuterRound.draw? hi = some y)
    (ok : foldQuad x y a b c d = foldQuad x y u v w z) :
    Children.four a b c d = .four u v w z := by
  simp only [highMark, hx, Option.getD_some] at clean'
  obtain ⟨h₁,h₂⟩ := recover_pair clean' hy ok
  by_contra ne
  apply clean
  refine ⟨x,hx,?_,h₁,h₂⟩
  by_contra! eq
  exact ne (by rw [eq.1.1,eq.1.2,eq.2.1,eq.2.2])

namespace Clean

variable {H : Oracle} {t : Tables}

/-- Both new address bits precede the sum-check point. In particular
the second draw compares the pairs already evaluated at the first one. -/
theorem fold {l : Layer} {link : Digest64} {v : Ext} {c : Children}
    {ln hn : Nonce} {out : State}
    (h : Clean t H (Program.foldSteps l link v c ln hn))
    (run : (Program.foldSteps l link v c ln hn).run H = some out)
    (good : out.node = evaluate out.point (l.rows t)) :
    c = atChildren c.fan l.point (l.rows t) := by
  unfold Program.foldSteps at h run
  obtain ⟨low,rest⟩ := h.first
  rw [OracleComp.run_queryBind] at run
  cases hx : OuterRound.draw? (H (.lo l link v c ln)) with
  | none => rw [hx] at run; contradiction
  | some x =>
    rw [hx] at run rest
    cases c with
    | two a b =>
      change some (State.mk _ _ _) = some out at run
      cases run
      change foldPair x a b = evaluate (x :: l.point) (l.rows t) at good
      rw [evaluate, evaluate_fold] at good
      obtain ⟨ea,eb⟩ := recover_pair low hx good
      rw [ea,eb]
      rfl
    | four a b c d =>
      obtain ⟨high,_⟩ := rest.first
      simp only [OracleComp.run_queryBind, OracleComp.run_pure] at run
      obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq
      change foldQuad x y a b c d = evaluate (x :: y :: l.point) (l.rows t) at good
      rw [eval_quad] at good
      exact recover_quad low high hx hy good

theorem last {l : Layer} {p : Packet l.fan} {lam : Ext} {o : OuterRound.Result} {out : State}
    (h : Clean t H (Program.last l p lam o))
    (run : (Program.last l p lam o).run H = some out)
    (good : out.node = evaluate out.point (l.rows t)) :
    o.value = summand l.fan l.point lam (l.rows t) o.point := by
  unfold Program.last at h run
  split at run
  · next gate =>
    rw [dite_eq_left gate] at h
    have correct := h.fold run good
    rw [p.shape] at correct
    rw [← gate.2, correct]
    rfl
  · contradiction

theorem layer {l : Layer} {link : Digest64} {v : Node} {p : Packet l.fan} {out : State}
    (h : Clean t H (Program.layer l link v p))
    (run : (Program.layer l link v p).run H = some out)
    (good : out.node = evaluate out.point (l.rows t)) :
    v = evaluate l.point (parent l.fan (l.rows t)) := by
  unfold Program.layer at h run
  obtain ⟨mixOK,rest⟩ := h.first
  rw [OracleComp.run_queryBind] at run
  cases he : OuterRound.draw? (H (.mc l link v p.mc)) with
  | none => rw [he] at run; contradiction
  | some lam =>
    rw [he] at run rest
    obtain ⟨o,runChain,hc,hl,runLast⟩ := rest.next run
    have agreement := hc.chain runChain (hl.last runLast good)
    by_contra wrong
    exact mixOK ⟨lam,he,wrong,agreement⟩

theorem packet {anchor : Digest64} {fan : Fan} {n k : ℕ} {s out : State} {b : ByteArray}
    (h : Clean t H (Program.packet anchor fan n k b s))
    (run : (Program.packet anchor fan n k b s).run H = some out)
    (good : out.node = evaluate out.point (below (t anchor) k)) :
    s.node = evaluate s.point (parent fan (below (t anchor) k)) := by
  unfold Program.packet at h run
  split at run
  · next size =>
    rw [dite_eq_left size] at h
    cases hp : parse? fan n b with
    | none => rw [hp] at run; contradiction
    | some p =>
      rw [hp] at h run
      exact h.layer run good
  · contradiction

theorem walk {anchor : Digest64} {s out : State} {b : ByteArray} {bits k : ℕ}
    (empty : s.point = [])
    (h : Clean t H (Program.walk anchor s b bits k))
    (run : (Program.walk anchor s b bits k).run H = some out)
    (good : out.node = evaluate out.point (below (t anchor) k)) :
    s.node = root bits (below (t anchor) k) := by
  induction bits using OuterLogUp.layerWidths.induct generalizing k out with
  | case1 =>
    change some s = some out at run
    cases run
    rw [empty] at good
    exact good
  | case2 =>
    rw [Program.walk] at h run
    have result := h.packet run good
    rw [empty] at result
    exact result
  | case3 d ih =>
    rw [Program.walk] at h run
    obtain ⟨prev,prior,hp,hl,last⟩ := h.next run
    exact ih hp prior (hl.packet last good)

end Clean

/-- An exact opening at the verifier's final point fixes the initial
node and its canonical denominator on every unmarked execution. -/
theorem recover_boundary {t : Tables} {H : Oracle} {ctx : Context} {bits : ℕ}
    {proof : ByteArray} {out : State} (h : Clean t H (program ctx bits proof))
    (run : replayWith H ctx bits proof = some out)
    (good : out.node = evaluate out.point (t ctx.anchor)) :
    ∃ den, proof.extract 0 32 = Ext.encode den ∧
      boundary? ctx.alpha ctx.beta ctx.publicEntries den = some (root bits (t ctx.anchor)) := by
  rw [← program_run] at run
  unfold program at h run
  cases hs : initial? ctx bits proof with
  | none => rw [hs] at run; contradiction
  | some s =>
    rw [hs] at run h
    obtain ⟨_,_,den,node,header,boundary,rfl⟩ := (initial_iff ..).mp hs
    refine ⟨den,header,?_⟩
    exact boundary.trans (congrArg some (h.walk rfl run good))

end Cryptix.CertiAkita.OuterGkr.V2
