import CryptixProofs.CertiAkita.PrefixCuts

/-!
# Recovering the individual algebraic checks on an unmarked trace

Start at the terminal evaluation and work backwards. The fused
comparison enforces its initial sum. The affine draw then separates
the public row, binary residual and mapped claim. The range comparison
and image draw give pointwise checks.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Sumcheck

variable {q : ℕ} [NeZero q] (p : Params q)

/-- All checks refer to the same table, including the scalar evaluation
and both kinds of digit. The row result holds for every field point. -/
structure Algebraic (f : Qrom.Frame q) (π : Proof q) (d : Coins q) (w : ℕ → Fin q) : Prop where
  range : ∀ i < 2^(p.tail+2), mapped (w i) * (mapped (w i)-2) = 0
  binary : ∀ i < 2^(p.tail+2), p.layout.binary i = true → mapped (w i) = 0
  rows : ∀ j < 9, ∀ a, p.row f.point d.root a j w = Params.target f.commitment π.opening f.value a j
  mappedClaim : π.sClaim = mappedTerm d.virt w
  witnessClaim : π.wClaim = mle d.finalPoint.coords w

namespace Parts

variable {p : Params q} {tries : ℕ} (s : Parts p tries)

/-- The data needed from the typed decoder. -/
structure Matches (f : Qrom.Frame q) (π : Proof q) (d : Coins q) : Prop where
  rangeMap : s.ranges.map (rangeView p tries) = π.range.zip d.virt
  fusedMap : s.fused.map (fusedView p tries) = π.fused.zip d.finalPoint.coords
  good : ∀ e ∈ s.ranges ++ s.fused, fitsDraw q 1 e.2.2 = true
  op : openingView p tries s.root = π.opening
  root : rootView p tries s.root = d.root
  images : imagesView p tries s.img = rows p π.images
  alpha : alphaView p tries s.img = d.alpha
  tau0 : tau0View p tries s.img = d.tau0
  tau1 : tau1View p tries s.img = d.tau1
  claim : claimView p tries s.mix = π.sClaim
  zeta : zetaView p tries s.mix = d.zetaBin
  gamma : gammaView p tries s.mix = d.gamma
  len : s.ranges.length = p.tail+2
  mixOk : fitsDraw q 2 s.mix.2.2 = true
  virt : s.rs = d.virt
  finalLen : d.finalPoint.coords.length = p.tail+2
  cm : cmView p tries s.root = f.commitment
  point : pointView p tries s.root = f.point
  value : valueView p tries s.root = f.value
  imageOk : fitsDraw q (p.tail+7) s.img.2.2 = true

variable (f : Qrom.Frame q) (π : Proof q) (d : Coins q)

theorem recover (H : Key p tries → Word) (a : Opening q) (f : Qrom.Frame q)
    (he : Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes)
    (ha : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true) :
    ∃ s : Parts p tries,
      trace H (verify p (plan p tries) (0,0) f.commitment f.point f.value f.bytes) = s.log ∧
      s.Matches f a.proof
        (Params.replay ((plan p tries).oracle H) f.commitment f.point f.value a.proof).1 := by
  obtain ⟨root,img,mix,last,ranges,fused,log,hr,hf,good,op,rt,im,α,t0,t1,c,z,g,
    len,_,ok,rs,fin,cm,r,v,draw⟩ := logged p tries H _ _ _ (0,0) _ a he ha
  exact ⟨⟨root,img,mix,last,ranges,fused⟩,log,
    ⟨hr,hf,good,op,rt,im,α,t0,t1,c,z,g,len,ok,rs,fin,cm,r,v,draw⟩⟩

variable {resolve : Resolver p} (hm : s.Matches f π d) (hc : s.clean resolve)

include hm in
theorem virt_length : d.virt.length = p.tail+2 := by
  rw [← hm.virt, rs, List.length_map, hm.len]

include hm hc

theorem fused_eq (ok : p.verifyFused f.commitment f.point f.value d π = true)
    (carry : π.wClaim = mle d.finalPoint.coords (s.table resolve)) :
    claimedFused f.commitment f.value π d = fusedSum p f.point d (s.table resolve) := by
  by_contra wrong
  have h := fused_meeting p _ _ _ _ _ _ ok wrong carry
  obtain ⟨pre,msg,z,post,cut,hit⟩ := fusedAt_hit _ _ _ _ _ _ h
  obtain ⟨before,e,after,split,hpre,he,_⟩ := cut_map _ (hm.fusedMap.trans cut)
  have good := hm.good e (List.mem_append_right _ (by rw [split]; simp))
  apply s.fused_clean hc hm.len split
  refine ⟨good, ?_⟩
  have hmsg := (fusedView_split p tries e).symm.trans he
  rw [hm.finalLen] at hit
  simp only [publicRow, publicSum, hm.op, hm.cm, hm.value, hm.alpha, hm.tau1,
    hm.point, hm.root, hm.gamma, hm.zeta, hm.claim, hm.virt,
    hpre, (Prod.mk.inj hmsg).1, (Prod.mk.inj hmsg).2]
  exact hit

theorem range_eq (ok : checkRange d.tau0 d.virt π.range 0 π.sClaim = true)
    (carry : π.sClaim = mappedTerm d.virt (s.table resolve)) :
    rangeSum d (fun i => mapped (s.table resolve i)) = 0 := by
  by_contra wrong
  have h := range_meeting _ _ _ ok (Ne.symm wrong) carry
  obtain ⟨pre,msg,z,post,cut,hit⟩ := rangeAt_hit _ _ _ _ h
  obtain ⟨before,e,after,split,hpre,he,_⟩ := cut_map _ (hm.rangeMap.trans cut)
  have good := hm.good e (List.mem_append_left _ (by rw [split]; simp))
  apply s.range_clean hc hm.len split
  refine Or.inl ⟨good,?_⟩
  have hmsg := (rangeView_split p tries e).symm.trans he
  rw [hm.tau0,hpre,(Prod.mk.inj hmsg).1,(Prod.mk.inj hmsg).2]
  exact hit

theorem binary_eq (h : binaryTerm p d.virt (s.table resolve) = 0) :
    ∀ i < 2^(p.tail+2), p.layout.binary i = true → mapped (s.table resolve i) = 0 := by
  intro i hi hb
  by_contra ne
  have nz : live s.ranges.length (binaryTable p (s.table resolve)) :=
    ⟨i, hm.len.symm ▸ hi, by simpa only [binaryTable,hb,↓reduceIte] using ne⟩
  rw [← hm.virt] at h
  obtain ⟨before,e,after,cut,hit⟩ := vanishes_cut (fun e : Entry p tries => digit q e.2 0)
    s.ranges _ nz h
  apply s.range_clean hc hm.len cut
  exact Or.inr ⟨hm.good e (List.mem_append_left _ (by rw [cut]; simp)),hm.len ▸ hit⟩

end Parts
end Cryptix.CertiAkita.OracleReplay.Tagged
