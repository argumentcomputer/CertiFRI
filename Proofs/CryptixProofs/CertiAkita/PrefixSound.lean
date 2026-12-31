import CryptixProofs.CertiAkita.PrefixChecks

/-!
# From one terminal opening to all scalar rows and digit predicates

The argument runs on the recorded prefix. No prediction of the next
sum-check message or assumption about the mapped claim is required.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Sumcheck

variable {q : ℕ} [NeZero q] {p : Params q} {tries : ℕ}

private theorem separated (a b c d e g z : Fin q)
    (eq : a + g * c = b + g * d + z * e)
    (clean : ¬ ((a-b ≠ 0 ∨ c-d ≠ 0 ∨ e ≠ 0) ∧ a-b + g * (c-d) = z * e)) :
    b = a ∧ c = d ∧ e = 0 := by
  have he : a-b + g * (c-d) = z * e := by grind only
  have h : ¬(a-b ≠ 0 ∨ c-d ≠ 0 ∨ e ≠ 0) := fun h => clean ⟨h,he⟩
  grind only

namespace Parts

variable (s : Parts p tries) (f : Qrom.Frame q) (π : Proof q) (d : Coins q)
  {resolve : Resolver p} (hm : s.Matches f π d) (hc : s.clean resolve)

def publicTarget := mle d.tau1 (Params.target f.commitment π.opening f.value d.alpha)

include hm hc

theorem mix_eq (cert : certified p (rows p π.images) (s.table resolve))
    (eq : claimedFused f.commitment f.value π d = fusedSum p f.point d (s.table resolve)) :
    p.batch f.point d.root d.alpha d.tau1 (s.table resolve) = publicTarget f π d ∧
    π.sClaim = mappedTerm d.virt (s.table resolve) ∧ binaryTerm p d.virt (s.table resolve) = 0 := by
  have vl := s.virt_length f π d hm
  rw [fused_balance _ _ _ _ (hm.finalLen.trans vl.symm), linearTerm_eq _ _ _ _ vl _ cert] at eq
  refine separated _ _ _ _ _ d.gamma d.zetaBin eq ?_
  have cleanMix := s.mix_clean hc hm.len
  change ¬ mixHit
    (publicSum p tries s.root s.img - publicRow p tries s.root s.img (s.table resolve))
    (claimView p tries s.mix - mappedTerm s.rs (s.table resolve))
    (binaryTerm p s.rs (s.table resolve)) s.mix.2 at cleanMix
  simp only [publicSum,publicRow,hm.cm,hm.op,hm.value,hm.alpha,hm.tau1,hm.point,hm.root,
    hm.claim,hm.virt] at cleanMix
  intro h
  apply cleanMix
  exact ⟨hm.mixOk,h.1,by rw [← hm.gamma,← hm.zeta] at h; exact h.2⟩

theorem image_eq
    (rzero : rangeSum d (fun i => mapped (s.table resolve i)) = 0)
    (batch : p.batch f.point d.root d.alpha d.tau1 (s.table resolve) = publicTarget f π d) :
    (∀ i < 2^(p.tail+2), mapped (s.table resolve i) * (mapped (s.table resolve i)-2) = 0) ∧
    (∀ j < 9, ∀ a, p.row f.point d.root a j (s.table resolve) =
      Params.target f.commitment π.opening f.value a j) := by
  have miss := s.images_clean hc
  rw [hm.cm,hm.op,hm.point,hm.value,hm.root] at miss
  have e0 : mle (tau0View p tries s.img)
      (fun i => mapped (s.table resolve i) * (mapped (s.table resolve i)-2)) = 0 := by
    rw [hm.tau0]
    exact rzero
  have e1 : p.batch f.point d.root (alphaView p tries s.img)
      (tau1View p tries s.img) (s.table resolve) =
      mle (tau1View p tries s.img) (Params.target f.commitment π.opening f.value
        (alphaView p tries s.img)) := by
    rw [hm.tau1,hm.alpha]
    exact batch
  constructor
  · intro i hi
    exact of_not_not fun ne => miss ⟨hm.imageOk, Or.inl ⟨⟨i,hi,ne⟩,e0⟩⟩
  · intro j hj a
    exact of_not_not fun ne => miss ⟨hm.imageOk, Or.inr ⟨⟨j,hj,a,ne⟩,e1⟩⟩

theorem algebraic (cert : certified p (rows p π.images) (s.table resolve))
    (carry : π.wClaim = mle d.finalPoint.coords (s.table resolve))
    (range : checkRange d.tau0 d.virt π.range 0 π.sClaim = true)
    (fused : p.verifyFused f.commitment f.point f.value d π = true) :
    Algebraic p f π d (s.table resolve) := by
  have heq := s.fused_eq f π d hm hc fused carry
  obtain ⟨batch,sc,binary⟩ := s.mix_eq f π d hm hc cert heq
  have rzero := s.range_eq f π d hm hc range sc
  obtain ⟨rng,allRows⟩ := s.image_eq f π d hm hc rzero batch
  exact ⟨rng,s.binary_eq f π d hm hc binary,allRows,sc,carry⟩

end Parts

/-- The only table input is a predetermined function of the image
vector. Its result must open this vector with the scheduled bounds
and have the claimed terminal evaluation. -/
theorem algebraic_of_clean (p : Params q) (tries : ℕ) (resolve : Resolver p)
    (H : Key p tries → Word) (f : Qrom.Frame q) (a : Opening q)
    (enc : Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes)
    (ok : p.verifyOpening ((plan p tries).oracle H) f.commitment f.point f.value a = true)
    (hc : ¬ occurs (prefixTest p tries resolve)
      (trace H (verify p (plan p tries) (0,0) f.commitment f.point f.value f.bytes))) :
    let d := (Params.replay ((plan p tries).oracle H) f.commitment f.point f.value a.proof).1
    let I := rows p a.proof.images
    certified p I (resolve I) → a.proof.wClaim = mle d.finalPoint.coords (resolve I) →
      Algebraic p f a.proof d (resolve I) := by
  obtain ⟨s,log,hm⟩ := Parts.recover H a f enc ok
  rw [log] at hc
  have clean : s.clean resolve := hc
  obtain ⟨r,g⟩ := checked_rounds p _ _ _ _ a ok
  have result := s.algebraic _ _ _ hm clean
  rw [Parts.table,hm.images] at result
  exact fun cert carry => result cert carry r g

end Cryptix.CertiAkita.OracleReplay.Tagged
