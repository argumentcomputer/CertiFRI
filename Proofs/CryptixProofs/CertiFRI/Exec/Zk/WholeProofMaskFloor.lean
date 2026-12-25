import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsMask
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFloor

/-!
# The per-mask count from the trace-height floor

In the shipped protocol the circuit at position `c` reads the boundary masks `c` and `c - 1`
(`Stark.maskedDeltaScaled`): the reading `rdAdj`. Mask `p` is then needed on the points of the
mask layer and of the layers of at most two circuits (`card_filter_rdAdj_le`), at most `3 q`
points (`card_MPtsP_rdAdj_le`), and the per-mask count of `HGoodM`,
`[K : F] + |MPtsP ch rdAdj p| + 1 ≤ 2 N_lm`, follows from the floor `q · 2 ^ max a 1 + 2 [K : F]
≤ N_lm` for any number of layers (`maskCountP_of_floor`), in particular from `ZkKey.check` and
an accepted shape (`maskCountP_of_check_shape`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof.MaskFloor

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Polynomial

/-- The shipped reading of the boundary masks: circuit `c` reads masks `c` and `c - 1`. -/
def rdAdj {n P : ℕ} (c : Fin n) (p : Fin P) : Prop := p.val = c.val ∨ p.val + 1 = c.val

instance {n P : ℕ} : DecidableRel (rdAdj (n := n) (P := P)) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- At most two circuits read a mask. -/
theorem card_filter_rdAdj_le {n P : ℕ} (p : Fin P) :
    (Finset.univ.filter fun c : Fin n => rdAdj c p).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun c : Fin n => rdAdj c p) ⊆
      (Finset.univ.filter fun c : Fin n => c.val = p.val) ∪
        (Finset.univ.filter fun c : Fin n => c.val = p.val + 1) := by
    intro c hc
    rcases (Finset.mem_filter.mp hc).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
  have h1 : (Finset.univ.filter fun c : Fin n => c.val = p.val).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
  have h2 : (Finset.univ.filter fun c : Fin n => c.val = p.val + 1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] {d n w S P R WR : ℕ}

/-- Mask `p` is needed on at most `3 q` points. -/
theorem card_MPtsP_rdAdj_le {C : HCircuit F K d n w S P R} (ch : HChal C WR) {q : ℕ}
    (hq : ∀ h, ch.mq h ≤ q) (p : Fin P) : (MPtsP rdAdj ch p).card ≤ 3 * q := by
  unfold MPtsP
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image (ch.xs C.lm)).card ≤ q :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hq _)
  have h2 : ((Finset.univ.filter fun c : Fin n => rdAdj c p).biUnion
      fun c => Finset.univ.image (ch.xs (C.lay c))).card ≤ 2 * q := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ c ∈ Finset.univ.filter (fun c : Fin n => rdAdj c p),
          (Finset.univ.image (ch.xs (C.lay c))).card
        ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin n => rdAdj c p), q :=
          Finset.sum_le_sum fun c _ => Finset.card_image_le.trans
            (by rw [Finset.card_univ, Fintype.card_fin]; exact hq _)
      _ = (Finset.univ.filter fun c : Fin n => rdAdj c p).card * q := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * q := Nat.mul_le_mul_right _ (card_filter_rdAdj_le p)
  omega

/-- **The per-mask count from the floor**, for any number of layers. -/
theorem maskCountP_of_floor {C : HCircuit F K d n w S P R} (ch : HChal C WR) {q a e : ℕ}
    (he : Module.finrank F K = e) (he1 : 1 ≤ e) (hN : q * 2 ^ max a 1 + 2 * e ≤ C.N C.lm)
    (hq : ∀ h, ch.mq h ≤ q) (p : Fin P) :
    Module.finrank F K + (MPtsP rdAdj ch p).card + 1 ≤ 2 * C.N C.lm := by
  have h1 := card_MPtsP_rdAdj_le ch hq p
  have h2 : 2 ≤ 2 ^ max a 1 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ max a 1 := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h3 : q * 2 ≤ q * 2 ^ max a 1 := Nat.mul_le_mul_left _ h2
  omega

/-- **The per-mask count from `ZkKey.check` and an accepted shape**: if the mask layer has the
height of an active circuit of a proof whose shape the hiding verifier accepts under a checked
key, with at most `numQueries` points per layer, the per-mask count of `HGoodM` holds at every
mask, for any number of layers. -/
theorem maskCountP_of_check_shape {G EF D InputProof CommitProof : Type} [FieldOps G]
    [FieldOps EF] [ExtensionOps G EF] {key : ZkKey} {sys : System G D}
    {proof : Stark.Proof G EF D InputProof CommitProof} (hk : key.check = true)
    (hs : shapeOkZk key.hidingParams sys proof = true) {C : HCircuit F K d n w S P R}
    (ch : HChal C WR) (he : Module.finrank F K = 3)
    (hlm : ∃ pp ∈ (activeIndices proof.active).zipIdx,
      C.N C.lm = 2 ^ proof.logDegrees.getD pp.2 0)
    (hq : ∀ h, ch.mq h ≤ key.key.params.numQueries) (p : Fin P) :
    Module.finrank F K + (MPtsP rdAdj ch p).card + 1 ≤ 2 * C.N C.lm := by
  obtain ⟨pp, hpp, hN⟩ := hlm
  have hf := Floor.floor_of_check_shape hk hs pp hpp
  rw [← hN] at hf
  exact maskCountP_of_floor ch he (by norm_num) hf hq p

end Cryptix.CertiFRI.Zk.WholeProof.MaskFloor
