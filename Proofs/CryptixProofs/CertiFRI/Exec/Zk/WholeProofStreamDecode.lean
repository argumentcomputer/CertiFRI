import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcrete
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoGood
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLay2

/-!
# The decoding of a record of a run is the verifier's decoding

The record decoding `decRec` and the verifier's decoding `DecodeZk.decH` agree on everything the
good-record conditions read (`ζ`, the query points of every layer and the randomizer weights),
for the record of run challenges `c` with `q` query indices whose randomizer group and columns
lie within the bounds of the record. They may differ on the other batching weights, which
`HGoodM`, `FriGood` and `FriShapeOk` do not read.

* `withW`: the decoded challenges with the trace, quotient and mask weights replaced;
  `hGoodM_withW`, `friGood_withW`, `friShapeOk_withW`: the conditions do not read them;
* `chalOfRun u c`: the verifier's challenges of the run `c`, with the first folding challenge
  scaled by `u`;
* `levelPts_toRec`: the points of a level of the record are those of the verifier;
* `decRec_toRec_eq`: `decRec` of the record is `decH` of `chalOfRun u c`, up to `withW`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Zk.HidingHeightsMask Cryptix.CertiFRI.Zk.HidingProver
open Polynomial

/-! ## The conditions do not read the trace, quotient and mask weights -/

section Weights

variable {n w S P R WR : ℕ} {C : HCircuit GoldilocksField Fp3Model 3 n w S P R}

/-- The decoded challenges with the weights of the trace, quotient and mask columns replaced. -/
def withW (ch : HChal C WR) (a b : Fin n × Fin w → Fp3Model)
    (s : Fin n × (Fin S × Fin 3) → Fp3Model) (m : Fin P × Fin 3 → Fp3Model) : HChal C WR :=
  { ch with wZ := a, wZg := b, wS := s, wM := m }

theorem withW_withW (ch : HChal C WR) (a b : Fin n × Fin w → Fp3Model)
    (s : Fin n × (Fin S × Fin 3) → Fp3Model) (m : Fin P × Fin 3 → Fp3Model) :
    withW (withW ch a b s m) ch.wZ ch.wZg ch.wS ch.wM = ch :=
  rfl

theorem hGoodM_withW (rd : Fin n → Fin P → Prop) [DecidableRel rd] {ch : HChal C WR}
    (h : HGoodM rd C ch) (a b : Fin n × Fin w → Fp3Model)
    (s : Fin n × (Fin S × Fin 3) → Fp3Model) (m : Fin P × Fin 3 → Fp3Model) :
    HGoodM rd C (withW ch a b s m) :=
  ⟨h.ζ_out, h.ζ_N, h.xs_inj, h.xs_N, h.den_ζ, h.den_x, h.span, h.count, h.one_nmem,
    h.mask_count⟩

theorem friGood_withW {ch : HChal C WR} {rs : List (ℕ × Fp3Model)} {Q : ℕ → Set Fp3Model}
    {Pq : ℕ → Finset Fp3Model} {sc : Fin R → Fp3Model} (h : ByteZk.FriGood C ch rs Q Pq sc)
    (a b : Fin n × Fin w → Fp3Model) (s : Fin n × (Fin S × Fin 3) → Fp3Model)
    (m : Fin P × Fin 3 → Fp3Model) :
    ByteZk.FriGood C (withW ch a b s m) rs Q Pq sc :=
  ⟨h.hlen, h.hrs, h.hA, h.hQP, h.hxQ, h.hβ, h.hinj, h.hdisj, h.hD, h.hEdeg, h.hPt, h.hnW⟩

theorem friShapeOk_withW {ch : HChal C WR} {rs : List (ℕ × Fp3Model)} {Q : ℕ → Set Fp3Model}
    {Pq : ℕ → Finset Fp3Model} {sc : Fin R → Fp3Model} (h : ByteZk.FriShapeOk C ch rs Q Pq sc)
    (a b : Fin n × Fin w → Fp3Model) (s : Fin n × (Fin S × Fin 3) → Fp3Model)
    (m : Fin P × Fin 3 → Fp3Model) :
    ByteZk.FriShapeOk C (withW ch a b s m) rs Q Pq sc :=
  ⟨h.hlen, h.hrs, h.hA, h.hQP, h.hxQ, h.hD, h.hEdeg, h.hPt, h.hnW⟩

end Weights

/-! ## The verifier's challenges of a run -/

section Bridge

variable {kOpen mw mo nR q lg : ℕ}

/-- The verifier's challenges of the run `c`: its `α`, `ζ`, tensor schedule and query indices,
with the first folding challenge `u · β₀` (the only folding challenge `algSampleOf` reads). -/
noncomputable def chalOfRun (u : Fp3Model) (c : RunChal) :
    Stark.Challenges ChallengerState Ext × TensorChallenges Ext :=
  (⟨c.stark.alpha, c.stark.zeta, default⟩,
    ⟨c.sched, #[eOf (u * GoldilocksExt3.toModel (c.betas.getD 0 0))], true, c.indices⟩)

theorem algSampleK_chalOfRun (u : Fp3Model) (c : RunChal) :
    ByteZk.algSampleK kOpen (chalOfRun u c) = scaleβ u (algSampleRC kOpen c) := by
  simp only [ByteZk.algSampleK, chalOfRun, scaleβ, algSampleRC]
  congr 3
  simp [toModel_eOf]

/-- `List.ofFn` of the padded reads of an array of size `q` is the array. -/
theorem ofFn_getD_eq_map {α β : Type} (a : Array α) (d : α) (f : α → β) (hq : a.size = q) :
    List.ofFn (fun t : Fin q => f (a.getD t.val d)) = a.toList.map f := by
  subst hq
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]
  rw [Array.getD_eq_getD_getElem?, getElem?_pos a i (by simpa using h1), Option.getD_some]

/-- **The points of a level of the record are the verifier's**, for `q` query indices. -/
theorem levelPts_toRec (cl : ByteZk.Claims) (c : RunChal) (hq : c.indices.size = q)
    (t : TensorChallenges Ext) (ht : t.indices = c.indices) (j : ℕ) :
    (toRec kOpen mw mo nR q lg cl c).levelPts j = DecodeZk.layerPts t lg j := by
  unfold Rec.levelPts DecodeZk.layerPts
  rw [ht, ← ofFn_getD_eq_map c.indices 0 _ hq]
  congr 1
  refine congrArg List.ofFn (funext fun t => ?_)
  exact ldePoint_mod _ _ _

variable {n w S P R : ℕ}

/-- **`decRec` of the record of a run is the verifier's decoding**, up to the trace, quotient
and mask weights, when the run has `q` query indices and the randomizer group and columns lie
within the bounds of the record. -/
theorem decRec_toRec_eq (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (WR : ℕ)
    (L : DecodeZk.Layout n w S P R) (cl : ByteZk.Claims) (c : RunChal) (u : Fp3Model)
    (hq : c.indices.size = q) (hmw : WR ≤ mw) (hmo : L.oR < mo) :
    decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c) =
      withW (DecodeZk.decH C WR L lg (chalOfRun u c))
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wZ
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wZg
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wS
        (decRec (C := C) WR L (toRec kOpen mw mo nR q lg cl c)).wM := by
  have hp : (toRec kOpen mw mo nR q lg cl c).levelPts =
      DecodeZk.layerPts (chalOfRun u c).2 lg :=
    funext (levelPts_toRec cl c hq _ rfl)
  have hR : (fun i : Fin WR => (toRec kOpen mw mo nR q lg cl c).weight L.oR i) =
      fun i : Fin WR => DecodeZk.decWeight (chalOfRun u c).2 L.oR i := by
    funext i
    simp only [Rec.weight, hmo, lt_of_lt_of_le i.isLt hmw, ↓reduceDIte, toRec,
      DecodeZk.decWeight, chalOfRun, GoldilocksExt3.toModel_mul]
  unfold withW decRec DecodeZk.decH
  rw [hp, hR]
  rfl

end Bridge

end Cryptix.CertiFRI.Zk.WholeProof
