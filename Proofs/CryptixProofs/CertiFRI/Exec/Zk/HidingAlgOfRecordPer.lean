import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRecord
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybridPer
import CryptixProofs.CertiFRI.P3.DecodeZkPer

/-!
# The decoding of a challenge record, per-circuit widths and slices

`decRec` of `HidingAlgOfRecord.lean` for the model `HCircuitPer` and the layout
`DecodeZkPer.Layout`: `ζ`, on each layer the distinct query points of its FRI level, and every
batching weight read at the opening group and column of the layout, the weights of circuit `c`
on its own `w c` columns and `S c` slices.

* `exists_xs_decRec`, `exists_xs_decRec_toRec`: every padded query point of a level is one of the
  decoded points.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeightsPer
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof (Rec toRec Rec.weight Rec.levelPts ldePoint_mod)

variable {kOpen mw mo nR q logMax : ℕ}

/-- **The decoding of a record**, for any circuit of the per-circuit model. -/
noncomputable def decRec {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}
    {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R}
    (WR : ℕ) (L : DecodeZkPer.Layout n w S P R) (x : Rec kOpen mw mo nR q logMax) :
    HChal C WR where
  ζ := x.zeta
  mq h := (x.levelPts (L.lvl h)).card
  xs h ℓ := ((x.levelPts (L.lvl h)).equivFin.symm ℓ).1
  wZ c i := x.weight (L.oZ c i) (L.cZ c i)
  wZg c i := x.weight (L.oZg c i) (L.cZg c i)
  wS c sj := x.weight (L.oS c sj) (L.cS c sj)
  wM pj := x.weight (L.oM pj) (L.cM pj)
  cR i := x.weight L.oR i

/-- **Every padded query point of a level is a decoded point.** -/
theorem exists_xs_decRec {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}
    {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R}
    (WR : ℕ) (L : DecodeZkPer.Layout n w S P R) (x : Rec kOpen mw mo nR q logMax)
    (h : Fin (R + 1)) (t : Fin q) :
    ∃ ℓ, (decRec (C := C) WR L x).xs h ℓ = DecodeZk.ldePoint logMax (L.lvl h) (x.idx t).val := by
  have hm : DecodeZk.ldePoint logMax (L.lvl h) (x.idx t).val ∈ x.levelPts (L.lvl h) :=
    List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨t, rfl⟩)
  exact ⟨(x.levelPts (L.lvl h)).equivFin ⟨_, hm⟩, by simp [decRec]⟩

/-- The point of the padded query `t` of the run, at a level, is a decoded point of the record. -/
theorem exists_xs_decRec_toRec {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ}
    {C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} (WR : ℕ)
    (L : DecodeZkPer.Layout n w S P R)
    (cl : ByteZk.Claims) (c : RunChal) (h : Fin (R + 1)) (t : Fin q) :
    ∃ ℓ, (decRec (C := C) WR L (toRec kOpen mw mo nR q logMax cl c)).xs h ℓ =
      DecodeZk.ldePoint logMax (L.lvl h) (c.indices.getD t 0) := by
  obtain ⟨ℓ, hℓ⟩ := exists_xs_decRec (C := C) WR L (toRec kOpen mw mo nR q logMax cl c) h t
  exact ⟨ℓ, hℓ.trans (ldePoint_mod _ _ _)⟩

end Cryptix.CertiFRI.Zk.WholeProofPer
