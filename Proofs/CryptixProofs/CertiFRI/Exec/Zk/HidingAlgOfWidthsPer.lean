import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestDegTightPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkKeyOkB

/-!
# The per-circuit widths of a key

The verifier opens circuit `c` on its own main and lookup columns, `mainWidth + stage2Width` of
them, at `ζ` and at `g ζ`, and batches exactly those in its reduced openings. The uniform model
gives every circuit `keyW` columns, the widest; the columns of circuit `c` at or past its own
width are opened by no claim. This file gives the key's data at per-circuit widths, for the
per-circuit model (`HidingHvzkHeightsPer`, `NumDataPer`):

* `keyWPer c = mainWidth + stage2Width` of the `c`-th active circuit, `keyClPer c` its column
  layout on `keyWPer c` columns (main columns first, then the lookup columns), `keyDataPer`;
* `keyCl_main_eq`, `keyCl_stage2_eq`: the uniform layout is the per-circuit one cast into the
  `keyW` columns, so the two read the same columns;
* `lt_keyWPer_of_mem_keyCl`: every column the uniform layout places lies below the circuit's
  own width, so the columns at or past it are phantom;
* `keyClPer_nodup`, `keyClPer_disj`, `length_keyClPer_*`: the conditions `KeyOk` asks of the
  layout;
* `weight_eq_zero_of_le`, `decRec_wZ_eq_zero`, `decRec_wZg_eq_zero`: a layout that places the
  phantom columns in no opening group (`PhantomOut`) gives them batching weight `0`, so they drop
  out of the reduced openings of the uniform model.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingProver

variable (pk : ProvingKey)

/-- **The width of the `c`-th active circuit**: its main and lookup columns. -/
def keyWPer (c : Fin (nOf pk)) : ℕ := (keyCirc pk c).mainWidth + (keyCirc pk c).stage2Width

theorem keyWPer_le (c : Fin (nOf pk)) : keyWPer pk c ≤ keyW pk := le_keyW pk c

/-- **The column layout of the `c`-th circuit on its own columns**: main columns first, then
the lookup columns. -/
def keyClPer (c : Fin (nOf pk)) : ColLayout (keyWPer pk c) where
  main := List.ofFn fun j : Fin (keyCirc pk c).mainWidth =>
    ⟨j.val, by unfold keyWPer; omega⟩
  stage2 := List.ofFn fun j : Fin (keyCirc pk c).stage2Width =>
    ⟨(keyCirc pk c).mainWidth + j.val, by unfold keyWPer; omega⟩

/-- **The key's data at per-circuit widths.** -/
noncomputable def keyDataPer (fv : Fin (nOf pk) → ℕ → ℕ → GoldilocksField) :
    NumDataPer (nOf pk) (keyWPer pk) :=
  ⟨keyCirc pk, keyK pk, keyClPer pk, keyFixed pk fv⟩

theorem length_keyClPer_main (c : Fin (nOf pk)) :
    (keyClPer pk c).main.length = (keyCirc pk c).mainWidth := by
  simp [keyClPer]

theorem length_keyClPer_stage2 (c : Fin (nOf pk)) :
    (keyClPer pk c).stage2.length = (keyCirc pk c).stage2Width := by
  simp [keyClPer]

theorem keyClPer_nodup (c : Fin (nOf pk)) : (keyClPer pk c).stage2.Nodup := by
  refine List.nodup_ofFn.mpr fun a b h => Fin.ext ?_
  have := congrArg Fin.val h
  simp only at this
  omega

theorem keyClPer_disj (c : Fin (nOf pk)) :
    ∀ i ∈ (keyClPer pk c).stage2, i ∉ (keyClPer pk c).main := by
  intro i hi hm
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨b, hb⟩ := List.mem_ofFn.mp hm
  have := congrArg Fin.val hb
  simp only at this
  omega

/-- **The uniform layout is the per-circuit one cast into the `keyW` columns**: main columns. -/
theorem keyCl_main_eq (c : Fin (nOf pk)) :
    (keyCl pk c).main = (keyClPer pk c).main.map (Fin.castLE (keyWPer_le pk c)) := by
  simp [keyCl, keyClPer, List.map_ofFn, Function.comp_def]

/-- The uniform layout is the per-circuit one cast into the `keyW` columns: lookup columns. -/
theorem keyCl_stage2_eq (c : Fin (nOf pk)) :
    (keyCl pk c).stage2 = (keyClPer pk c).stage2.map (Fin.castLE (keyWPer_le pk c)) := by
  simp [keyCl, keyClPer, List.map_ofFn, Function.comp_def]

/-- **Every column the uniform layout places lies below the circuit's own width.** -/
theorem lt_keyWPer_of_mem_keyCl (c : Fin (nOf pk)) (i : Fin (keyW pk))
    (hi : i ∈ (keyCl pk c).main ∨ i ∈ (keyCl pk c).stage2) : i.val < keyWPer pk c := by
  rcases hi with hi | hi
  · rw [keyCl_main_eq] at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.isLt
  · rw [keyCl_stage2_eq] at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.isLt

/-! ## Phantom columns carry weight zero -/

section Phantom

variable {n w S P R kOpen mw mo nR q logMax : ℕ}

/-- **A layout that places the phantom columns in no opening group**: the columns of circuit `c`
at or past its width `wc c` sit at a group index `≥ mo`, past the opening weights. -/
def PhantomOut (wc : Fin n → ℕ) (mo : ℕ) (L : DecodeZk.Layout n w S P R) : Prop :=
  ∀ (c : Fin n) (i : Fin w), wc c ≤ i.val → mo ≤ L.oZ (c, i) ∧ mo ≤ L.oZg (c, i)

theorem Rec.weight_eq_zero_of_le (x : Rec kOpen mw mo nR q logMax) {o : ℕ} (col : ℕ)
    (ho : mo ≤ o) : x.weight o col = 0 := by
  unfold Rec.weight
  have h : ¬ o < mo := by omega
  simp [h]

/-- **A phantom column has weight `0` at `ζ`.** -/
theorem decRec_wZ_eq_zero {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {wc : Fin n → ℕ}
    (WR : ℕ) (L : DecodeZk.Layout n w S P R) (hL : PhantomOut wc mo L)
    (x : Rec kOpen mw mo nR q logMax) (c : Fin n) (i : Fin w) (hi : wc c ≤ i.val) :
    (decRec (C := C) WR L x).wZ (c, i) = 0 :=
  x.weight_eq_zero_of_le _ (hL c i hi).1

/-- **A phantom column has weight `0` at `g ζ`.** -/
theorem decRec_wZg_eq_zero {C : HCircuit GoldilocksField Fp3Model 3 n w S P R} {wc : Fin n → ℕ}
    (WR : ℕ) (L : DecodeZk.Layout n w S P R) (hL : PhantomOut wc mo L)
    (x : Rec kOpen mw mo nR q logMax) (c : Fin n) (i : Fin w) (hi : wc c ≤ i.val) :
    (decRec (C := C) WR L x).wZg (c, i) = 0 :=
  x.weight_eq_zero_of_le _ (hL c i hi).2

end Phantom

end Cryptix.CertiFRI.Zk.WholeProof
