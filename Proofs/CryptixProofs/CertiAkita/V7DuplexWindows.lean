import CryptixProofs.CertiAkita.V7DuplexCut

/-!
# Ordered v7 field windows with a contiguous bit suffix

The same physical word tape supports up to N consecutive quintic
draws and a suffix of m bit requests. Exactly n field draws are
scheduled. Unused windows come from the far end of the tape.
-/

namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.HonestRunOracle
open Cryptix.CertiWHIR.Hop3Air
open V7Sample

def resize {n m : ℕ} (h : n = m) : Tape n ≃ Tape m :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl _)

theorem resize_stream {n m : ℕ} (h : n = m) (c : V7Challenger) :
    resize h (stream n c) = stream m c := rfl

abbrev Output (m N : ℕ) := (Fin N → Tape 320) × Tape m

def empty (m : ℕ) : Tape m ≃ Output m 0 where
  toFun t := (Fin.elim0, t)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => Fin.elim0 i) rfl

/-- The field budget and the requested count are kept separate. An
unused logical field costs no physical words before the bit suffix. -/
def collect (m : ℕ) : (N n : ℕ) → Tape (m+320*N) ≃ Output m N
  | 0, _ => empty m
  | N+1,n =>
    let one := if n = 0 then unused (m+320*N) 320 else cut (m+320*N) 320 (extension 64)
    (resize (show m+320*(N+1) = m+320*N+320 by omega)).trans
      (one.trans ((Equiv.prodCongr (Equiv.refl _) (collect m N (n-1))).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (Fin.consEquiv (fun _ => Tape 320)) (Equiv.refl _)))))

def readout (m N n : ℕ) (c : State) := collect m N n (stream (m+320*N) c.inner)

theorem no_fields (m N : ℕ) (c : State) :
    (readout m N 0 c).2 = stream m c.inner := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [readout,collect]
    dsimp only [Equiv.trans_apply,ite_true,Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply,
      Equiv.refl_apply,resize_stream,unused_tail,Nat.zero_sub]
    exact ih

private theorem element (m N n : ℕ) (c : State) (live : c.ok = true) :
    let t := readout m (N+1) (n+1) c
    let r := readout m N n (next c)
    ext 64 (t.1 0) = (V7Challenger.sampleExt5Aux 64 c.inner).2 ∧
      Fin.tail t.1 = r.1 ∧ t.2 = r.2 := by
  have h := cut_ext (m+320*N) c.inner
  dsimp only at h
  have next_eq : (next c).inner = (V7Challenger.sampleExt5Aux 64 c.inner).1 := by
    rw [next_state,ite_eq_left live,used_state]
  dsimp only [readout]
  rw [collect]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Equiv.trans_apply,
    Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply,Equiv.refl_apply,Fin.consEquiv_apply,
    Prod.map,Fin.tail_cons,Fin.cons_zero,resize_stream,next_eq,h.1,h.2,and_self]

/-- Each live field starts at the cursor left by the previous one.
This includes the first draw that exhausts its rejection budget. -/
theorem field_read (m N n : ℕ) (c : State) (i : Fin N) (active : i.val < n)
    (live : (step c i.val).ok = true) :
    (ext 64 ((readout m N n c).1 i)).map GoldilocksExt5.toModel = field (step c i.val) := by
  induction N generalizing n c with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨head,tail,_⟩ := element m N n c (live_before live (Nat.zero_le _))
      rw [field,ite_eq_left live]
      cases i using Fin.cases with
      | zero => exact congrArg (Option.map GoldilocksExt5.toModel) head
      | succ j =>
        have hi : j.val < n := Nat.lt_of_succ_lt_succ active
        rw [Fin.val_succ, step_tail] at live ⊢
        have val := ih n (next c) j hi live
        rw [field,ite_eq_left live,←tail] at val
        exact val

/-- The bit suffix starts immediately after the final draw, even when
the last read leaves a partly used BLAKE2b block. -/
theorem bit_read (m N n : ℕ) (c : State) (fit : n ≤ N) (live : (step c n).ok = true) :
    (readout m N n c).2 = stream m (step c n).inner := by
  induction N generalizing n c with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ N ih =>
    cases n with
    | zero => exact no_fields m (N+1) c
    | succ n =>
      have h := (element m N n c (live_before live (Nat.zero_le _))).2.2
      rw [step_tail] at live ⊢
      exact h.trans (ih n _ (Nat.le_of_succ_le_succ fit) live)

end Cryptix.CertiAkita.V7Duplex.Pack
