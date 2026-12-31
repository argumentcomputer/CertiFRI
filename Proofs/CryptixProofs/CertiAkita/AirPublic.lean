import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirPublicProver
import CryptixProofs.CertiAkita.AirGrid
import CryptixProofs.CertiAkita.AirHonest
import CryptixProofs.CertiAkita.AirSecurity

/-!
# Public opening by recomputation of the pinned Akita commitment

A correct public packet discloses the entire grid. For a fixed reference
grid the only computational term is acceptance of a different disclosure
with the same actual commitment. This result places no numerical bound on
that event. The joint probability of a wrong native trace or wrong LogUp
boundary with the original disclosure has a separate information bound.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.Disclosure

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

/-- Honest acceptance follows from generation, including every successful
challenge search, without assuming that the public verifier succeeds. -/
theorem prove_verify {s : Setup} {ctx : Context} {tries : ℕ} {g : Grid}
    {cm : Commitment} {b : ByteArray} (gen : prove? s ctx tries g = some (cm,b)) :
    verify s ctx cm b = true := by
  obtain ⟨he,size,pad,read,req,hr⟩ := generated gen
  obtain ⟨run,len,ok⟩ := Prover.generate_checked hr
  rw [verify, verifyWith, ite_eq_right (by simp only [size,bne_self_eq_false,Bool.false_eq_true,
    not_false_eq_true]), OuterAir.verify_iff]
  exact ⟨req,run,(check_iff ..).mpr ⟨len,g,read,pad,he.symm,ok⟩⟩

/-- Every accepted opening authenticates its disclosed evaluation
through the exact original commitment. A different grid with the same
digest remains an explicit alternative. -/
theorem check_reference (s : Setup) (g : Grid) (req : Request) (b : ByteArray)
    (pass : check s (Fp128.commit s g) req b = true) :
    req.value = eval req.point (packed 9 (asTrace g)) ∨
    ∃ t, decode? b = some t ∧ t ≠ g ∧ Fp128.commit s t = Fp128.commit s g := by
  obtain ⟨_,t,ht,_,cm,ok⟩ := (check_iff ..).mp pass
  by_cases same : t = g
  · exact Or.inl (same ▸ ok)
  · exact Or.inr ⟨t,ht,same,cm⟩

/-- The disclosed trace has the expected commitment, canonical cells,
valid native multiplication witnesses and the same signed LogUp boundary.
The public bus is fixed by the caller. -/
def Certified (s : Setup) (ctx : Context) (cm : Commitment) (b : ByteArray) : Prop :=
  ∃ t rs p, decode? (openingBytes b) = some t ∧ Fp128.commit s t = cm ∧
    t = grid rs ∧ (∀ i, ∃ x y, rs.get i = OuterGoldilocks.witness x y) ∧
    parse? 9 (prefixBytes b) = some p ∧
    V2.LogUpOK (bindTrace 9 ctx cm) 14 (groups 9 (asTrace t)) p.tree

/-- Both inputs to the actual commitment function are identified. -/
def OtherGrid (s : Setup) (g : Grid) (b : ByteArray) : Prop :=
  ∃ t, decode? (openingBytes b) = some t ∧ t ≠ g ∧ Fp128.commit s t = Fp128.commit s g

theorem split (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray) (H : Oracle 9)
    (pass : verifyWith H s ctx (Fp128.commit s g) b = true)
    (bad : ¬Certified s ctx (Fp128.commit s g) b) :
    OtherGrid s g b ∨ Miss 9 ctx (Fp128.commit s g) (asTrace g) (prefixBytes b) H := by
  obtain ⟨_,r,t,run,_,ht,pad,cm,ok⟩ := accepted pass
  by_cases same : t = g
  · subst t
    refine Or.inr ⟨?_,r,run,ok⟩
    rintro ⟨gates,p,parse,logup⟩
    obtain ⟨rs,he,rows⟩ := grid_native g (decode_small _ _ ht) pad gates
    exact bad ⟨g,rs,p,ht,cm,he,rows,parse,logup⟩
  · exact Or.inl ⟨t,ht,same,cm⟩

variable {W : Type} [Fintype W] (s : Setup) (ctx : Context) (g : Grid)
  (input : W → ByteArray) (A : Qrom.Prover (Key 9) Digest64 W) (Q : ℕ)

/-- One ideal-oracle bound across the entire 44,108-byte verification.
The same work register selects the reduction prefix and disclosure. -/
theorem public_bound :
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyWith H s ctx (Fp128.commit s g) (input w) = true ∧
      ¬Certified s ctx (Fp128.commit s g) (input w)) ≤
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyWith H s ctx (Fp128.commit s g) (input w) = true ∧ OtherGrid s g (input w)) +
      (((Q+84 : ℕ) : ℝ) / 2^128)^2 / 8 := by
  refine le_trans ?_ (add_le_add le_rfl
    (miss_bound_128 9 ctx (Fp128.commit s g) (asTrace g) (fun w => prefixBytes (input w)) A Q))
  apply Qrom.probability_split
  rintro w H ⟨pass,bad⟩
  exact (split s ctx g _ _ pass bad).imp_left (fun other => ⟨pass,other⟩)

/-- With the original disclosure the information bound applies without
any commitment premise or assumed hardness. -/
theorem original_bound (limit : Q+84 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyWith H s ctx (Fp128.commit s g) (input w) = true ∧
      decode? (openingBytes (input w)) = some g ∧
      ¬Certified s ctx (Fp128.commit s g) (input w)) ≤ 1 / 2^131 := by
  have small : ((Q+84 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast limit
  refine le_trans (event_bound 9 ctx (Fp128.commit s g) (asTrace g)
    (fun w => prefixBytes (input w)) A Q _ ?_) ?_
  · rintro w H ⟨pass,read,bad⟩
    refine (split s ctx g _ _ pass bad).resolve_left ?_
    rintro ⟨t,ht,ne,_⟩
    exact ne (Option.some.inj (ht.symm.trans read))
  · refine le_trans (budget Q (queries 9)) ?_
    calc
      (((Q+84 : ℕ) : ℝ) / 2^128)^2 / 8 ≤ ((2:ℝ)^64 / 2^128)^2 / 8 := by gcongr
      _ = _ := by norm_num

end Cryptix.CertiAkita.OuterAir.Disclosure
