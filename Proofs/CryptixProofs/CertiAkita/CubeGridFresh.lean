import CryptixProofs.CertiAkita.CubeNeighbors

/-!
# Exact mass of fresh recursive tapes

Fix all recursive coins. The anchor still has eight independent words,
each excluding one fixed value. This calculation concerns the sampling
law alone and needs no independence between a response and the anchor.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped Classical

def allowed (u : Coins axes) :
    {c : Seed // Fresh axes c u} ≃ ((i : Axis) → {a : Qrom.Word // a ≠ replacement axes u i}) where
  toFun c i := ⟨c.val i,c.property i⟩
  invFun v := ⟨fun i => (v i).val,fun i => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem count {A I T : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Fintype T] (drop : I → A)
    (e : T ≃ ((i : I) → {a : A // a ≠ drop i})) :
    Fintype.card T = (Fintype.card A-1)^Fintype.card I := by
  have single (a : A) : Fintype.card {b : A // b ≠ a} = Fintype.card A - 1 := by
    change Fintype.card {b : A // ¬b = a} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  rw [Fintype.card_congr e,Fintype.card_pi]
  simp only [single,Finset.prod_const,Finset.card_univ]

theorem allowed_count (u : Coins axes) :
    Fintype.card {c : Seed // Fresh axes c u} = (2^128-1)^8 := by
  have eq := count (I := Axis) (replacement axes u) (allowed u)
  rw [show Fintype.card Qrom.Word = 2^128 from Fintype.card_fin _,
    show Fintype.card Axis = 8 from Fintype.card_fin _] at eq
  exact eq

theorem fresh_given (u : Coins axes) :
    avg (fun c => if Fresh axes c u then (1 : ℝ) else 0) = (1 - 1/2^128)^8 := by
  have seeds : Fintype.card Seed = (2^128)^8 := by
    change Fintype.card (Fin 8 → Fin (2^128)) = _
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [avg_indicator,←Fintype.card_subtype,allowed_count,seeds,Nat.cast_pow,
    Nat.cast_sub (by decide : 1 ≤ (2:ℕ)^128),Nat.cast_one,
    one_sub_div (by positivity : (2:ℝ)^128 ≠ 0),div_pow]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

theorem fresh_probability :
    avg (fun c => avg fun u : Coins axes => if Fresh axes c u then (1 : ℝ) else 0) =
      (1 - 1/2^128)^8 := by
  rw [avg_comm,congrArg avg (funext fresh_given),avg_const]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
