import CryptixProofs.CertiAkita.DirectFoldBinaryRows
import CryptixProofs.CertiAkita.QuadCompressDigits

/-!
# Binary digits and negacyclic matrix actions

Read the 128 signed binary planes in the same order as the compression
gadget. Contracting the selected setup columns recovers one ordinary
negacyclic matrix action for each level.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open QuadTrace (convolution)
open Reduction.Projection (powers scalar)
open QuadSuccessor.Radix16.Fusion (transpose_dot)

def binaryDecode (off : ℕ) (chi : ℕ → L) {m : ℕ} (r : Fin m) :=
  ∑ t : Fin 128, (2 : L)^t.val * chi (off+(t.val*m+r.val))

def binaryAction (setup : Array F) (count off : ℕ) (chi : ℕ → L) {d : ℕ} (r : Fin d) :=
  ∑ i : Fin count, convolution
    (fun k => model (QuadField.embed setup[d*i.val+k.val]!))
    (fun k => chi (off+(d*i.val+k.val))) r

def binaryPart (w : ℕ → L) (setup : Array F) (o d count off : ℕ) (chi : ℕ → L) :=
  ∑ i : Fin count, ∑ k : Fin d,
    binarySlot w setup o d (d*i.val) k * chi (off+(d*i.val+k.val))

private theorem radix_sum {n d m : ℕ} (shape : n*d = 128*m) (w : ℕ → L)
    (off : ℕ) (chi : ℕ → L) :
    (∑ i : Fin n, ∑ k : Fin d, w ((d*i.val+k.val)%m) *
      model (powers (scalar 2) 128)[(d*i.val+k.val)/m]! * chi (off+(d*i.val+k.val))) =
    ∑ r : Fin m, w r.val * binaryDecode off chi r := by
  let f (u : Fin n × Fin d) :=
    let slot := d*u.1.val+u.2.val
    w (slot%m) * model (powers (scalar 2) 128)[slot/m]! * chi (off+slot)
  have eq : (∑ i : Fin n, ∑ k : Fin d, f (i,k)) =
      ∑ t : Fin 128, ∑ r : Fin m, f (QuadCompress.position shape (t,r)) := by
    rw [← Fintype.sum_prod_type f,← Equiv.sum_comp (QuadCompress.position shape) f,
      Fintype.sum_prod_type]
  change (∑ i : Fin n, ∑ k : Fin d, f (i,k)) = _
  rw [eq,Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [binaryDecode,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have rem : (t.val*m+r.val)%m = r.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt r.isLt]
  have div : (t.val*m+r.val)/m = t.val := by
    rw [Nat.add_comm,Nat.mul_comm t.val,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt r.isLt),
      Nat.div_eq_of_lt r.isLt,Nat.zero_add]
  dsimp only [f]
  rw [Nat.mul_comm d,QuadCompress.position_val,rem,div,power_at _ t.isLt,scalar,
    QuadField.model_embed,QuadField.scalar_nat,map_natCast,Nat.cast_ofNat,mul_assoc]

private theorem action_sum (d count o off : ℕ) (w : ℕ → L) (setup : Array F) (chi : ℕ → L) :
    (∑ i : Fin count, ∑ k : Fin d,
      twist w o (fun j => QuadField.embed setup[d*i.val+j]!) k * chi (off+(d*i.val+k.val))) =
    ∑ r : Fin d, w (o+r.val) * binaryAction setup count off chi r := by
  simp only [binaryAction,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin d))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (transpose_dot (fun r : Fin d => w (o+r.val))
    (fun k => model (QuadField.embed setup[d*i.val+k.val]!))
    (fun k => chi (off+(d*i.val+k.val)))).symm

theorem binaryPart₁ (w : ℕ → L) (setup : Array F) (o off : ℕ) (chi : ℕ → L) :
    binaryPart w setup o 32 1024 off chi =
      (∑ r : Fin 256, w (o+r.val) * binaryDecode off chi r) -
      ∑ r : Fin 32, w (o+256+r.val) * binaryAction setup 1024 off chi r := by
  simp only [binaryPart,binarySlot,ite_true,sub_mul,Finset.sum_sub_distrib]
  exact congrArg₂ (·-·)
    (radix_sum (by decide : 1024*32 = 128*256) (fun k => w (o+k)) off chi)
    (action_sum 32 1024 (o+256) off w setup chi)

theorem binaryPart₂ (w : ℕ → L) (setup : Array F) (o off : ℕ) (chi : ℕ → L) :
    binaryPart w setup o 16 256 off chi =
      (∑ r : Fin 32, w (o+256+r.val) * binaryDecode off chi r) +
      ∑ r : Fin 16, w (o+288+r.val) * binaryAction setup 256 off chi r := by
  simp only [binaryPart,binarySlot,ite_eq_right (by decide : (16:ℕ) ≠ 32),add_mul,
    Finset.sum_add_distrib,← Nat.add_assoc o 256]
  exact congrArg₂ (·+·)
    (radix_sum (by decide : 256*16 = 128*32) (fun k => w (o+256+k)) off chi)
    (action_sum 16 256 (o+288) off w setup chi)

end Cryptix.CertiAkita.Direct.Product.Fold
