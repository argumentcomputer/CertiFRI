import CryptixProofs.CertiAkita.ShellPower
import CryptixProofs.CertiAkita.ShellLift

/-!
# Correctness of packed powering and inversion for unit-shell differences

After consuming the high bits, the accumulator represents the base
raised to that prefix. Two further factors after powering give the
Frobenius fixed point. Cancellation of the final factor uses the
proved integer lift and its signed coefficient bound for distinct
slots. No cancellation property is postulated for general inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation.Shell

open Matrix Fp128
open Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

theorem bit_step (e k : ℕ) :
    e / 2^(k+1) + e / 2^(k+1) + (e.testBit k).toNat = e / 2^k := by
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : e / 2^k % 2 = 1 <;> simp [h] <;> omega

theorem leading {e : ℕ} (nonzero : e ≠ 0) : e / 2^e.log2 = 1 := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.one_mul]
    exact Nat.log2_self_le nonzero
  · have h := Nat.lt_log2_self (n := e)
    rw [Nat.pow_succ,Nat.mul_comm] at h
    exact h

theorem step_value (p : Profile) (x : Vector F p.d) (bit : Bool) (r : Power.Result p.d) :
    represent p (Power.step x bit r).value.get =
      represent p r.value.get * represent p r.value.get * represent p x.get ^ bit.toNat := by
  cases bit <;> simp [Power.step,Coordinate.product_get,represent_mul]

theorem loop_value (p : Profile) (x : Vector F p.d) (e k : ℕ) (r : Power.Result p.d)
    (prefixValue : represent p r.value.get = represent p x.get ^ (e / 2^k)) :
    represent p (Power.loop x e k r).value.get = represent p x.get ^ e := by
  induction k generalizing r with
  | zero => simpa only [Power.loop,pow_zero,Nat.div_one] using prefixValue
  | succ k ih =>
    rw [Power.loop]
    apply ih
    rw [step_value,prefixValue,←pow_add,←pow_add,bit_step]

theorem power_value (p : Profile) (x : Vector F p.d) (e : ℕ) :
    represent p (Power.power x e).get = represent p x.get ^ e := by
  unfold Power.power Power.execute
  split
  · next eq =>
    subst e
    have h : (Vector.ofFn (Poly.one : Poly q p.d)).get = Poly.one := funext (get_ofFn _)
    dsimp only
    rw [h,unit_value,pow_zero]
  · next ne =>
    apply loop_value
    rw [leading ne,pow_one]

theorem degree_eq (p : Profile) : p.d / 16 = factorSize p := by
  rw [dimension,Nat.mul_div_cancel_left _ (by decide)]

theorem exponent_eq (p : Profile) : Power.exponent p + 1 + 1 = q^(factorSize p) := by
  have h : 2 ≤ q^(factorSize p) := by
    have one : 1 ≤ factorSize p := by cases p <;> decide
    exact (show 2 ≤ q^1 by decide).trans (Nat.pow_le_pow_right (by decide) one)
  rw [Power.exponent,degree_eq,Nat.add_assoc,Nat.sub_add_cancel h]

theorem extra (p : Profile) (x : Vector F p.d) :
    Poly.mul x.get (Poly.mul (Power.inverse p x).get x.get) = x.get := by
  apply faithful p
  rw [represent_mul,represent_mul,Power.inverse,power_value,←pow_succ,←pow_succ',
    exponent_eq,fixed]

theorem invert (p : Profile) (d e : Digest64) (different : slot p d ≠ slot p e) :
    Poly.mul (Power.inverse p (Power.delta p d e)).get (Power.delta p d e).get = Poly.one := by
  obtain ⟨a,ne,small,residue⟩ := shell_difference p d e different
  let x := Power.delta p d e
  let y := Poly.mul (Power.inverse p x).get x.get
  have lifts : (fun i => (a i : K)) = vec x.get := by
    funext i
    rw [vec,show x = Coordinate.sub _ _ from rfl,Coordinate.sub_get]
    exact residue i
  have eq : shift (fun i => (a i : K)) *ᵥ (vec y - vec Poly.one) = 0 := by
    rw [lifts,Matrix.mulVec_sub,←mul,←mul,Poly.mul_one]
    exact sub_eq_zero.mpr (congrArg vec (extra p x))
  have out : vec y = vec Poly.one := sub_eq_zero.mp (cancel p ne small eq)
  exact out

theorem invert_embedded (p : Profile) (d e : Digest64) (different : slot p d ≠ slot p e)
    (h : ℕ) (hh : 0 < h) :
    Poly.mul (Poly.embed h (Power.inverse p (Power.delta p d e)).get)
      (Poly.embed h (Power.delta p d e).get) = Poly.one := by
  rw [←Poly.embed_mul hh,invert p d e different,Poly.embed_one hh]

end Cryptix.CertiAkita.Separation.Shell
