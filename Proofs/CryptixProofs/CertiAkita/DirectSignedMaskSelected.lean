import CryptixProofs.CertiAkita.DirectSignedMaskView
import CryptixProofs.CertiAkita.QuadLane

/-!
# Cost of predicting one direct signed lane

The verifier records the selected physical query after measurement.
Injectivity of the framed direct address leaves at most one prescribed
shell per query key. The compressed database estimate therefore has
the same price as the single-lane bound, without a width factor.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.SignedMask

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open DigitCheck (Edge)
open QuadShell (Challenge)
open Qrom (Prover probability xor)
open scoped Classical

open Cryptix.CertiFRI.Oracle (FractionLE OracleComp)

def mark (e : Edge) (target : Target) (z : Space) (y : Digest64) : Prop :=
  ∃ d i, addr e d i = z ∧ QuadShell.draw y = target d i

theorem mark_rate (e : Edge) (target : Target) (z : Space) :
    FractionLE (mark e target z) Extract.loss := by
  by_cases found : ∃ d i, addr e d i = z
  · obtain ⟨d,i,rfl⟩ := found
    apply (QuadShell.draw_rate (target d i)).mono_left
    rintro y ⟨d',i',eq,hit⟩
    obtain ⟨rfl,rfl⟩ := addr_injective eq
    exact hit
  · apply (FractionLE.false.mono_right Extract.loss_pos.le).mono_left
    rintro y ⟨d,i,eq,_⟩
    exact found ⟨d,i,eq⟩

theorem mark_progress (e : Edge) (target : Target) (n : ℕ) :
    Qrom.Progress (Qrom.contains (mark e target)) n Extract.loss where
  nonneg := Extract.loss_pos.le
  empty := by
    rintro ⟨z,y,read,_⟩
    cases read
  mono := by
    rintro D D' grow ⟨z,y,read,hit⟩
    exact ⟨z,y,grow z y read,hit⟩
  step := by
    intro D z _ _ clean
    apply (mark_rate e target z).mono_left
    rintro y ⟨key,value,read,hit⟩
    by_cases eq : key = z
    · subst key
      rw [Function.update_self,Option.some.injEq] at read
      subst value
      exact hit
    · rw [Function.update_of_ne eq] at read
      exact (clean ⟨key,value,read,hit⟩).elim

variable {W : Type} [Fintype W]

theorem selected_bound (e : Edge) (target : Target) (seed : W → Digest64)
    (index : W → Fin 1024) (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      draw e H (seed w) (index w) = target (seed w) (index w)) ≤ QuadLane.price Q := by
  let key := fun w => addr e (seed w) (index w)
  let check : W → OracleComp (fun _ : Space => Digest64) Digest64 :=
    fun w => OracleComp.query (key w)
  let P := fun w H => draw e H (seed w) (index w) = target (seed w) (index w)
  have witness : Qrom.witnesses check P (Qrom.contains (mark e target)) := by
    intro w H hit D seen
    exact ⟨key w,H (key w),seen _ _ (List.mem_cons_self ..),seed w,index w,rfl,hit⟩
  have cost (w : W) : (check w).QueryBound 1 := OracleComp.queryBound_query _
  have bound := Qrom.database_bound check P C xor (addr e default 0) Digest64.zero
    Qrom.xor_blank Q 1 cost witness (mark_progress e target _)
  rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_one,mul_one,Nat.cast_ofNat] at bound
  exact bound

end Cryptix.CertiAkita.Direct.SignedMask
