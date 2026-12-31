import CryptixProofs.CertiAkita.V7PhysicalState
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Every possible starting word of a physical v7 field draw

A draw may begin partway through a buffer. Forty-one consecutive
512-bit responses contain the next 320 words for any of the eight
starting offsets. This file establishes the uniform projection for
a fixed starting point. The physical counter uses UInt64 addition.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open Program (avg avg_prod avg_const)

def position (j : Fin 8) (k : Fin 320) : Fin (41*8) :=
  ⟨j.val+k.val,by omega⟩

theorem position_injective (j : Fin 8) : Function.Injective (position j) := by
  intro a b eq
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

def gather (j : Fin 8) (v : Fin 41 → Digest64) : V7Sample.Tape 320 :=
  fun k => V7Sample.words v (position j k)

theorem gather_balanced (j : Fin 8) : Balanced (gather j) :=
  (Balanced.precomp_injective (position_injective j)).comp
    (Balanced.of_equiv (V7Sample.unpack 41))

theorem gather_average (j : Fin 8) (test : V7Sample.Tape 320 → ℝ) :
    avg (fun v => test (gather j v)) = avg test := by
  obtain ⟨R,_,e,project⟩ := gather_balanced j
  have : Nonempty R := ⟨(e (fun _ => default)).2⟩
  have move : avg (fun v => test (gather j v)) =
      avg (fun u : V7Sample.Tape 320 × R => test u.1) := by
    unfold avg
    rw [Fintype.card_congr e,← Equiv.sum_comp e]
    simp only [project]
  rw [move,avg_prod]
  simp only [avg_const]

def window (H : Hash) (r : UInt64) (d : Digest64) (i : UInt64) (j : Fin 8) :
    V7Sample.Tape 320 :=
  gather j (fun t => H (.squeeze r d (i+t.val.toUInt64)))

def Exhausted (H : Hash) :=
  ∃ (r : UInt64) (d : Digest64) (i : UInt64) (j : Fin 8),
    V7Sample.ext 64 (window H r d i j) = none

theorem window_word (H : Hash) (r : UInt64) (d : Digest64) (i : UInt64)
    (j : Fin 8) (k : Fin 320) :
    window H r d i j k =
      (digest64Words (H (.squeeze r d (i + ((j.val+k.val)/8).toUInt64)))).getD
        ((j.val+k.val)%8) 0 := rfl

end Cryptix.CertiAkita.V7.Physical
