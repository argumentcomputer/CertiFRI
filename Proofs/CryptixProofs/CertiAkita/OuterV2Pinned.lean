import CryptixProofs.CertiAkita.OuterV2Claim
import CryptixProofs.CertiAkita.OuterV2Security

/-!
# Adaptive soundness of the pinned 32-group byte verifier

An arbitrary prover chooses the value, denominator and all three layer
packets after its quantum queries. In this example the leaf table and
its bus challenges are public constants. The final equality is checked
directly, which discharges the opening error without an extra assumption.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterGkr.V2.Pinned

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

def header := (Ext.embed 6).encode ++ honestDen.encode

private def readContext (bs : ByteArray) := ctx ((Ext.read? bs 0).getD 0)

private theorem event (bs : ByteArray) (H : Oracle) (h : verifyWith H bs = true)
    (bad : bs.extract 0 64 ≠ header) :
    Miss (fun _ => leaves (ctx 0) groups) (readContext bs) 5 (body bs) H := by
  obtain ⟨size,v,hv,valid⟩ := acceptsWith h
  have read : Ext.read? bs 0 = some v := (Ext.read_iff ..).mpr hv
  rw [readContext, read, Option.getD_some]
  refine table_miss (groups := groups) rfl valid ?_
  rintro ⟨den,hd,ok⟩
  obtain ⟨rfl,rfl⟩ := (table_iff ..).mp ok
  have denBytes := (Ext.read_iff ..).mp hd
  rw [body, ByteArray.extract_extract, size, Nat.zero_add, Nat.add_zero,
    show min (32 + 32) 1392 = 64 by decide] at denBytes
  apply bad
  rw [ByteArray.extract_eq_extract_append_extract 32 (by decide) (by decide),
    hv,denBytes,header]

theorem cost :
    queries 5 = 12 ∧ byteSize 5 = 1360 ∧ queries 24 = 168 ∧ byteSize 24 = 24896 := by
  decide +kernel

variable {W : Type} [Fintype W] (stdin : W → ByteArray)
  (A : Qrom.Prover Key Digest64 W) (Q : ℕ)

/-- The first 64 bytes encode the public value and exact root denominator.
The extra 13 charged queries comprise the final quantum unitary and
twelve classical challenge calls. -/
theorem false_header_128 :
    Qrom.probability A Qrom.xor Q
      (fun w H => verifyWith H (stdin w) = true ∧ (stdin w).extract 0 64 ≠ header) ≤
      (((Q+13 : ℕ) : ℝ) / 2^128)^2 / 32 := by
  refine le_trans (event_bound (fun _ => leaves (ctx 0) groups) 5
    (fun w => readContext (stdin w)) (fun w => body (stdin w)) A Q _ ?_) ?_
  · exact fun w H h => event (stdin w) H h.1 h.2
  · exact OuterRound.stage_budget Q (queries 5)

theorem false_header_64 (limit : Q + 13 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q
      (fun w H => verifyWith H (stdin w) = true ∧ (stdin w).extract 0 64 ≠ header) ≤
      1 / 2^133 := by
  have h : ((Q+13 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast limit
  refine (false_header_128 stdin A Q).trans ?_
  calc
    _ ≤ ((2:ℝ)^64 / 2^128)^2 / 32 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.OuterGkr.V2.Pinned
