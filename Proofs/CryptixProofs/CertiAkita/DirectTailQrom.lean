import CryptixProofs.CertiAkita.DirectTailSound
import CryptixProofs.CertiAkita.DirectTailProgramRun

/-!
# Adaptive tail product bound

The signed polynomials, recovered cells and packet selection can use
everything outside the new product personalization. The register is
indexed only by the new commitment. Bounds for obtaining that register
or authenticating its evaluation are separate obligations.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical


def region (z : Space) := z.personal = tag

structure Request where
  h : Header
  proof : ByteArray

def execute (s : Array F) (ch : Lanes) : Option Request → Program Pending
  | none => .pure none
  | some z => program z.h s (ch z.h) z.proof

def Loss (a : Profile) (s : Array F) (ch : Lanes) (V : Register)
    (o : Option Request) (H : Hash) :=
  ∃ z p, o = some z ∧ header? a z.h.prev z.h.bytes = some z.h ∧
    (program z.h s (ch z.h) z.proof).run H = some p ∧ Opened (V p.cm) p ∧
    ¬Sum.Holds z.h s (ch z.h) (V z.h.next)

theorem cost_execute (s : Array F) (ch : Lanes) (o : Option Request) :
    (execute s ch o).QueryBound 23 := by
  cases o with
  | none => trivial
  | some z => exact cost ..

theorem locate {a : Profile} {s : Array F} {ch : Lanes} {V : Register} {H : Hash}
    {o : Option Request} (bad : Loss a s ch V o H) :
    ∃ z d, (z,d) ∈ trace H (execute s ch o) ∧ marked a s ch V z d := by
  obtain ⟨z,p,rfl,canon,yes,ok,wrong⟩ := bad
  by_contra none
  exact wrong (clean_pass (V:=V) canon (fun q d mem hit => none ⟨q,d,mem,hit⟩) yes ok)

theorem localized (a : Profile) (s : Array F) (ch : Lanes) (V : Register)
    (o : Option Request) : OracleSplit.Based region (Loss a s ch V o) := by
  intro H G
  have same (z : Request) :
      (program z.h s (ch z.h) z.proof).run (join region H G) =
      (program z.h s (ch z.h) z.proof).run H :=
    program_local (fun _ hit => ite_eq_left (show region _ from hit)) _ _ _ _
  simp only [Loss,same]

def price (Q : ℕ) := 16 * ((Q+24 : ℕ) : ℝ)^2 * (1893/2^280) + 46/2^512

theorem price_le (Q : ℕ) :
    price Q ≤ (1/512) * (((Q+81 : ℕ) : ℝ)/2^128)^2 := by
  apply le_trans _ (Product.price_le Q)
  unfold price Product.price
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _) (by positivity))
    (by positivity)) (div_le_div_of_nonneg_right (by norm_num) (by positivity))

private def blank : Space := ⟨tag,.empty,rfl,by decide⟩

variable {W : Type} [Fintype W]

theorem bound (a : Profile) (s : Array F) (ch : Lanes) (V : Register)
    (select : W → Option Request) (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w => Loss a s ch V (select w)) ≤ price Q := by
  have h := Qrom.trace_bound (fun w => execute s ch (select w)) (marked a s ch V)
    (rate a s ch V) (by positivity) A xor blank Digest64.zero Qrom.xor_blank Q 23
    (fun w => Loss a s ch V (select w)) (fun _ => cost_execute ..) (fun _ _ => locate)
  rw [Qrom.digest_card] at h
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*23 = 46 by norm_num] using h

theorem joint (a : Profile) (s : Array F) (ch : Hash → Lanes) (V : Hash → Register)
    (select : Hash → W → Option Request) (A : Prover Space Digest64 W) (Q : ℕ) :
    probability A xor Q (fun w H =>
      let G := hide region H
      Loss a s (ch G) (V G) (select G w) H) ≤ price Q :=
  OracleSplit.lift region (fun G => Loss a s (ch G) (V G))
    (fun G => localized a s (ch G) (V G)) Q (price Q)
    (fun G sel C => bound a s (ch G) (V G) sel C Q) id select A

end Cryptix.CertiAkita.Direct.Tail.Replay
