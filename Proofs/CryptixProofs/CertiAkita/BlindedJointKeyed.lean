import CryptixProofs.CertiAkita.BlindedJoint
import CryptixProofs.CertiAkita.BlindedKeyed

/-!
# A complete salt-table test for the M22 algebraic experiment

The distinguishing advantage of this specific test on keyed and
uniform salt tables is kept explicit. All other costs here are
information-theoretic. The public coins are independent uniform field
elements. The observer queries the same oracle as the tree computation
after receiving the report.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Joint

open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Zk Cryptix.CertiFRI.P3
  Cryptix.CertiWHIR.Qrom Observer

variable {I J W A B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype W] {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
  (packing : I ⊕ J ≃ Fin (2^24))
  (view : Output A I J B) (obs : B → Strategy WhirQromX W WhirQromY)
  (aux : B → Aux WhirQromX W) (q : B → ℕ)
  (f : Ω → A) (rows : Ω → I → Leaf.Payload)

def tableTest := Keyed.observe packing (test view obs aux q f rows)

def keyed := avg fun k => tableTest packing view obs aux q f rows (Keyed.derive k)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem bounded [Nonempty Ω] : Keyed.Bounded (tableTest packing view obs aux q f rows) :=
  Keyed.bounded packing _ (test_bounds view obs aux q f rows)

theorem reduction [Fintype A] [Nonempty Ω] [Nonempty Ω'] (g : Ω' → A)
    (queries : ∀ b, q b ≤ 2^64)
    (safe : ∀ r shown, Leaf.Off (rows r) shown (view (f r) shown)) :
    |keyed packing view obs aux q f rows - simulated view obs aux q g| ≤
      Keyed.prfGap (tableTest packing view obs aux q f rows) + (Leaf.rate + tvDist f g) := by
  have size : Fintype.card I + Fintype.card J ≤ 2^24 := by
    rw [←Fintype.card_sum,Fintype.card_congr packing,Fintype.card_fin]
  exact Keyed.reduce packing _ (compare view obs aux q f rows g size queries safe)

variable {k : ℕ} {R U : Type} [Fintype R] [Fintype U] [Nonempty U] [Fintype A]
  {point targets : Array GoldilocksExt5} {polys : Columns} {xs : Fin k → GoldilocksField}
  (h : honest point targets polys) (hk : k ≤ sampleCap)
  (inj : Function.Injective xs) (nz : ∀ i, xs i ≠ 0)
  (rest : Downstream R) (wrap : Public k R → U → A)

abbrev Coins (U : Type) := (Fp5Model × Fp5Model × Columns × Full) × U

def actual (point : Array GoldilocksExt5) (polys : Columns) (xs : Fin k → GoldilocksField)
    (rest : Downstream R) (wrap : Public k R → U → A) :=
  wrapped wrap (tagged fun γ => tagged (real point polys xs rest γ))

def ideal (point targets : Array GoldilocksExt5) (xs : Fin k → GoldilocksField)
    (rest : Downstream R) (wrap : Public k R → U → A) :=
  wrapped wrap (tagged fun γ => tagged (sim point targets xs rest γ))

include h hk inj nz in
theorem m22 (payload : Coins U → I → Leaf.Payload)
    (queries : ∀ b, q b ≤ 2^64)
    (safe : ∀ r shown, Leaf.Off (payload r) shown
      (view (actual point polys xs rest wrap r) shown)) :
    let a := actual point polys xs rest wrap
    let b := ideal point targets xs rest wrap
    let t := tableTest packing view obs aux q a payload
    Keyed.Bounded t ∧
    |keyed packing view obs aux q a payload - simulated view obs aux q b| ≤
      Keyed.prfGap t + (Leaf.rate + 1/(2:ℝ)^319) := by
  intro a b t
  exact ⟨bounded packing view obs aux q a payload,
    (reduction packing view obs aux q a payload b queries safe).trans
      (add_le_add le_rfl (add_le_add le_rfl (wrapped_uniform h hk inj nz rest wrap)))⟩

end Cryptix.CertiAkita.BlindedHop.Joint
