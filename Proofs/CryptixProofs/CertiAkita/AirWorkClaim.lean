import CryptixProofs.CertiAkita.AirWorkRoot

/-!
# Byte acceptance and the conditional security statement

The first conjunct of the client theorem is about the bytes supplied
at this invocation. The second is a theorem about fresh experiments.
It retains all four quantitative premises as well as the reference pin.
It is a Lean theorem, separate from the original Route D artifact.
-/

namespace Cryptix.CertiAkita.OuterAir.WorkRoot

open Fp128
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

theorem append_core (b : ByteArray) (sz : b.size = size) :
    core b ++ payload b = b := by
  have h : Disclosure.frameSize ≤ b.size := sz ▸ Nat.le_add_right _ _
  rw [core,payload,ByteArray.extract_append_extract,
    Nat.min_eq_left (Nat.zero_le _),Nat.max_eq_right h,ByteArray.extract_zero_size]

theorem append_grid (b : ByteArray) (g : Grid)
    (read : Disclosure.recover? (core b) = some g) :
    pre b ++ Disclosure.encode g = core b := by
  have ⟨len,_,enc⟩ := (Disclosure.recover_iff ..).mp read
  have h : byteSize 9 ≤ (core b).size := by rw [len]; exact Nat.le_add_right _ _
  rw [pre,enc,Disclosure.prefixBytes,Disclosure.openingBytes,ByteArray.extract_append_extract,
    Nat.min_eq_left (Nat.zero_le _),Nat.max_eq_right h,ByteArray.extract_zero_size]

/-- Every accepted frame is canonically reconstructed from the parsed
prefix, unique decoded grid and derived quadratic point. -/
def Canonical (b : ByteArray) : Prop :=
  b.size = 44620 ∧
  ∃ s a r g, ∃ (point : QuadraticRoot.Point), setup? seed = some s ∧
    parse? 9 (pre b) = some a ∧
    Work.request? 9 Example.context Example.commitment (pre b) = some r ∧
    point.coords = r.point ∧ Disclosure.recover? (core b) = some g ∧ padded g = true ∧
    commit s g = Example.commitment ∧
    r.value = eval r.point (packed 9 (asTrace g)) ∧ b = pack s g a.encode point

theorem canonical (b : ByteArray) (ok : verify b = true) : Canonical b := by
  obtain ⟨sz,s,r,g,hs,run,read,pad,check,eq⟩ := accepts b ok
  obtain ⟨_,_,a,_,parsed,_⟩ := request_shape run
  have prefixEq := ((parse_iff ..).mp parsed).2.2.2.2
  obtain ⟨val,bytes⟩ := (QuadraticRoot.request_iff run s g _).mp check
  refine ⟨sz,s,a,r,g,⟨_,request_length run⟩,hs,parsed,run,rfl,read,pad,eq,val,?_⟩
  rw [pack,← prefixEq,append_grid b g read,← bytes,append_core b sz]

def ConditionalRecovery : Prop :=
  ∀ (W : Type) [Fintype W] (input : W → ByteArray) (A : Qrom.Prover (Key 9) Digest64 W)
    (Q : ℕ) (s : Disclosure.Setup) (l : Disclosure.Limits),
    AirBudget.strengthened.check Q l.total = true →
    Example.pin? = some s →
    Disclosure.Within A Q s (grid Example.rows) (fun w => core (input w)) l →
    Qrom.probability A Qrom.xor Q (fun w H => modeled H (input w) = true ∧
      ¬Disclosure.Extracted s Example.context (grid Example.rows) (core (input w))) ≤
        (((Q+84 : ℕ) : ℝ) / 2^128)^2 ∧
      (((Q+84 : ℕ) : ℝ) / 2^128)^2 ≤ 1 / 2^128

theorem security : ConditionalRecovery := by
  intro W _ input A Q s l
  exact checked_recovery s input A Q l

/-- The client supplies only bytes and evidence of successful execution.
The conditional assumptions are visible in the quantified conclusion. -/
theorem accepts_and_bound (b : ByteArray) (ok : verify b = true) :
    Canonical b ∧ modeled Work.raw b = true ∧ ConditionalRecovery :=
  ⟨canonical b ok, (modeled_blake b).trans ok, security⟩

end Cryptix.CertiAkita.OuterAir.WorkRoot
