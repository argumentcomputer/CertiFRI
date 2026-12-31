import Cryptix.CertiAkita.AirWorkRoot
import CryptixProofs.CertiAkita.AirWorkHonest
import CryptixProofs.CertiAkita.AirWorkSecurity
import CryptixProofs.CertiAkita.DisclosureBound
import CryptixProofs.CertiAkita.QuadraticRootFold

/-!
# One derived request from the higher-work AIR to the quadratic root

A successful opening authenticates the disclosed scalar and the two
carrier equations using the same packed response, for any choice of
eight challenges. These identities on honest reconstructed digits
do not check an undisclosed response or assign it a probability.
-/

namespace Cryptix.CertiAkita.OuterAir.WorkRoot

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)

variable {ctx : Context} {s : Disclosure.Setup} {t : Grid} {cm : Commitment}
  {b : ByteArray} {H : Oracle 9}

theorem generate_accepts {tries : ℕ} {r : Request} (small : Disclosure.Small t)
    (pad : padded t = true)
    (gen : Work.generate? 9 tries ctx (commit s t) (asTrace t) = some (b,r)) :
    ∃ p : QuadraticRoot.Point, p.coords = r.point ∧
      verifyWith Work.challenge s ctx (commit s t) (pack s t b p) = true := by
  obtain ⟨run,width,len,value⟩ := Work.generate_checked gen
  let p : QuadraticRoot.Point := ⟨r.point,len⟩
  obtain ⟨sz,body,start,tail⟩ := layout s t b p width
  refine ⟨p,rfl,(verify_iff ..).mpr ⟨sz,r,t,?_,?_,pad,?_,rfl⟩⟩
  · rw [start]; exact run
  · rw [body,Disclosure.recover_iff,Disclosure.openingBytes,
      ByteArray.extract_append_eq_right width.symm ByteArray.size_append]
    exact ⟨by rw [ByteArray.size_append,width,Disclosure.encode_size],small,rfl⟩
  · rw [tail]
    exact (QuadraticRoot.request_iff run s t _).mpr ⟨value,rfl⟩

/-- Algebraic characterization on every accepted input, including
adversarial payloads. The challenges are common to both carrier rows. -/
theorem accepted_rows (ok : verifyWith H s ctx cm b = true) :
    ∃ r g, requestWith H ctx cm (pre b) = some r ∧
      Disclosure.recover? (core b) = some g ∧ cm = commit s g ∧
      ∃ p : QuadraticRoot.Point, r.point = p.coords ∧
      payload b = QuadraticRoot.encode (QuadraticRoot.opening s g p) ∧
      ∀ c : Fin 8 → Poly q 64,
        QuadraticRoot.Rows (Poly.read s.get) cm r (payload b) c p
          (QuadraticRoot.slices s g) (QuadraticRoot.digits (QuadraticRoot.partials g p))
          (fun j => ((packedResponse g c).get j).get) := by
  obtain ⟨_,r,g,run,read,_,passed,eq⟩ := (verify_iff ..).mp ok
  subst cm
  exact ⟨r,g,run,read,rfl,⟨_,request_length run⟩,rfl,
    ((QuadraticRoot.request_iff run s g _).mp passed).2,
    fun c => (QuadraticRoot.request_rows_iff s g run (payload b) c).mp passed⟩

/-- The scalar check on the decomposed quadratic message implies the
original opening check, without asking the oracle again. -/
theorem core_pass (ok : verifyWith H s ctx cm b = true) :
    Disclosure.verifyWith H s ctx cm (core b) = true := by
  obtain ⟨_,r,g,run,read,pad,passed,eq⟩ := (verify_iff ..).mp ok
  obtain ⟨sz,dec⟩ := (Disclosure.recover_iff ..).mp read
  rw [Disclosure.verifyWith,ite_eq_right (by simp [sz]),OuterAir.verify_iff]
  exact ⟨r,run,(Disclosure.check_iff ..).mpr ⟨request_length run,g,
    (Disclosure.decode_iff ..).mpr dec,pad,eq,((QuadraticRoot.request_iff run s g _).mp passed).1⟩⟩

def modeled (raw : Oracle 9) (b : ByteArray) : Bool :=
  if b.size != size then false
  else (setup? seed).any fun s =>
    verifyWith (Work.coins raw) s Example.context Example.commitment b

theorem modeled_blake (b : ByteArray) : modeled Work.raw b = verify b := rfl

noncomputable section
open scoped Classical

variable {W : Type} [Fintype W] (s : Disclosure.Setup) (ctx : Context) (g : Grid)
  (input : W → ByteArray) (A : Qrom.Prover (Key 9) Digest64 W) (Q : ℕ)

def accepted (w : W) (raw : Oracle 9) :=
  verifyWith (Work.coins raw) s ctx (commit s g) (input w) = true

/-- Unconditional reduction to concrete accepted layer events. The
failure event also charges a distinct but internally valid native grid. -/
theorem layer_reduction :
    Qrom.probability A Qrom.xor Q (fun w H => accepted s ctx g input w H ∧
      ¬Disclosure.Extracted s ctx g (core (input w))) ≤
      Disclosure.layers A Q s g (fun w => core (input w)) (accepted s ctx g input) +
      AirBudget.amount (AirBudget.strengthened.information Q) := by
  rw [← Disclosure.layer_partition]
  have err := Work.prefix_bound ctx (commit s g) (asTrace g) (fun w => pre (input w)) A Q
  refine le_trans ?_ (add_le_add le_rfl err)
  apply Qrom.probability_split
  rintro w H ⟨ok,bad⟩
  exact (Disclosure.recovered_or_miss s ctx g _ _ (core_pass ok) bad).imp_left
    (fun h => ⟨ok,h⟩)

theorem checked_recovery (limits : Disclosure.Limits)
    (ok : AirBudget.strengthened.check Q limits.total = true)
    (pin : Example.pin? = some s)
    (paid : Disclosure.Within A Q s (grid Example.rows) (fun w => core (input w)) limits) :
    Qrom.probability A Qrom.xor Q (fun w H =>
      modeled H (input w) = true ∧ ¬Disclosure.Extracted s Example.context
        (grid Example.rows) (core (input w))) ≤ (((Q+84 : ℕ) : ℝ) / 2^128)^2 ∧
    (((Q+84 : ℕ) : ℝ) / 2^128)^2 ≤ 1 / 2^128 := by
  obtain ⟨hs,he⟩ := (Example.pin_iff _).mp pin
  have bound := layer_reduction s Example.context (grid Example.rows) input A Q
  have covered := Disclosure.bound_layers A Q s (grid Example.rows) (fun w => core (input w))
    (accepted s Example.context (grid Example.rows) input) limits paid
  refine ⟨le_trans ?_ (bound.trans ((add_le_add covered le_rfl).trans
    (AirBudget.strengthened.checked ok))), AirBudget.strengthened.useful ok⟩
  apply Disclosure.monotone
  rintro w H ⟨pass,bad⟩
  rw [modeled,hs] at pass
  split at pass
  · contradiction
  · refine ⟨?_,bad⟩
    rw [accepted,he]
    exact pass

end
end Cryptix.CertiAkita.OuterAir.WorkRoot
