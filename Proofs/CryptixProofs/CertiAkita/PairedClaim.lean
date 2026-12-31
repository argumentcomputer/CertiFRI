import CryptixProofs.CertiAkita.PairedStandard

/-!
# Client statement for compact paired verification

A checked return value is a deterministic fact about one input. The
quantified bound is about fresh oracle experiments. The commitment
pin and the computational premise are explicit in the latter.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned

open Fp128
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

theorem finish_compact {s : Setup} {pre b : ByteArray} {r : Request} {limit tries : ℕ}
    (pin : Example.pin? = some s)
    (gen : Work.generate? 9 tries Example.context Example.commitment
      (asTrace (grid Example.rows)) = some (pre,r))
    (done : finish? s Example.commitment (grid Example.rows) pre r limit = some b) :
    verify b = true ∧ b.size ≤ 97215 := by
  obtain ⟨setup,cm⟩ := (Example.pin_iff s).mp pin
  rw [← cm] at gen done
  obtain ⟨_,width,len,_⟩ := Work.generate_checked gen
  let p : QuadraticRoot.Point := ⟨r.point,len⟩
  obtain ⟨nonce,_,small,eq⟩ := (finish_iff _ _ _ _ len _ _).mp done
  let o := honestPacket s (grid Example.rows) pre r p nonce
  let h := answers blake (honestStatement s (grid Example.rows) r p,nonce)
  have fit : Fits o := ⟨width,
    QuadraticResponse.response_bound _ (left h) (valid _),
    QuadraticResponse.response_bound _ (right h) (valid _),small⟩
  have short := (compact_iff b).mpr
    ⟨o,(decode_iff b o).mpr ⟨fit,eq⟩,reference_compact p⟩
  have run := finish_checked gen done
  have bound : b.size ≤ 97215 := eq ▸ reference_size s r p nonce width
  rw [cm] at run
  refine ⟨?_,bound⟩
  rw [verify,short,Bool.true_and,Paired.verify,ite_eq_right (by omega),setup]
  exact run

def Canonical (b : ByteArray) : Prop :=
  b.size < 100000 ∧ ∃ (s : Setup) (o : Proof) (r : Request) (p : QuadraticRoot.Point),
    setup? seed = some s ∧ Fits o ∧ encode o = b ∧ FirstFold.compact o.first.partials = true ∧
    Work.request? 9 Example.context Example.commitment o.pre = some r ∧ r.point = p.coords ∧
    let h := answers blake (ticket Example.commitment r p o)
    work (h 16) = true ∧
    FirstFold.Equations s Example.commitment r p o.first (left h) ∧
    FirstFold.Equations s Example.commitment r p (again o.first o.second) (right h)

theorem canonical (b : ByteArray) (ok : verify b = true) : Canonical b := by
  obtain ⟨size,s,o,r,p,hs,fit,enc,short,run,pt,check⟩ := accepts b ok
  obtain ⟨work,a,c⟩ := (at_iff ..).mp check
  exact ⟨size,s,o,r,p,hs,fit,enc,short,run,pt,work,
    (FirstFold.rows_iff ..).mp a,(FirstFold.rows_iff ..).mp c⟩

def Security : Prop :=
  ∀ (W : Type) [Fintype W] (packet : W → ByteArray)
    (A : Qrom.Prover Domain Digest64 W) (Q : ℕ) (s : Setup),
    Example.pin? = some s →
      Qrom.probability A Qrom.xor Q (bad packet s) ≤
        Qrom.probability A Qrom.xor Q (binding packet s) + 21/256 * target Q ∧
      (Q+101 ≤ 2^64 →
        Qrom.probability A Qrom.xor Q (binding packet s) ≤ 235/256 * target Q →
        Qrom.probability A Qrom.xor Q (bad packet s) ≤ target Q ∧ target Q ≤ 1/2^128)

theorem security : Security := by
  intro W _ packet A Q s pin
  exact ⟨standard_reduction packet A Q pin, standard_conditional packet A Q pin⟩

theorem accepts_and_bound (b : ByteArray) (ok : verify b = true) :
    Canonical b ∧ (program b).run concrete = true ∧ Security :=
  ⟨canonical b ok,(executable b).trans ok,security⟩

end Cryptix.CertiAkita.OuterAir.Paired.Pinned
