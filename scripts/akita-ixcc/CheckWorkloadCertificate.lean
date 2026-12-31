import CheckWorkloadTest

/-! Concrete upper endpoints for the full tagged comparison charge. -/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct.Workload

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Ix.Cert.MultiStark.V7PureVerifier (decodeV7Key)
open Ix.Cert.MultiStark.StarkKey (sampleValidV7FullVk)
open V7Key (fixtureBounds)

/-- A workload certificate is intentionally independent of the
manifest and the missing proof bodies. It includes both numerical
admission checks, successful preamble parsing, nonzero v7 workload
and exact permitted and first excluded prover budgets. -/
def Certified (vk : ByteArray) (queries calls room : ℕ) : Prop :=
  ∃ k, decodeV7Key vk = some k ∧ k.sys.fri.numQueries = queries ∧
    Profile.prepared k.sys fixtureBounds = true ∧
    FixedKey.check (Profile.capped k.sys) fixtureBounds = true ∧
    (∀ r, Admission.permits (.raw r) fixtureBounds vk preamble = true) ∧
    0 < Checked.usage k.sys fixtureBounds ∧ Checked.usage k.sys fixtureBounds = calls ∧
    2^63 ≤ room ∧ Combined.total k.sys fixtureBounds room = 2^64 ∧
    Combined.total k.sys fixtureBounds (room + 1) = 2^64 + 1

theorem certify {vk : ByteArray} {q workload room : ℕ}
    (ok : fixture vk fixtureBounds q = true) (bill : workload = 76 + 6984*q)
    (available : room + workload + 101 = 2^64) :
    Certified vk q workload room := by
  obtain ⟨k,key,ok⟩ := (Option.any_eq_true ..).mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨queries,fixed⟩,pre⟩ := ok
  have prepared : Profile.prepared k.sys fixtureBounds = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1).2
  have single : fixtureBounds.shards = 1 := rfl
  have cost : Checked.usage k.sys fixtureBounds = workload := by
    rw [usage,single,one_mul,queries,bill]
  have endpoint : Workload.available k.sys fixtureBounds = room := by
    rw [Workload.available,cost];omega
  have both := sharp key single
  rw [endpoint] at both
  have roomBound := one_room key single
  rw [endpoint] at roomBound
  exact ⟨k,key,queries,prepared,fixed,
    fun _ => (Admission.permits_iff ..).mpr ⟨preamble,k,rfl,key,fixed,pre⟩,
    (one_limit key single).1,cost,roomBound,both⟩

theorem inner_positive :
    Certified sampleValidV7FullVk 187 1306084 18446744073708245431 :=
  certify inner_ready rfl rfl

theorem wide_positive :
    Certified wideKey 142 991804 18446744073708559711 :=
  certify wide_ready rfl rfl

theorem ep_positive :
    Certified epKey 136 949900 18446744073708601615 :=
  certify ep_ready rfl rfl

theorem loose_impossible :
    ∃ k, decodeV7Key sampleValidV7FullVk = some k ∧
      FixedKey.check (Profile.capped k.sys) loose = true ∧
      (∀ r, Admission.permits (.raw r) loose sampleValidV7FullVk preamble = true) ∧
      ∀ Q, 2^64 < Combined.total k.sys loose Q := by
  obtain ⟨k,key,ok⟩ := (Option.any_eq_true ..).mp loose_ready
  simp only [Bool.and_eq_true] at ok
  exact ⟨k,key,ok.1.2,fun _ =>
    (Admission.permits_iff ..).mpr ⟨preamble,k,rfl,key,ok.1.2,ok.2⟩,
    oversized k.sys (b := loose) le_rfl⟩

end Ix.Cert.Akita.Binding.Direct.Workload
