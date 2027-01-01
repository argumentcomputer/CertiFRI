import CryptixProofs.CertiAkita.QuadSetupEntry

/-!
# Setup certificates for arbitrary positive lengths up to 2^24

The same input and requested count admit at most one output.
The true SHAKE256 stream supplies all candidate bytes, so the only
failure for an in-range length is exhaustion of a page's rejection
budget. A longer successful matrix fixes every shorter prefix.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


def skipped (n i : Nat) :=
  rejections (stream Sha3.shake256 i (width n i)) (width n i)

theorem complete_iff (n : Nat) :
    Complete Sha3.shake256 n ↔
      n ≤ capacity ∧ ∀ i, i < pages n → skipped n i ≤ 64 := by
  constructor
  · rintro ⟨cap,ready⟩
    exact ⟨cap,fun i live => (budget_iff ..).mp (ready i live).2.2.2⟩
  · rintro ⟨cap,valid⟩
    exact ⟨cap,fun i live => ⟨page_index cap live,width_le n i,shake_size _ _,
      (budget_iff ..).mpr (valid i live)⟩⟩

theorem derive_iff (n : Nat) (out : Array F) :
    derive? n = some out ↔
      (n ≤ capacity ∧ ∀ i, i < pages n → skipped n i ≤ 64) ∧
      out.toList = fields Sha3.shake256 n (pages n) := by
  rw [derive?,deriveWith_iff,complete_iff]

theorem exhausted (n : Nat) :
    derive? n = none ↔ capacity < n ∨ ∃ i, i < pages n ∧ 64 < skipped n i := by
  constructor
  · intro fail
    by_cases large : capacity < n
    · exact .inl large
    right
    apply Classical.byContradiction
    intro no
    have good : ∀ i, i < pages n → skipped n i ≤ 64 :=
      fun i live => Nat.le_of_not_lt fun bad => no ⟨i,live,bad⟩
    have ok := (derive_iff n (fields Sha3.shake256 n (pages n)).toArray).mpr
      ⟨⟨Nat.le_of_not_gt large,good⟩,List.toList_toArray⟩
    rw [fail] at ok
    contradiction
  · intro bad
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro xs hit
    obtain ⟨⟨cap,valid⟩,_⟩ := (derive_iff ..).mp hit
    rcases bad with large|⟨i,live,many⟩
    · exact Nat.not_lt_of_ge cap large
    · exact Nat.not_lt_of_ge (valid i live) many

structure Receipt (n : Nat) (out : Array F) : Prop where
  bounded : n ≤ capacity
  size : out.size = n
  pages_ok : ∀ i, i < pages n → skipped n i ≤ 64
  ordered : out.toList = fields Sha3.shake256 n (pages n)
  page : ∀ i, i < pages n →
    pageWith? Sha3.shake256 i (width n i) =
      some (out.extract (i*pageSize) (i*pageSize + width n i))
  entry : ∀ k, ∀ live : k < n,
    Entry Sha3.shake256 n k (out[k]'(by rw [size]; exact live))
  shorter : ∀ m, m ≤ n → derive? m = some (out.extract 0 m)

variable {n : Nat} {out other : Array F}

theorem derive_receipt (hit : derive? n = some out) : Receipt n out := by
  obtain ⟨⟨cap,pages_ok⟩,order⟩ := (derive_iff ..).mp hit
  exact ⟨cap,derive_size hit,pages_ok,order,
    fun _ live => deriveWith_page hit live,fun _ live => derive_entry hit live,
    fun _ le => derive_prefix hit le⟩

theorem receipt_iff (n : Nat) (out : Array F) : derive? n = some out ↔ Receipt n out :=
  ⟨derive_receipt,fun h => (derive_iff ..).mpr ⟨⟨h.bounded,h.pages_ok⟩,h.ordered⟩⟩

theorem Receipt.unique (a : Receipt n out) (b : Receipt n other) : out = other :=
  Array.toList_inj.mp (a.ordered.trans b.ordered.symm)

end Cryptix.CertiAkita.QuadSetup
