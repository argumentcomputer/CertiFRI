import CryptixProofs.CertiAkita.QuadLaneConditional

/-!
# Hiding one selected lane per seed

The selection may depend on the entire non-lane oracle. Once that
function is fixed, each seed specifies one hidden address. All other
addresses are left unchanged, including the unused indices of the
smaller profile.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadLane

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space blake payload put put_inj put_size toDigest)
open LinkPath (Hash)
open Fp128 (le le_size)
open QuadShell (Challenge)
open QuadRoot (Profile)


open LinkCoin (tagCode)
open scoped Classical

abbrev Pick := Hash → P3.Digest64 → Fin 2048

def Chosen (index : P3.Digest64 → Fin 2048) (z : Space) : Prop :=
  ∃ d, addr d (index d) = z

def mask (pick : Pick) (H : Hash) : Hash := fun z =>
  if Chosen (pick (rest H)) z then Digest64.zero else H z

theorem chosen_iff (index : P3.Digest64 → Fin 2048) (d : P3.Digest64) (i : Fin 2048) :
    Chosen index (addr d i) ↔ i = index d := by
  constructor
  · rintro ⟨e,eq⟩
    obtain ⟨rfl,same⟩ := addr_injective eq
    exact same.symm
  · rintro rfl
    exact ⟨d,rfl⟩

theorem Chosen.code {index : P3.Digest64 → Fin 2048} {z : Space}
    (h : Chosen index z) : tagCode z = 249 := by
  obtain ⟨d,rfl⟩ := h
  exact lane_code d _

theorem mask_off (pick : Pick) (H : Hash) {z : Space} (off : tagCode z ≠ 249) :
    mask pick H z = H z := by
  have kept : ¬ Chosen (pick (rest H)) z := fun h => off h.code
  rw [mask,ite_eq_right kept]

theorem rest_mask (pick : Pick) (H : Hash) : rest (mask pick H) = rest H := by
  funext z
  by_cases lane : tagCode z = 249
  · simp only [rest,ite_eq_left lane]
  · rw [rest,rest,ite_eq_right lane,ite_eq_right lane,mask_off pick H lane]

theorem mask_self (pick : Pick) (H : Hash) (d : P3.Digest64) :
    mask pick H (addr d (pick (rest H) d)) = Digest64.zero := by
  rw [mask,ite_eq_left ((chosen_iff (pick (rest H)) d (pick (rest H) d)).mpr rfl)]

theorem mask_other (pick : Pick) (H : Hash) (d : P3.Digest64) (i : Fin 2048)
    (ne : i ≠ pick (rest H) d) : mask pick H (addr d i) = H (addr d i) := by
  rw [mask,ite_eq_right (mt (chosen_iff (pick (rest H)) d i).mp ne)]

end Cryptix.CertiAkita.QuadLane
