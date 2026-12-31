import CryptixProofs.CertiAkita.ShellRow

/-!
# Lane addressing for the executable shallow row

Every column is queried at the same level and transcript link. The
only change of index is the bounded inclusion into the 64-bit lane
space. Instantiating that lane function with personalized BLAKE2b
recovers exactly the native calculation.
-/

noncomputable section
namespace Cryptix.CertiAkita.ShellRow

open Cryptix.CertiBlake2b (Digest64)
open Fp128 Fp128.UnitShell
open Separation.Shell (Blocks)

variable {n : ℕ} (plan : Shallow.Plan) (site : Shallow.Site plan) (fits : n ≤ 2^64)
  (x y : Blocks (Shallow.atSite plan site) n)

/-- For a general oracle, retain exactly the first n lanes. -/
theorem site_iff (H : Shallow.Lane plan → Digest64) :
    (test (Shallow.atSite plan site) fits x y).holds (fun j => H (site,j)) ↔
      let ds := fun i : Fin n => H (site,Fin.castLE fits i)
      fold (Shallow.atSite plan site) ds x = fold (Shallow.atSite plan site) ds y ∧ x ≠ y :=
  holds_iff _ fits x y (fun j => H (site,j))

theorem address_eq (i : Fin n) :
    Shallow.address plan (site,Fin.castLE fits i) =
      (site.1,Fin.castLE fits i,site.2) := rfl

theorem lane_eq (i : Fin n) :
    let ds := fun j : Fin n => Shallow.blake plan (Shallow.address plan (site,Fin.castLE fits j))
    coefficients (Shallow.atSite plan site) ds i =
      (Shallow.challenge plan (site.1,Fin.castLE fits i,site.2)).get := rfl

theorem native_eq :
    native plan site.1 site.2 fits x = fold (Shallow.atSite plan site)
      (fun i => Shallow.blake plan (Shallow.address plan (site,Fin.castLE fits i))) x := rfl

attribute [local irreducible] native fold Shallow.blake Shallow.Test.holds

theorem native_iff :
    (test (Shallow.atSite plan site) fits x y).holds
      (fun j => Shallow.blake plan (Shallow.address plan (site,j))) ↔
    native plan site.1 site.2 fits x = native plan site.1 site.2 fits y ∧ x ≠ y :=
  by
    rw [native_eq plan site fits x,native_eq plan site fits y]
    exact site_iff plan site fits x y (Shallow.blake plan ∘ Shallow.address plan)

theorem native_collision :
    collision plan site.1 site.2 fits x y = true ↔
      (test (Shallow.atSite plan site) fits x y).holds
        (fun j => Shallow.blake plan (Shallow.address plan (site,j))) :=
  (collision_iff ..).trans (native_iff plan site fits x y).symm

end Cryptix.CertiAkita.ShellRow
