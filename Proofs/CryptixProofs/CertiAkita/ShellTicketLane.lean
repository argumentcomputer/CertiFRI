import CryptixProofs.CertiAkita.ShellTicket
import CryptixProofs.CertiAkita.ShellRecoverChecked

/-!
# The finite block vector at a measured shell lane

The two evaluations use the same oracle away from the measured
coordinate. The size bound injects each live coordinate into its
actual 64-bit lane. The executable neighbor test succeeds precisely
when the two fresh digest values select different shell slots.
-/

namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Fp128 Fp128.UnitShell
open Fp128.UnitShell.Recover (Digests Columns)
open Cryptix.CertiBlake2b (Digest64)

variable {m n r h : ℕ} (p : Plan) (H : Table p)
  (v : Site p) (fit : m ≤ 2^64) (i : Fin m) (d e : Digest64)

def lane : Lane p := (v,Fin.castLE fit i)

def window (p : Plan) (G : Oracle p) (v : Site p) (fit : m ≤ 2^64) : Digests m :=
  Vector.ofFn fun j => G (address p (lane p v fit j))

theorem lane_injective : Function.Injective (lane p v fit) :=
  fun _ _ eq => Fin.castLE_injective fit (Prod.mk.inj eq).2

theorem coordinates :
    site p (address p (lane p v fit i)) = v ∧
      (address p (lane p v fit i)).2.1 = Fin.castLE fit i :=
  ⟨rfl,rfl⟩

theorem window_get (G : Oracle p) :
    (window p G v fit).get i = G (address p (lane p v fit i)) :=
  get_ofFn _ _

theorem window_original :
    (window p (keys p H) v fit).get i = H (lane p v fit i) := by
  rw [window_get,at_lane]

theorem window_selected :
    (window p (refresh p H (lane p v fit i) d) v fit).get i = d := by
  rw [window_get,at_selected]

theorem window_other {j : Fin m} (ne : j ≠ i) :
    (window p (refresh p H (lane p v fit i) d) v fit).get j = H (lane p v fit j) := by
  rw [window_get,at_other p H _ _ (fun eq => ne (lane_injective p v fit eq))]

theorem window_update :
    (window p (refresh p H (lane p v fit i) d) v fit).get =
      Function.update (window p (keys p H) v fit).get i d := by
  funext j
  by_cases eq : j = i
  · rw [eq,window_selected,Function.update_self]
  · rw [window_other p H v fit i d eq,Function.update_of_ne eq,window_original]

attribute [local irreducible] blake draw challenge slot

theorem window_blake :
    draw (atSite p v) ((window p (keys p (blake p ∘ address p)) v fit).get i) =
      challenge p (address p (lane p v fit i)) := by
  rw [window_original]
  exact deployed p (lane p v fit i)

theorem neighbors_iff :
    Recover.neighbors (atSite p v) i
      (window p (refresh p H (lane p v fit i) d) v fit)
      (window p (refresh p H (lane p v fit i) e) v fit) = true ↔
      slot (atSite p v) d ≠ slot (atSite p v) e := by
  rw [Recover.neighbors_iff]
  constructor
  · intro h
    have diff := (h i).mpr rfl
    rwa [window_selected,window_selected] at diff
  · intro diff j
    by_cases eq : j = i
    · rw [eq,window_selected,window_selected]
      exact iff_of_true diff rfl
    · rw [window_other p H v fit i d eq,window_other p H v fit i e eq]
      exact iff_of_false (not_not.mpr rfl) eq

variable {A : RingMatrix q (h*(atSite p v).d) r n}
  {images : Vector (Columns (atSite p v) h r) m}
  {z w : Columns (atSite p v) h n}

attribute [local irreducible] Recover.check Recover.image Recover.extract? Recover.quotient

/-- Conditional recovery of the selected public image. Neither an
honest response nor a known preimage for the image vector is assumed. -/
theorem recover (positive : 0 < h) (changed : slot (atSite p v) d ≠ slot (atSite p v) e)
    (left : Recover.check (atSite p v) h A images
      (window p (refresh p H (lane p v fit i) d) v fit) z = true)
    (right : Recover.check (atSite p v) h A images
      (window p (refresh p H (lane p v fit i) e) v fit) w = true) :
    let y := Recover.quotient (atSite p v) h d e z w
    Recover.extract? (atSite p v) h A images i
      (window p (refresh p H (lane p v fit i) d) v fit)
      (window p (refresh p H (lane p v fit i) e) v fit) z w = some y ∧
      Recover.image A y = images.get i := by
  intro y
  have ok : Recover.extract? (atSite p v) h A images i
      (window p (refresh p H (lane p v fit i) d) v fit)
      (window p (refresh p H (lane p v fit i) e) v fit) z w = some y := by
    refine (Recover.extract_iff ..).mpr ⟨left,right,(Recover.block_iff ..).mpr
      ⟨positive,(neighbors_iff p H v fit i d e).mpr changed,?_⟩⟩
    rw [window_selected,window_selected]
  exact ⟨ok,(Recover.verified ok).2.2.2.2.2⟩

end Cryptix.CertiAkita.Shallow.ShellTicket
