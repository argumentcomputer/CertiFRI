import CryptixProofs.CertiAkita.LinkPathPacket
import CryptixProofs.CertiAkita.LinkShapeCheck

/-!
# Extract a recorded failure from the exact linked sumcheck

The table is compared at a point computed by the same challenge stream
as the Akita opening. The policy reads only the header of that chain.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiFRI.P3 (Digest64)
open LinkDigest (Full toDigest)
open LinkRound (Target beginAt Wrong)
open LinkWire (Transcript)
open LinkCombined (Matrix)
open Fp128.Ext (scalar)

def target (t : Transcript) (X Y : Matrix t) : Target :=
  ⟨t.nv,LinkKernel.initial t,LinkCube.product X Y⟩

variable {coins : LinkGame.Fields} {H : Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
    {t : Transcript} {L : Policy}

def Agrees (h : LinkGame.Receipt H nv ctx root air wire t coins) (L : Policy)
    (X Y : Matrix t) : Prop :=
  L (chosen h).seed ⟨toDigest t.seed,(chosen h).reports,h.bindSize⟩ (toDigest t.state0) =
    some (target t X Y)

theorem enters {X Y : Matrix t} {h : LinkGame.Receipt H nv ctx root air wire t coins}
    (matchesPolicy : Agrees h L X Y) :
    Before L (chosen h) H 0 (target t X Y) (beginAt (target t X Y)) := by
  apply starting
  rw [chosen_seed,chosen_state,LinkGame.stateAt]
  exact matchesPolicy

attribute [local irreducible] LinkKernel.initial LinkKernel.claim LinkCube.product

theorem marked {X Y : Matrix t} (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (matchesPolicy : Agrees h L X Y) (bad : LinkCombined.SumcheckMiss t X Y) :
    Marked L (select ctx root air wire) H := by
  have sel : t.nv = 30 ∨ t.nv = 32 := h.nv_eq.symm ▸ h.selected
  have size := h.rounds.point.trans h.nv_eq.symm
  obtain ⟨wrong,y,⟨z,eq,_,_,_,history⟩,last⟩ := (LinkCube.miss_shape t sel size X Y).mp bad
  have initial := LinkShapeCheck.initial_receipt h
  have same : z = LinkKernel.initial t := BookSum.scalar_injective (eq.trans initial.symm)
  rw [same] at history
  rw [select_eq h]
  exact found (s := beginAt (target t X Y)) (t := target t X Y)
    (LinkCube.degree_shape t sel size X Y) (by change t.nv ≤ 32; omega)
    history (aligned h) (enters matchesPolicy) rfl (Nat.zero_add _)
    (fun same => wrong (initial.symm.trans same)) last

end Cryptix.CertiAkita.LinkPath
