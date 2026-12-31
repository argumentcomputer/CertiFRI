import CryptixProofs.CertiAkita.V7RecordFinal
import CryptixProofs.CertiAkita.V7RecoverTensor
import CryptixProofs.CertiAkita.V7RecoverLayoutValues
import CryptixProofs.CertiAkita.V7RecoverLoopEquality
import CryptixProofs.CertiAkita.V7TailReplay

/-!
# Six recorded absorptions preceding the FRI commitments

The sixth payload depends on the submitted evaluations but not on
the points at which they are claimed. The digest copied into it
determines the actual ζ via the round-five slice of the complement.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
def target (k : Fin 33) := (7+k.val : ℕ).toUInt64

theorem target_ne (k : Fin 33) {i : ℕ} (h : i < 7+k.val) :
    i.toUInt64 ≠ target k := by
  intro eq
  have same := congrArg UInt64.toNat eq
  change i % 2^64 = (7+k.val) % 2^64 at same
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

def cap (sys : System5) (b : BatchBounds) :=
  max (PrefixChain.cap sys b) (RecoverLayout.cap (Profile.capped sys))

def arities (sys : System5) (hdr : Header) :=
  scheduleOfShape sys.fri (RecoverLayout.shape (Profile.capped sys) hdr)

def valueMsg (sys : System5) (a : Sponge.Attempt) (π : Shard) :=
  RecoverTensor.valuesBytes (claimValues (openingClaimsPinned (Profile.capped sys)
    π 0 0 (a.pinned.getD 0 #[])))

def sixth (sys : System5) (extra : ℕ) (a : Sponge.Attempt) (π : Shard) :=
  put sys extra 5 (valueMsg sys a π)

/-- A candidate that can charge the final-query alternative on
one actual physical table. No estimate on that table is assumed. -/
structure Witness (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64) (outside : Table)
    (k : Fin 33) (G : Side sys extra (target k)) where
  F : Active sys extra
  a : Sponge.Attempt
  hdr : Header
  π : Shard
  load : Loaded sys extra vk outside a b (world sys extra (target k) G F) hdr π
  yes : WireHash.execute (Profile.capped sys) vk a (physical sys extra outside
    (world sys extra (target k) G F)) = true
  fixed : FixedKey.check (Profile.capped sys) b = true
  prepared : Profile.prepared sys b = true
  room : cap sys b ≤ span sys extra

namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

def full := world sys extra (target k) G u.F
def H := physical sys extra outside u.full
def T := transcript sys extra (target k) outside G u.F
def f := frame (Profile.capped sys) vk u.a u.H 0 u.π

def x5 := PrefixChain.fifth sys extra u.a
  (u.F (.inl (x₄ sys extra vk outside u.a (target k) G u.F)))

def x6 := sixth sys extra u.a u.π (u.F (.inl u.x5))

def head :=
  [u.x6,u.x5,x₄ sys extra vk outside u.a (target k) G u.F,
    x₃ sys extra vk outside u.a (target k) G u.F,x₂ sys extra vk u.a (target k) G u.F,
    x₁ sys extra vk u.a (target k) G]

def d5 := toP3Digest (u.F (.inl u.x5))
def d6 := toP3Digest (u.F (.inl u.x6))

theorem safe : ¬Physical.Aborted u.T := u.load.live

theorem layout : RecoverLayout.Bounds u.f (Profile.capped sys) :=
  RecoverLayout.bounds u.fixed u.yes u.load.head u.load.proof

theorem shape : u.f.Shape :=
  (u.f.passed (PcsStep.passed u.yes u.load.head u.load.proof)).1

theorem schedule : u.f.arities = arities sys u.hdr :=
  (RecoverLayout.recover (FixedKey.facts _ _ u.fixed).fixed u.yes u.load.head u.load.proof).arities_eq

def AtEnd := (arities sys u.hdr).length = k.val

theorem length (e : u.AtEnd) : u.f.arities.length = k.val := (congrArg List.length u.schedule).trans e

theorem admits : (Profile.schedule sys).Admits u.f.params :=
  ((Profile.prepared_iff ..).mp u.prepared).1

theorem value_bytes : valueMsg sys u.a u.π = RecoverTensor.valuesBytes u.f.values := by
  rw [valueMsg,f,RecoverLayout.frame_values]

theorem value_fits : (valueMsg sys u.a u.π).size ≤ span sys extra - 72 := by
  rw [u.value_bytes]
  have h : 72 + (RecoverTensor.valuesBytes u.f.values).size ≤ span sys extra :=
    u.layout.fit.trans (max_le_iff.mp u.room).2
  omega

end Witness
end Cryptix.CertiAkita.V7.Recovery
