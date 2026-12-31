import CryptixProofs.CertiAkita.V7TensorHistorySide
import CryptixProofs.CertiAkita.V7RecoverTensorReceipt

/-!
# Six actual absorption inputs for a tensor draw

The first five inputs can be read through the shorter field decoder.
The final input absorbs only the opening values of this frame.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery.Wide

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent prev Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)

structure Witness (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (G : Side sys extra) where
  F : Active sys extra
  a : Sponge.Attempt
  hdr : Header
  π : Shard
  conditions : Conditions sys extra b
  accepted : PrefixPrice.accepted sys extra b vk outside a (world sys extra G F)
  hh : a.batch.preamble.headers[0]? = some hdr
  hp : a.batch.proofs[0]? = some π

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {G : Side sys extra}

def witness (c : Conditions sys extra b) {F : Active sys extra}
    {a : Sponge.Attempt} {hdr : Header} {π : Shard}
    (ok : PrefixPrice.accepted sys extra b vk outside a (world sys extra G F))
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) :
    Witness sys extra b vk outside G := ⟨F,a,hdr,π,c,ok,hh,hp⟩

namespace Witness

variable (u : Witness sys extra b vk outside G)

def full := world sys extra G u.F
def H := physical sys extra outside u.full
def T := transcript sys extra outside G u.F
def com (policy : Interpret) := rows sys extra outside policy u.a u.full
def f := frame (Profile.capped sys) vk u.a u.H 0 u.π
def side := narrow sys extra G u.F
def short := lanes sys extra u.F

theorem yes : WireHash.execute (Profile.capped sys) vk u.a u.H = true := u.accepted.2.1

theorem safe : ¬Physical.Aborted u.T := u.accepted.2.2

theorem shape : u.f.Shape := (u.f.passed (PcsStep.passed u.yes u.hh u.hp)).1

theorem layout : RecoverLayout.Bounds u.f (Profile.capped sys) :=
  RecoverLayout.bounds u.conditions.fixed u.yes u.hh u.hp

theorem loaded : Loaded sys extra vk outside u.a b (PrefixChain.world sys extra 6 u.side u.short)
    u.hdr u.π := by
  rw [side,short,Wide.split]
  exact ⟨PrefixChain.ready sys extra b vk outside u.a u.conditions.one u.accepted.1
    u.conditions.fixed (max_le_iff.mp u.conditions.room).1 u.safe u.yes,u.hh,u.hp,
    ((DrawPins.sampled_checks u.yes).2.2.1 0 u.hdr u.π u.hh u.hp).1⟩

def x5 := PrefixChain.fifth sys extra u.a
  (u.F (.inl (x₄ sys extra vk outside u.a 6 u.side u.short)))

def x6 := sixth sys extra u.a u.π (u.F (.inl u.x5))

def log :=
  [u.x6,u.x5,x₄ sys extra vk outside u.a 6 u.side u.short,
    x₃ sys extra vk outside u.a 6 u.side u.short,x₂ sys extra vk u.a 6 u.side u.short,
    x₁ sys extra vk u.a 6 u.side]

def d5 := toP3Digest (u.F (.inl u.x5))
def d6 := toP3Digest (u.F (.inl u.x6))

theorem value_bytes : valueMsg sys u.a u.π = RecoverTensor.valuesBytes u.f.values := by
  rw [valueMsg,f,RecoverLayout.frame_values]

theorem value_fits : (valueMsg sys u.a u.π).size ≤ span sys extra - 72 := by
  rw [u.value_bytes]
  have h : 72 + (RecoverTensor.valuesBytes u.f.values).size ≤ span sys extra :=
    u.layout.fit.trans (max_le_iff.mp u.conditions.room).2
  omega

end Witness
end Cryptix.CertiAkita.V7.Recovery.Wide
